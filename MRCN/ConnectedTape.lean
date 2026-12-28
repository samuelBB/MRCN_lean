import MRCN.CertTape

/-! # Classes of graphs inside NP, and connectivity

A `PlanTest` for a class C is a plan with bounded stores and a test that
holds exactly on C. `PlanTest.np` intersects a language in NP with such a
class. `Reach.plan` marks the edge ends that are joined to the first one, one
round at a time, and `Reach.test_iff` says that `Reach.test` then holds exactly
for connected graphs. It covers every listed simple graph, also with isolated
vertices and with a vertex count that is exponential in the input length. -/
set_option autoImplicit false
namespace MRCN.Num
open Finset (range)
open Charge Machines Machines.Prog Machines.Wire Incidence.Wiring Split.Encoded.Input
open Split hiding no
open DenseOut StarOut Split.Cert
open Exp

/-! ## Plans with bounded stores -/

theorem Plan.Good.seq {p q : Plan} (a : p.Good) (b : q.Good) : (Plan.seq p q).Good := by
  obtain ⟨g, hg⟩ := a
  obtain ⟨u, hu⟩ := b
  refine ⟨g + u.after g, fun n M h => ?_⟩
  obtain ⟨a1, a2⟩ := hg n M h
  obtain ⟨b1, b2⟩ := hu _ _ a2
  exact ⟨⟨a1.mono (Nat.le_add_right _ _), b1.mono (Nat.le_add_left _ _)⟩, b2.mono (Nat.le_add_left _ _)⟩

/-- The numbers f(0), ..., f(n-1) as a list. -/
def listed (n : ℕ) (f : ℕ → ℕ) : List ℕ := (List.range n).flatMap fun i => [f i]

theorem listed_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) : listed n f = listed n g := by
  unfold listed
  rw [← List.map_eq_flatMap, ← List.map_eq_flatMap]
  exact List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

theorem listed_getD {n : ℕ} (f : ℕ → ℕ) {i : ℕ} (h : i < n) : (listed n f).getD i 0 = f i := (list_out n f).2 i h

/-- Repeated writing of one list with entries 0 and 1 keeps the stores small. -/
theorem Plan.Good.loop {k n e : Exp} {r : Slot} (ns : n.small = true)
    (nf : n.fine = true) (le : ∀ M s, e.val M s ≤ 1) (keep : ∀ M l s, n.val (Function.update M r l) s = n.val M s) :
    (Plan.iter k (.set r (.each n (.one e)))).Good := by
  have env (q : Bound) (n : ℕ) : Env q n [] := fun x h => absurd h List.not_mem_nil
  obtain ⟨w, hw⟩ : ∃ w, w = n.wide (.fixed 0) := ⟨_, rfl⟩
  have all (l : ℕ) (M : Store) (h : Fits l M) (i : ℕ) : Fits (l + w.eval l + 1) ((Plan.set r (.each n (.one e))).run^[i] M) ∧
      ∃ t, (Plan.set r (.each n (.one e))).run^[i] M = Function.update M r t := by
    have b := (n.bound h nf (env (.fixed 0) l)).2 ns
    rw [← hw] at b
    induction i with
    | zero => exact ⟨h.mono (by omega), M r, (Function.update_eq_self r M).symm⟩
    | succ i ih =>
      obtain ⟨a, t, et⟩ := ih
      rw [Function.iterate_succ_apply']
      refine ⟨a.set ?_ fun x hx => ?_, _, by rw [Plan.run, et, Function.update_idem]⟩
      · rw [show ((Emit.each n (.one e)).out _ []).length = n.val _ [] from (list_out _ _).1, et, keep]; omega
      · obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hx
        rw [List.mem_singleton.mp hi]
        exact ((le _ _).trans (Nat.succ_le_succ (Nat.zero_le _))).trans_lt Nat.lt_two_pow_self
  refine ⟨.input + w + 1, fun l M h => ?_⟩
  simp only [Bd.add, Bd.input, Bd.one]
  exact ⟨⟨h.mono (by omega), fun i _ => (all l M h i).1⟩, (all l M h _).1⟩

/-! ## Restricting a language in NP to a class -/

/-- A class of inputs that a plan and a test recognize in polynomial time. The
plan leaves the input, a certificate and the flag of `splitPlan` alone. -/
structure PlanTest (C : Bits → Prop) where
  plan : Plan
  test : Exp
  good : plan.Good
  fine : plan.fine = true
  test_fine : test.fine = true
  test_small : test.small = true
  keep : ∀ M r, r = 0 ∨ r = 1 ∨ r = 6 → plan.run M r = M r
  spec : ∀ xs (M : Store), M 0 = xs → (test.Tr (plan.run M) [] ↔ C (encodeFields xs))
  enc : ∀ x, C x → ∃ xs, x = encodeFields xs

namespace PlanTest
variable {C : Bits → Prop} (T : PlanTest C)

include T in
/-- The class itself is decided in polynomial time. -/
theorem decides : StackDecides C := by
  refine .plan (.seq T.plan (.set 5 (.each T.test (.one (num 0))))) 5 (T.good.seq (.straight rfl ?_)) ?_ (fun xs => ?_) T.enc
  · simp [Plan.fine, Emit.fine, Exp.fine, T.test_fine, T.test_small]
  · simp [Plan.fine, Emit.fine, Exp.fine, T.fine, T.test_fine, T.test_small]
  · rw [← T.spec xs (single xs) (Function.update_self _ _ _)]
    have e : (Plan.seq T.plan (.set 5 (.each T.test (.one (num 0))))).run (single xs) 5 =
        listed (T.test.val (T.plan.run (single xs)) []) fun _ => 0 := by
      change Function.update (T.plan.run (single xs)) (5 : Slot) _ 5 = _
      exact Function.update_self (5 : Slot) _ _
    rw [e, Tr, ← List.length_pos_iff, listed, (list_out _ _).1]
    omega

/-- The pair is well formed and its input lies in the class. -/
def flag : Exp := .and (get 6 (num 0)) (lt (num 0) T.test)

/-- Copy a pair whose input lies in the class, and otherwise write nothing. -/
def gate : Plan := .seq splitPlan (.seq T.plan (.set 5 (.app (.each (mul T.flag (len 1)) (.one (get 1 (var 0))))
  (.app (.each T.flag (.one (num 2))) (.each (mul T.flag (len 0)) (.one (get 0 (var 0))))))))

theorem gate_run (zs : List ℕ) : let L := splitPlan.run (single zs)
    (L 6 = [1] ∧ C (encodeFields (L 0)) → T.gate.run (single zs) 5 = L 1 ++ 2 :: L 0) ∧
    (¬(L 6 = [1] ∧ C (encodeFields (L 0))) → L 6 = [0] ∨ L 6 = [1] → T.gate.run (single zs) 5 = []) := by
  classical
  intro L
  have k0 := T.keep L 0 (.inl rfl)
  have k1 := T.keep L 1 (.inr (.inl rfl))
  have k6 := T.keep L 6 (.inr (.inr rfl))
  have e : T.gate.run (single zs) 5 = (Emit.app (.each (mul T.flag (len 1)) (.one (get 1 (var 0))))
      (.app (.each T.flag (.one (num 2))) (.each (mul T.flag (len 0)) (.one (get 0 (var 0)))))).out (T.plan.run L) [] := by
    change Function.update (T.plan.run L) (5 : Slot) _ 5 = _
    exact Function.update_self (5 : Slot) _ _
  have f : T.flag.val (T.plan.run L) [] = if (L 6).getD 0 0 ≠ 0 ∧ C (encodeFields (L 0)) then 1 else 0 := by
    rw [flag, and_val]
    refine if_congr (and_congr ?_ ?_) rfl rfl
    · simp only [Tr, val, k6]
    · rw [tr_lt, ← T.spec _ L rfl]; simp only [val, Tr]; omega
  rw [e]
  constructor
  · rintro ⟨a, b⟩
    rw [if_pos ⟨by rw [a]; decide, b⟩] at f
    simp only [Emit.out, val, f, k0, k1, one_mul, List.getD_cons_zero, range_getD]
    rfl
  · rintro n a
    rw [if_neg (by rintro ⟨x, y⟩; rcases a with a | a <;> rw [a] at x n <;> simp_all)] at f
    simp [Emit.out, val, f]

theorem gate_good : T.gate.Good := by
  refine .seq (.straight (by decide) (by decide)) (T.good.seq (.straight rfl ?_))
  simp [Plan.fine, Emit.fine, Exp.fine, Exp.small, flag, Exp.and, Exp.lt, T.test_fine]
theorem gate_fine : T.gate.fine = true := by
  have a : splitPlan.fine = true := by decide
  simp [gate, a, Plan.fine, Emit.fine, Exp.fine, Exp.small, flag, Exp.and, Exp.lt, T.test_fine, T.fine]

include T in
/-- Pairs that V accepts and whose input lies in the class. -/
theorem restrict {V : Bits → Prop} (h : StackDecides V) (hV : ∀ y, V y → ∃ x w, y = pair x w) :
    StackDecides fun y => ∃ x w, y = pair x w ∧ V y ∧ C x := by
  classical
  obtain ⟨f, hf, spec⟩ := h
  obtain ⟨b, hb⟩ := T.gate_good
  let g : Bits → Bits := fun y => if e : ∃ xs, y = encodeFields xs then encodeFields (T.gate.run (single e.choose) 5) else encodeFields []
  have gv (xs : List ℕ) : g (encodeFields xs) = encodeFields (T.gate.run (single xs) 5) := by
    have e : ∃ ys, encodeFields xs = encodeFields ys := ⟨xs, rfl⟩
    simp only [g, dif_pos e, ← fields_injective e.choose_spec]
  have go (y : Bits) (n : ∀ xs, y ≠ encodeFields xs) : g y = encodeFields [] := dif_neg fun ⟨xs, e⟩ => n xs e
  have bad : f (encodeFields []) ≠ [true] := fun a => by
    obtain ⟨x, w, e⟩ := hV _ ((spec _).mp a)
    obtain ⟨xs, -, e⟩ := pair_inv e.symm
    simp at e
  refine ⟨_, (StackTime.plan T.gate 5 (encodeFields []) b T.gate_fine (fun xs => hb _ _ (single_fits xs)) gv go).comp hf, fun y => ?_⟩
  simp only [Function.comp_apply]
  by_cases e : ∃ zs, y = encodeFields zs
  · obtain ⟨zs, rfl⟩ := e
    obtain ⟨yes, no⟩ := T.gate_run zs
    rw [gv]
    by_cases s : (splitPlan.run (single zs)) 6 = [0]
    · rw [no (by rw [s]; simp) (.inl s)]
      refine iff_of_false bad ?_
      rintro ⟨x, w, e, -⟩
      obtain ⟨xs, -, rfl⟩ := pair_inv e.symm
      rw [(split_pair w xs).2.2] at s
      simp at s
    · obtain ⟨w, xs, rfl⟩ := split_flag zs s
      obtain ⟨l0, l1, l6⟩ := split_pair w xs
      rw [l0, l1] at yes
      rw [l0] at no
      by_cases c : C (encodeFields xs)
      · rw [yes ⟨l6, c⟩, spec]
        exact ⟨fun v => ⟨_, w, (pair_fields xs w).symm, v, c⟩, fun ⟨_, _, _, v, _⟩ => v⟩
      · rw [no (fun a => c a.2) (.inr l6)]
        refine iff_of_false bad ?_
        rintro ⟨x, u, e, -, c'⟩
        rw [← pair_fields] at e
        exact c ((pair_injective e).1 ▸ c')
  · rw [go y fun xs h => e ⟨xs, h⟩]
    refine iff_of_false bad ?_
    rintro ⟨x, w, rfl, -, c⟩
    obtain ⟨xs, rfl⟩ := T.enc x c
    exact e ⟨_, pair_fields xs w⟩

include T in
/-- A language in NP stays in NP on the class, with the same certificates. -/
theorem np {L : Bits → Prop} {V : Bits → Bits → Bool × ℕ} (v : Split.Cert.Verifier L V)
    (h : StackDecides fun y => ∃ x w, y = pair x w ∧ (V x w).1 = true) : NPTime fun x => C x ∧ L x := by
  obtain ⟨c, d, a, -⟩ := v.polynomial
  refine ⟨_, (T.restrict h fun y ⟨x, w, e, _⟩ => ⟨x, w, e⟩).poly, c, d, fun x => ?_⟩
  change C x ∧ L x ↔ _
  rw [a x, ← exists_and_left]
  refine exists_congr fun w => ⟨?_, ?_⟩
  · rintro ⟨hc, l, hv⟩; exact ⟨l, x, w, rfl, ⟨x, w, rfl, hv⟩, hc⟩
  · rintro ⟨l, y, u, e, ⟨z, t, e', hv⟩, hc⟩
    obtain ⟨rfl, rfl⟩ := pair_injective e
    obtain ⟨rfl, rfl⟩ := pair_injective e'
    exact ⟨hc, l, hv⟩
end PlanTest

/-! ## Marking the edge ends joined to the first one -/

namespace Reach

/-- Repeating an inflationary step m times on subsets of m elements gives a
fixed point. -/
theorem settle {f : Finset ℕ → Finset ℕ} {m : ℕ} (h : ∀ S ⊆ range m, S ⊆ f S ∧ f S ⊆ range m) {S : Finset ℕ}
    (hS : S ⊆ range m) : f (f^[m] S) = f^[m] S := by
  have sub (k : ℕ) : f^[k] S ⊆ range m := by
    induction k with
    | zero => exact hS
    | succ k ih => rw [Function.iterate_succ_apply']; exact (h _ ih).2
  by_contra n
  have step (k : ℕ) (hk : k ≤ m) : f (f^[k] S) ≠ f^[k] S := fun e => n (by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_fixed e, e])
  have grow (k : ℕ) (hk : k ≤ m+1) : k ≤ (f^[k] S).card := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have a := ih (by omega)
      rw [Function.iterate_succ_apply']
      exact a.trans_lt (Finset.card_lt_card ((h _ (sub k)).1.ssubset_of_ne (step k (by omega)).symm))
  have a := grow (m+1) le_rfl
  have b := Finset.card_le_card (sub (m+1))
  rw [Finset.card_range] at b
  omega

/-- Two ends of one edge, or two ends at one vertex. -/
def Near (es : List (ℕ × ℕ)) (i j : ℕ) : Prop := i/2 = j/2 ∨ endAt es i = endAt es j
instance (es : List (ℕ × ℕ)) (i j : ℕ) : Decidable (Near es i j) := inferInstanceAs (Decidable (_ ∨ _))

/-- One round. -/
def grow (es : List (ℕ × ℕ)) (S : Finset ℕ) : Finset ℕ := (range (2*es.length)).filter fun i => ∃ j ∈ S, Near es j i
def first (es : List (ℕ × ℕ)) : Finset ℕ := (range (2*es.length)).filter (· = 0)
/-- The marked ends after all rounds. -/
def final (es : List (ℕ × ℕ)) : Finset ℕ := (grow es)^[2*es.length] (first es)

section
variable {es : List (ℕ × ℕ)}

theorem grow_sub {S : Finset ℕ} (h : S ⊆ range (2*es.length)) : S ⊆ grow es S ∧ grow es S ⊆ range (2*es.length) :=
  ⟨fun _ hi => Finset.mem_filter.mpr ⟨h hi, _, hi, .inl rfl⟩, Finset.filter_subset _ _⟩

theorem iterate_sub (k : ℕ) : first es ⊆ (grow es)^[k] (first es) ∧ (grow es)^[k] (first es) ⊆ range (2*es.length) := by
  induction k with
  | zero => exact ⟨subset_rfl, Finset.filter_subset _ _⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨ih.1.trans (grow_sub ih.2).1, (grow_sub ih.2).2⟩

theorem final_closed {i j : ℕ} (h : i ∈ final es) (hj : j < 2*es.length) (n : Near es i j) : j ∈ final es := by
  have e : grow es (final es) = final es := settle (fun _ => grow_sub) (Finset.filter_subset _ _)
  rw [← e]
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, i, h, n⟩

variable {N : ℕ} (g : Plain N es)

/-- The vertex at an end. -/
def at' (i : ℕ) (hi : i < 2*es.length) : Fin N := ⟨endAt es i, end_lt g hi⟩

theorem edge_ends (e : Fin es.length) : (table N es g.1 e).1 = at' g (2*e) (by omega) ∧ (table N es g.1 e).2 = at' g (2*e+1) (by omega) := by
  obtain ⟨a, b⟩ := end_pair es e e.isLt
  exact ⟨Fin.ext a.symm, Fin.ext b.symm⟩

/-- A set of vertices closed under edges contains both ends or none of a near pair. -/
theorem near_iff {P : Fin N → Prop} (h : ∀ i, P (table N es g.1 i).1 ↔ P (table N es g.1 i).2) {i j : ℕ}
    (hi : i < 2*es.length) (hj : j < 2*es.length) (n : Near es i j) : P (at' g i hi) ↔ P (at' g j hj) := by
  rcases n with n | n
  · obtain ⟨k, hk⟩ : ∃ k, k = i/2 := ⟨_, rfl⟩
    have a := h ⟨k, by omega⟩
    obtain ⟨u, v⟩ := edge_ends g ⟨k, by omega⟩
    rw [u, v] at a
    have ci : i = 2*k ∨ i = 2*k+1 := by omega
    have cj : j = 2*k ∨ j = 2*k+1 := by omega
    rcases ci with rfl | rfl <;> rcases cj with rfl | rfl
    · rfl
    · exact a
    · exact a.symm
    · rfl
  · rw [show at' g i hi = at' g j hj from Fin.ext n]

theorem near_first {P : Fin N → Prop} (h : ∀ i, P (table N es g.1 i).1 ↔ P (table N es g.1 i).2) (k : ℕ) :
    ∀ i ∈ (grow es)^[k] (first es), ∃ hi h0, P (at' g i hi) ↔ P (at' g 0 h0) := by
  induction k with
  | zero =>
    intro i hi
    obtain ⟨a, rfl⟩ := Finset.mem_filter.mp hi
    exact ⟨Finset.mem_range.mp a, Finset.mem_range.mp a, Iff.rfl⟩
  | succ k ih =>
    intro i hi
    rw [Function.iterate_succ_apply'] at hi
    obtain ⟨a, j, hj, n⟩ := Finset.mem_filter.mp hi
    obtain ⟨p, q, e⟩ := ih j hj
    exact ⟨Finset.mem_range.mp a, q, (near_iff g h p (Finset.mem_range.mp a) n).symm.trans e⟩

/-- If every vertex lies on an edge, the graph is connected exactly when all
ends are marked. -/
theorem linked_iff (cover : ∀ x < N, ∃ i < 2*es.length, endAt es i = x) :
    linked (table N es g.1) ↔ ∀ i < 2*es.length, i ∈ final es := by
  constructor
  · intro conn i hi
    let P : Fin N → Prop := fun x => ∃ j ∈ final es, endAt es j = x
    have bound {j : ℕ} (h : j ∈ final es) : j < 2*es.length := Finset.mem_range.mp ((iterate_sub _).2 h)
    have closed (e) : P (table N es g.1 e).1 ↔ P (table N es g.1 e).2 := by
      obtain ⟨a, b⟩ := edge_ends g e
      rw [a, b]
      have lt := e.isLt
      constructor
      · rintro ⟨j, hj, r⟩
        have m := final_closed hj (j := 2*e) (by omega) (.inr r)
        exact ⟨2*e+1, final_closed m (by omega) (.inl (by omega)), rfl⟩
      · rintro ⟨j, hj, r⟩
        have m := final_closed hj (j := 2*e+1) (by omega) (.inr r)
        exact ⟨2*e, final_closed m (by omega) (.inl (by omega)), rfl⟩
    have zero : 0 ∈ final es := (iterate_sub _).1 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), rfl⟩)
    obtain ⟨j, hj, r⟩ := (conn P closed (at' g 0 (by omega)) (at' g i hi)).mp ⟨0, zero, rfl⟩
    exact final_closed hj hi (.inr r)
  · intro all P closed x y
    have key (x : Fin N) : ∃ h0, P x ↔ P (at' g 0 h0) := by
      obtain ⟨i, hi, e⟩ := cover x x.isLt
      obtain ⟨_, h0, r⟩ := near_first g closed _ i (all i hi)
      exact ⟨h0, by rwa [show at' g i hi = x from Fin.ext e] at r⟩
    obtain ⟨_, a⟩ := key x
    obtain ⟨_, b⟩ := key y
    exact a.trans b.symm

/-- A connected graph with two vertices has an edge at every vertex. -/
theorem covered (conn : linked (table N es g.1)) (two : 2 ≤ N) : ∀ x < N, ∃ i < 2*es.length, endAt es i = x := by
  intro x hx
  by_contra n
  push_neg at n
  have a := conn (fun y => y.val = x) (fun e => by
    obtain ⟨a, b⟩ := edge_ends g e
    have lt := e.isLt
    rw [a, b]
    exact iff_of_false (n _ (by omega)) (n _ (by omega)))
  by_cases z : x = 0
  · have := (a ⟨x, hx⟩ ⟨1, by omega⟩).mp rfl
    simp only at this; omega
  · have := (a ⟨x, hx⟩ ⟨0, by omega⟩).mp rfl
    simp only at this; omega

theorem few (cover : ∀ x < N, ∃ i < 2*es.length, endAt es i = x) : N ≤ 2*es.length := by
  choose f hf e using cover
  have : Function.Injective fun x : Fin N => (⟨f x x.isLt, hf x x.isLt⟩ : Fin (2*es.length)) := by
    intro x y h
    have h := congrArg Fin.val h
    simp only at h
    exact Fin.ext (by rw [← e x x.isLt, ← e y y.isLt, h])
  simpa using Fintype.card_le_of_injective _ this
end

/-! ## The program -/

def firstN : Exp := eq (var 0) (num 0)
def growN : Exp := lt (num 0) (.sum nEnds (mul (get 2 (var 0))
  (.add (eq (half (var 0)) (half (var 1))) (eq (endN (var 0)) (endN (var 1))))))
/-- After this plan list 2 marks the ends joined to the first one. -/
def plan : Plan := .seq (.set 2 (.each nEnds (.one firstN))) (.iter nEnds (.set 2 (.each nEnds (.one growN))))
def allN : Exp := .all nEnds (get 2 (var 0))
def vertsN : Exp := get 0 (num 0)
/-- There are at most as many vertices as ends, and every vertex is an end. -/
def coverN : Exp := .and (no (lt nEnds vertsN)) (.all nEnds (no (.and (lt (var 0) vertsN) (.all nEnds (no (eq (endN (var 0)) (var 1)))))))
/-- The test for a connected graph, once `plan` has run. -/
def test : Exp := no (.and (no (lt vertsN (num 2))) (no (.and coverN allN)))

theorem fine : plan.fine = true := by decide
theorem test_fine : test.fine = true := by decide
theorem test_small : test.small = true := by decide

theorem le_one (a b : Exp) (M : Store) (s : List ℕ) : (lt a b).val M s ≤ 1 := by
  simp only [lt, val]; split <;> simp

theorem good : plan.Good :=
  .seq (.straight rfl (by decide)) (.loop (by decide) (by decide) (fun M s => le_one _ _ M s)
    fun M l s => by simp [nEnds, val])

theorem keep (M : Store) {r : Slot} (h : r ≠ 2) : plan.run M r = M r := by
  have all (k : ℕ) (L : Store) : (Plan.set 2 (.each nEnds (.one growN))).run^[k] L r = L r := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ← ih]; exact Function.update_of_ne h _ _
  exact (all _ _).trans (Function.update_of_ne h _ _)

/-- Marks of a set of ends. -/
def marks (es : List (ℕ × ℕ)) (S : Finset ℕ) : List ℕ := listed (2*es.length) fun i => if i ∈ S then 1 else 0

section
variable {N c : ℕ} {es : List (ℕ × ℕ)}

theorem grow_out {M : Store} (h0 : M 0 = N :: c :: flat es) {S : Finset ℕ} (h : S ⊆ range (2*es.length)) (h2 : M 2 = marks es S) :
    (Emit.each nEnds (.one growN)).out M [] = marks es (grow es S) := by
  rw [Emit.out, nEnds_val h0]
  refine listed_congr fun i hi => ?_
  simp only [growN, lt, val, nEnds_val h0, List.getD_cons_zero]
  refine if_congr ?_ rfl rfl
  rw [Finset.sum_pos_iff]
  simp only [grow, Finset.mem_filter, Finset.mem_range, hi, true_and]
  constructor
  · rintro ⟨j, hj, p⟩
    rw [h2, marks, listed_getD _ hj, eq_val, eq_val] at p
    simp only [val, endN_val h0 (show (var 0).val M [j, i] = j from rfl), endN_val h0 (show (var 1).val M [j, i] = i from rfl),
      List.getD_cons_zero, List.getD_cons_succ] at p
    by_cases m : j ∈ S
    · refine ⟨j, m, ?_⟩
      by_contra n
      rw [Near, not_or] at n
      simp [n.1, n.2] at p
    · simp [m] at p
  · rintro ⟨j, m, n⟩
    have hj := Finset.mem_range.mp (h m)
    refine ⟨j, hj, ?_⟩
    rw [h2, marks, listed_getD _ hj, eq_val, eq_val]
    simp only [val, endN_val h0 (show (var 0).val M [j, i] = j from rfl), endN_val h0 (show (var 1).val M [j, i] = i from rfl),
      List.getD_cons_zero, List.getD_cons_succ, if_pos m, one_mul]
    rcases n with n | n
    · rw [if_pos n]; omega
    · rw [if_pos n]; omega

theorem plan_run {M : Store} (h0 : M 0 = N :: c :: flat es) : plan.run M 2 = marks es (final es) := by
  let M1 : Store := Function.update M 2 (marks es (first es))
  have e1 : (Plan.set 2 (.each nEnds (.one firstN))).run M = M1 := by
    rw [Plan.run, Emit.out, nEnds_val h0]
    refine congrArg (Function.update M 2) (listed_congr fun i hi => ?_)
    simp only [firstN, eq_val, val, List.getD_cons_zero, first, Finset.mem_filter, Finset.mem_range, hi, true_and]
  have a0 : M1 0 = N :: c :: flat es := (Function.update_of_ne (by decide) _ _).trans h0
  have all (k : ℕ) : (Plan.set 2 (.each nEnds (.one growN))).run^[k] M1 = Function.update M 2 (marks es ((grow es)^[k] (first es))) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', Plan.run, Function.update_idem]
      exact congrArg (Function.update M 2) (grow_out ((Function.update_of_ne (by decide) _ _).trans h0) (iterate_sub k).2
        (Function.update_self _ _ _))
  rw [plan, Plan.run, e1, Plan.run, nEnds_val a0, all]
  exact Function.update_self _ _ _

theorem all_iff {M : Store} (h0 : M 0 = N :: c :: flat es) (h2 : M 2 = marks es (final es)) (s : List ℕ) :
    allN.Tr M s ↔ ∀ i < 2*es.length, i ∈ final es := by
  rw [allN, tr_all, nEnds_val h0]
  refine forall₂_congr fun i hi => ?_
  rw [Tr, val, h2, val, List.getD_cons_zero, marks, listed_getD _ hi]
  split <;> simp_all

theorem cover_iff {M : Store} (h0 : M 0 = N :: c :: flat es) (s : List ℕ) :
    coverN.Tr M s ↔ ∀ x < N, ∃ i < 2*es.length, endAt es i = x := by
  have v (s : List ℕ) : vertsN.val M s = N := by simp [vertsN, val, h0]
  have key : coverN.Tr M s ↔ N ≤ 2*es.length ∧ ∀ x < 2*es.length, x < N → ∃ i < 2*es.length, endAt es i = x := by
    simp only [coverN, tr_and, tr_no, tr_lt, tr_all, tr_eq, nEnds_val h0, v, not_lt]
    refine and_congr_right fun _ => forall₂_congr fun x _ => ?_
    have (i : ℕ) : (endN (var 0)).val M (i :: x :: s) = endAt es i := endN_val h0 rfl
    simp only [this, val, List.getD_cons_zero, List.getD_cons_succ, not_and, not_forall, not_not, exists_prop]
  rw [key]
  exact ⟨fun ⟨a, b⟩ x hx => b x (by omega) hx, fun h => ⟨few h, fun x _ => h x⟩⟩

/-- The test holds exactly for connected graphs. -/
theorem test_iff (g : Plain N es) {M : Store} (h0 : M 0 = N :: c :: flat es) :
    test.Tr (plan.run M) [] ↔ linked (table N es g.1) := by
  have k0 : plan.run M 0 = N :: c :: flat es := (keep M (by decide)).trans h0
  have v (s : List ℕ) : vertsN.val (plan.run M) s = N := by simp [vertsN, val, k0]
  simp only [test, tr_no, tr_and, tr_lt, v, cover_iff k0, all_iff k0 (plan_run h0), val]
  constructor
  · intro h
    by_cases two : N < 2
    · intro P _ x y
      rw [show x = y from Fin.ext (by omega)]
    · have := not_not.mp fun n => h ⟨two, n⟩
      exact (linked_iff g this.1).mpr this.2
  · rintro conn ⟨two, n⟩
    have cov := covered g conn (not_lt.mp two)
    exact n ⟨cov, (linked_iff g cov).mp conn⟩
end

/-- The class of connected listed graphs. -/
def connected (x : Bits) : Prop := ∃ N K es, ∃ g : Plain N es, x = graphBits N K es ∧ linked (table N es g.1)

/-- Connectivity as a plan and a test. -/
def tested : PlanTest connected where
  plan := plan
  test := .and guard test
  good := good
  fine := fine
  test_fine := by decide
  test_small := by decide
  keep M r h := keep M (by rcases h with rfl | rfl | rfl <;> decide)
  spec xs M h := by
    rw [tr_and, guard_spec, keep M (by decide), h]
    constructor
    · rintro ⟨⟨N, c, es, rfl, g⟩, t⟩
      exact ⟨N, c, es, g, rfl, (test_iff g h).mp t⟩
    · rintro ⟨N, c, es, g, e, conn⟩
      obtain rfl := fields_injective e
      exact ⟨⟨N, c, es, rfl, g⟩, (test_iff g h).mpr conn⟩
  enc := by rintro x ⟨N, c, es, g, rfl, -⟩; exact ⟨_, rfl⟩

/-- One polynomial-time multitape Turing machine decides connectivity. -/
theorem connected_decides : PolyDecides connected := tested.decides.poly
end Reach
end MRCN.Num
