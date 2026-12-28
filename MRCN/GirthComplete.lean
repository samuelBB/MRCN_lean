import MRCN.GirthTest
import MRCN.FormulaTape
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Theorem 1.2: unweighted graphs of high girth

For a function l, the class `Girthy l` consists of the simple, connected and
2-degenerate graphs in which every cycle has at least l(N) vertices, where N
is the number of all vertices. A forest has no cycle and satisfies every such
bound. For l(N) = N^(1/2-ε) and for constant l, stretchability reduces to the
rectilinear threshold on this class, and the threshold on this class reduces to
the existential theory of the reals, both on polynomial-time Turing machines. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Num
open Charge DenseOut Incidence.Wiring
open Exp
open scoped Classical

/-! ## Rejecting inputs outside a class -/

/-- A repeated assignment changes one list only. -/
theorem repeat_keep {k : Exp} {c : Emit} {q r : Slot} (M : Store) (h : r ≠ q) : (Plan.iter k (.set q c)).run M r = M r := by
  have all (n : ℕ) : (Plan.set q c).run^[n] M r = M r := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ← ih]; exact Function.update_of_ne h _ _
  exact all _

/-- Inputs outside the class are replaced by a no instance. -/
def keepOnly (C : Bits → Prop) (x : Bits) : Bits := if C x then x else noBits

theorem PlanTest.filter {C : Bits → Prop} (T : PlanTest C) : StackTime (keepOnly C) := by
  let Q : Plan := .seq T.plan (.seq (.set 4 (.one (.and T.test T.test))) (.seq (.set 5 (.app (.one (num 0)) (.one (num 1))))
    (.set 6 (choose (get 4 (num 0)) 0 5))))
  have s1 : (Plan.set 4 (.one (.and T.test T.test))).fine = true := by simp [Plan.fine, Emit.fine, Exp.fine, Exp.and, T.test_fine]
  have s2 : (Plan.seq (.set 5 (.app (.one (num 0)) (.one (num 1)))) (.set 6 (choose (get 4 (num 0)) 0 5))).fine = true := by decide
  have good : Q.Good := T.good.seq (.seq (.straight rfl s1) (.straight rfl s2))
  have fine : Q.fine = true := by
    show (T.plan.fine && ((Plan.set 4 _).fine && _)) = true
    rw [T.fine, s1]; exact s2
  obtain ⟨g, hg⟩ := good
  refine .plan Q 6 noBits g fine (fun xs => hg _ _ (single_fits xs)) (fun xs => ?_) fun x h => if_neg fun c => ?_
  · have spec := T.spec xs (single xs) (Function.update_self _ _ _)
    have k0 : T.plan.run (single xs) 0 = xs := (T.keep _ 0 (.inl rfl)).trans (Function.update_self _ _ _)
    let A := T.plan.run (single xs)
    let B := Function.update (Function.update A 4 [(Exp.and T.test T.test).val A []]) 5 [0, 1]
    have r : Q.run (single xs) 6 = (choose (get 4 (num 0)) 0 5).out B [] := by
      change Function.update B (6 : Slot) _ 6 = _
      exact Function.update_self (6 : Slot) _ _
    have b0 : B 0 = xs := k0
    have b4 : B 4 = [(Exp.and T.test T.test).val A []] := rfl
    have t : (get 4 (num 0)).Tr B [] ↔ C (encodeFields xs) := by
      rw [← spec, Tr, val, b4]
      show (Exp.and T.test T.test).val A [] ≠ 0 ↔ _
      rw [and_val]
      show _ ↔ T.test.Tr A []
      by_cases h : T.test.Tr A [] <;> simp [h]
    rw [r, choose_out, b0, show B 5 = [0, 1] from rfl, keepOnly]
    simp only [t]
    split
    · rfl
    · rfl
  · obtain ⟨xs, e⟩ := T.enc x c
    exact h xs e
end MRCN.Num

namespace MRCN.Girth
open Num Num.Exp DenseOut StarOut Charge Split.Cert Incidence.Wiring
open Split hiding no
open Planar (joined)
open ETR (etrLanguage)
open scoped Classical

/-! ## The class as a plan and a test -/

def classPlan (a b g : ℕ) : Plan := .seq Reach.plan (.seq (.set 3 (.one Reach.test)) (.seq peelPlan (walkPlan a b g)))
def classTest : Exp := .and guard (.and (get 3 (num 0)) (.and (get 4 (num 0)) (get 5 (num 0))))

theorem peel_keep (M : Store) {r : Slot} (h2 : r ≠ 2) (h4 : r ≠ 4) : peelPlan.run M r = M r :=
  (Function.update_of_ne h4 _ _).trans ((repeat_keep _ h2).trans (Function.update_of_ne h2 _ _))
theorem walk_keep (a b g : ℕ) (M : Store) {r : Slot} (h2 : r ≠ 2) (h5 : r ≠ 5) : (walkPlan a b g).run M r = M r :=
  (Function.update_of_ne h5 _ _).trans ((repeat_keep _ h2).trans (Function.update_of_ne h2 _ _))

theorem class_keep (a b g : ℕ) (M : Store) {r : Slot} (h : r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 4 ∧ r ≠ 5) : (classPlan a b g).run M r = M r :=
  (walk_keep a b g _ h.1 h.2.2.2).trans ((peel_keep _ h.1 h.2.2.1).trans ((Function.update_of_ne h.2.1 _ _).trans (Reach.keep M h.1)))

theorem class_spec {a b g N K : ℕ} {es : List (ℕ × ℕ)} (p : Plain N es) {M : Store} (h0 : M 0 = N :: K :: flat es) :
    classTest.Tr ((classPlan a b g).run M) [] ↔ HighGirth a b g (StarOut.table N es p.1) := by
  let A := Reach.plan.run M
  let B := Function.update A 3 [Reach.test.val A []]
  have b0 : B 0 = N :: K :: flat es := (Reach.keep M (by decide)).trans h0
  obtain ⟨l, hl⟩ := peel_run p b0
  let C := peelPlan.run B
  have c0 : C 0 = N :: K :: flat es := (peel_keep B (by decide) (by decide)).trans b0
  obtain ⟨u, hu⟩ := walk_run p c0 a b g
  have r : (classPlan a b g).run M = (walkPlan a b g).run C := rfl
  have d0 : (classPlan a b g).run M 0 = N :: K :: flat es := (class_keep a b g M (by decide)).trans h0
  have d3 : (classPlan a b g).run M 3 = [Reach.test.val A []] :=
    (walk_keep a b g C (by decide) (by decide)).trans ((peel_keep B (by decide) (by decide)).trans (Function.update_self _ _ _))
  have d4 : (classPlan a b g).run M 4 = _ :=
    (walk_keep a b g C (by decide) (by decide)).trans ((congrFun hl 4).trans (Function.update_self _ _ _))
  have d5 : (classPlan a b g).run M 5 = _ := (congrFun hu 5).trans (Function.update_self _ _ _)
  rw [classTest, tr_and, tr_and, tr_and, guard_spec, highGirth_iff (StarOut.table_simple p), Fintype.card_fin, Fintype.card_fin,
    ← Reach.test_iff p h0]
  simp only [Tr, val, d3, d4, d5, List.getD_cons_zero]
  refine (and_iff_right ⟨N, K, es, d0, p⟩).trans (and_congr Iff.rfl (and_congr ?_ ?_)) <;> split <;> simp_all

def tested (a b g : ℕ) : PlanTest (girthInput a b g) where
  plan := classPlan a b g
  test := classTest
  good := Reach.good.seq (.seq (.straight rfl (by decide)) (peel_good.seq (walk_good a b g)))
  fine := by
    show (Reach.plan.fine && ((Plan.set 3 (.one Reach.test)).fine && (peelPlan.fine && (walkPlan a b g).fine))) = true
    rw [Reach.fine, peel_fine, walk_fine]; decide
  test_fine := by decide
  test_small := by decide
  keep M r h := class_keep a b g M (by rcases h with rfl | rfl | rfl <;> decide)
  spec xs M h := by
    constructor
    · intro t
      have t' := (tr_and.mp t).1
      rw [guard_spec, class_keep a b g M (by decide), h] at t'
      obtain ⟨N, K, es, rfl, p⟩ := t'
      exact ⟨N, K, es, p, (class_spec p h).mp t, rfl⟩
    · rintro ⟨N, K, es, p, c, e⟩
      obtain rfl := fields_injective e
      exact (class_spec p h).mpr c
  enc := by rintro x ⟨N, K, es, p, -, rfl⟩; exact ⟨_, rfl⟩

theorem language_iff (a b g : ℕ) (y : Bits) : girthLanguage a b g y ↔ girthInput a b g y ∧ crossLanguage .straight y := by
  constructor
  · rintro ⟨N, K, es, p, c, e, k⟩; exact ⟨⟨N, K, es, p, c, e⟩, N, K, es, p, e, k⟩
  · rintro ⟨⟨N, K, es, p, c, rfl⟩, N', K', es', p', e, k⟩
    obtain ⟨rfl, rfl, rfl⟩ := graphBits_injective e
    exact ⟨_, _, _, p, c, rfl, k⟩

theorem no_cross : ¬crossLanguage .straight noBits := by
  rintro ⟨N, K, es, p, e, k⟩
  obtain ⟨rfl, rfl, rfl⟩ := graphBits_injective (show graphBits 0 1 [] = _ from e)
  exact absurd (k.trans (ETR.opt_le_choose Split.straight (StarOut.table 0 [] p.1))) (by decide)

/-- The threshold on the class reduces to the existential theory of the reals. -/
theorem member_tape (a b g : ℕ) : PolyTime (fun y => (ETR.writer (keepOnly (girthInput a b g) y)).1) ∧
    ∀ y, girthLanguage a b g y ↔ etrLanguage (ETR.writer (keepOnly (girthInput a b g) y)).1 := by
  refine ⟨((tested a b g).filter.comp writer_stack).polyTime, fun y => ?_⟩
  rw [language_iff, ← ETR.writer_correct, keepOnly]
  split
  · exact and_iff_right ‹_›
  · exact iff_of_false (fun h => absurd h.1 ‹_›) no_cross

/-! ## Bounds on the girth -/

/-- Simple, connected, 2-degenerate, and every cycle has at least l(N) vertices. -/
structure Girthy (l : ℕ → ℝ) {X E : Type} [Fintype X] [Fintype E] (G : E → Pair X) : Prop where
  simple : Graph.Simple G
  connected : linked G
  degenerate : degTwo G
  girth : ∀ k p, Loop (joined G) k p → l (Fintype.card X) ≤ k

/-- Listed graphs of the class, with an arbitrary threshold K. -/
def girthyInput (l : ℕ → ℝ) (y : Bits) : Prop := ∃ N K es, ∃ p : Plain N es, Girthy l (table N es p.1) ∧ y = graphBits N K es

/-- The graph lies in the class and has a rectilinear drawing with at least K crossings. -/
def girthyLanguage (l : ℕ → ℝ) (y : Bits) : Prop := ∃ N K es, ∃ p : Plain N es,
  Girthy l (table N es p.1) ∧ y = graphBits N K es ∧ K ≤ Kind.straight.best (table N es p.1)

theorem girthy_iff (l : ℕ → ℝ) (y : Bits) : girthyLanguage l y ↔ girthyInput l y ∧ crossLanguage .straight y := by
  constructor
  · rintro ⟨N, K, es, p, c, e, k⟩; exact ⟨⟨N, K, es, p, c, e⟩, N, K, es, p, e, k⟩
  · rintro ⟨⟨N, K, es, p, c, rfl⟩, N', K', es', p', e, k⟩
    obtain ⟨rfl, rfl, rfl⟩ := graphBits_injective e
    exact ⟨_, _, _, p, c, rfl, k⟩

/-- A cycle needs a vertex. -/
theorem loop_pos {X : Type} [Fintype X] {A : X → X → Prop} {k : ℕ} {p : ℕ → X} (_ : Loop A k p) : 1 ≤ Fintype.card X :=
  Fintype.card_pos_iff.mpr ⟨p 0⟩

theorem input_mono {a b g : ℕ} {l : ℕ → ℝ} (h : ∀ N k : ℕ, 1 ≤ N → 3 ≤ k → g ≤ k → N^a ≤ k^b → l N ≤ k) {y : Bits} (hy : girthInput a b g y) :
    girthyInput l y := by
  obtain ⟨N, K, es, p, c, e⟩ := hy
  exact ⟨N, K, es, p, ⟨c.simple, c.connected, c.degenerate, fun k q o => h _ k (loop_pos o) o.1 (c.girth k q o).1 (c.girth k q o).2⟩, e⟩

theorem input_eq {a b g : ℕ} {l : ℕ → ℝ} (h : ∀ N k : ℕ, 1 ≤ N → 3 ≤ k → (g ≤ k ∧ N^a ≤ k^b ↔ l N ≤ k)) : girthInput a b g = girthyInput l := by
  funext y
  refine propext ⟨input_mono fun N k n t x z => (h N k n t).mp ⟨x, z⟩, ?_⟩
  rintro ⟨N, K, es, p, c, e⟩
  exact ⟨N, K, es, p, ⟨c.simple, c.connected, c.degenerate, fun k q o => (h _ k (loop_pos o) o.1).mpr (c.girth k q o)⟩, e⟩

/-- Hardness on the class: one map whose outputs all lie in the class. -/
def Hard (l : ℕ → ℝ) : Prop := ∃ f, PolyTime f ∧ ∀ x, (stretchLanguage x ↔ girthyLanguage l (f x)) ∧ girthyInput l (f x)

/-- Completeness for the existential theory of the reals: the class is
decidable in polynomial time, stretchability of wiring diagrams reduces to the
threshold on the class, and this threshold reduces to true existential
sentences. Mnëv's theorem, which makes the two ends equivalent, is cited. -/
def Complete (l : ℕ → ℝ) : Prop := PolyDecides (girthyInput l) ∧ Hard l ∧
  ∃ f, PolyTime f ∧ ∀ y, girthyLanguage l y ↔ etrLanguage (f y)

theorem hard_of {a b g : ℕ} (ab : 2*a < b) {l : ℕ → ℝ} (h : ∀ N k : ℕ, 1 ≤ N → 3 ≤ k → g ≤ k → N^a ≤ k^b → l N ≤ k) : Hard l := by
  refine ⟨girthMap a g, (girth_stack a g).polyTime, fun x => ?_⟩
  obtain ⟨c, i⟩ := girth_correct (g := g) ab x
  have j := input_mono h i
  exact ⟨c.trans ((language_iff _ _ _ _).trans ((and_iff_right i).trans ((and_iff_right j).symm.trans (girthy_iff _ _).symm))), j⟩

theorem complete_of {a b g : ℕ} (ab : 2*a < b) {l : ℕ → ℝ} (h : ∀ N k : ℕ, 1 ≤ N → 3 ≤ k → (g ≤ k ∧ N^a ≤ k^b ↔ l N ≤ k)) : Complete l := by
  refine ⟨input_eq h ▸ (tested a b g).decides.poly, hard_of ab fun N k n t x z => (h N k n t).mp ⟨x, z⟩, _, (member_tape a b g).1, fun y => ?_⟩
  rw [girthy_iff, ← input_eq h, ← language_iff]
  exact (member_tape a b g).2 y

/-! ## Theorem 1.2 -/

/-- N to the power 1/2-ε. -/
def nearRoot (e : ℝ) (N : ℕ) : ℝ := (N : ℝ) ^ (1/2 - e)

/-- For ε = p/q the bound is a comparison of integers. -/
theorem root_iff {p q : ℕ} (hq : 0 < q) {N k : ℕ} (hN : 1 ≤ N) : N^(q-2*p) ≤ k^(2*q) ↔ nearRoot (p/q) N ≤ k := by
  have q0 : (0:ℝ) < q := by exact_mod_cast hq
  have n1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have pos : 0 < nearRoot (p/q) N := Real.rpow_pos_of_pos (by linarith) _
  rcases Nat.lt_or_ge q (2*p) with h | h
  · rw [Nat.sub_eq_zero_of_le h.le, pow_zero]
    have small : nearRoot (p/q) N ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos n1 ?_
      have : (q:ℝ) < 2*p := by exact_mod_cast h
      have : (1:ℝ)/2 ≤ p/q := by rw [div_le_div_iff₀ two_pos q0]; linarith
      linarith
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [zero_pow (by omega)]
      exact iff_of_false (by decide) (by rw [Nat.cast_zero, not_le]; exact pos)
    · exact iff_of_true (Nat.one_le_pow _ _ hk) (small.trans (by exact_mod_cast hk))
  · have e : nearRoot (p/q) N ^ (2*q) = (N:ℝ)^(q-2*p) := by
      rw [nearRoot, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_natCast]
      congr 1
      push_cast [Nat.cast_sub h]
      field_simp
    rw [← pow_le_pow_iff_left₀ pos.le (Nat.cast_nonneg k) (show 2*q ≠ 0 by omega), e]
    exact_mod_cast Iff.rfl

theorem root_mono {d e : ℝ} (h : d ≤ e) {N : ℕ} (hN : 1 ≤ N) : nearRoot e N ≤ nearRoot d N :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)

theorem rat_parts (e : ℚ) (pos : 0 < e) : (e : ℝ) = (e.num.toNat : ℝ)/(e.den : ℝ) ∧ 0 < e.den ∧ 2*(e.den-2*e.num.toNat) < 2*e.den := by
  have n := Rat.num_pos.mpr pos
  have c : ((e.num.toNat : ℤ) : ℝ) = e.num := by rw [Int.toNat_of_nonneg n.le]
  have := e.den_pos
  refine ⟨?_, this, by omega⟩
  rw [← Int.cast_natCast (R := ℝ), c]
  exact Rat.cast_def e

/-- Theorem 1.2 for rational ε. The rectilinear threshold is complete for the
existential theory of the reals on the connected 2-degenerate graphs with N
vertices and girth at least N^(1/2-ε). -/
theorem high_girth (e : ℚ) (pos : 0 < e) : Complete (nearRoot e) := by
  obtain ⟨q, hd, ab⟩ := rat_parts e pos
  rw [q]
  exact complete_of (g := 0) ab fun N k n _ => (and_iff_right (Nat.zero_le _)).trans (root_iff hd n)

/-- Theorem 1.2 for real ε. Hardness holds as it stands. An arbitrary real
ε need not be computable, and then the class need not be decidable, so
membership is stated for graphs that are known to lie in the class. -/
theorem high_girth_real (e : ℝ) (pos : 0 < e) : Hard (nearRoot e) ∧
    ∃ f, PolyTime f ∧ ∀ y, girthyInput (nearRoot e) y → (girthyLanguage (nearRoot e) y ↔ etrLanguage (f y)) := by
  constructor
  · obtain ⟨d, d0, de⟩ := exists_rat_btwn pos
    obtain ⟨q, hd, ab⟩ := rat_parts d (by exact_mod_cast d0)
    refine hard_of (g := 0) ab fun N k n _ _ h => (root_mono de.le n).trans ?_
    rw [q]
    exact (root_iff hd n).mp h
  · exact ⟨_, writer_stack.polyTime, fun y h => (girthy_iff _ _).trans ((and_iff_right h).trans (ETR.writer_correct y))⟩

/-- Theorem 1.2 for a fixed girth g. -/
theorem fixed_girth (g : ℕ) : Complete fun _ => g :=
  complete_of (a := 0) (b := 1) (g := g) (by decide) fun N k n t => by
    rw [pow_zero, pow_one, Nat.cast_le]
    exact and_iff_left (by omega)
end MRCN.Girth
