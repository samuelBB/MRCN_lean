import MRCN.NumberGraph
import MRCN.PseudolinearNP
import MRCN.NetSweep
import MRCN.SatOrder

/-! # NP on Turing machines

`PolyDecides V` says that a polynomial-time multitape Turing machine decides
V. `NPTime L` is the usual definition of NP with a deterministic verifier and
certificates of polynomial length. The verifier reads one string that codes
the pair of input and certificate. `PolyDecides.check` builds such a machine
from a test in the numerical language. -/
set_option autoImplicit false
namespace MRCN.Num
open Finset (range sum_congr)
open Charge Machines Machines.Prog Machines.Wire Incidence.Wiring Split.Encoded.Input
open Split hiding no
open Exp

/-! ## Pairs -/

/-- One certificate bit as a block of a prefix code. -/
def mark (b : Bool) : Bits := if b then [true, true, false, true] else [true, false]
/-- The block that separates the certificate from the input. -/
def comma : Bits := [true, true, true, false, false, true]
/-- Input x with certificate w. -/
def pair (x w : Bits) : Bits := w.flatMap mark ++ (comma ++ x)

theorem pair_nil (x : Bits) : pair x [] = comma ++ x := rfl
theorem pair_cons (x w : Bits) (b : Bool) : pair x (b :: w) = mark b ++ pair x w := by simp [pair]

/-- The length is linear. -/
theorem pair_length (x w : Bits) : (pair x w).length ≤ 4*w.length + x.length + 6 := by
  induction w with
  | nil => simp [pair, comma]
  | cons b w ih =>
    rw [pair_cons, List.length_append, List.length_cons]
    have : (mark b).length ≤ 4 := by cases b <;> decide
    omega

theorem pair_injective {x y w u : Bits} (h : pair x w = pair y u) : x = y ∧ w = u := by
  induction w generalizing u with
  | nil =>
    cases u with
    | nil => exact ⟨List.append_cancel_left h, rfl⟩
    | cons b u => rw [pair_nil, pair_cons] at h; cases b <;> simp [comma, mark] at h
  | cons a w ih =>
    cases u with
    | nil => rw [pair_nil, pair_cons] at h; cases a <;> simp [comma, mark] at h
    | cons b u =>
      rw [pair_cons, pair_cons] at h
      have e : a = b := by cases a <;> cases b <;> simp [mark] at h ⊢
      subst e
      obtain ⟨p, q⟩ := ih (List.append_cancel_left h)
      exact ⟨p, by rw [q]⟩

theorem mark_eq (b : Bool) : mark b = true :: natField b.toNat := by cases b <;> simp [mark, natField]
theorem comma_eq : comma = true :: natField 2 := by
  have : Nat.bits 2 = [false, true] := by
    rw [show (2:ℕ) = 2*1 from rfl, Nat.bit0_bits 1 (by decide), Nat.one_bits]
  simp [comma, natField, this]

theorem peel {y : ℕ} {t : Bits} {zs : List ℕ} (h : true :: natField y ++ t = encodeFields zs) :
    ∃ xs, zs = y :: xs ∧ t = encodeFields xs := by
  cases zs with
  | nil => simp [encodeFields] at h
  | cons z zs =>
    rw [fields_cons] at h
    simp only [List.cons_append, List.cons.injEq, true_and, natField, List.append_assoc] at h
    obtain ⟨a, b⟩ := prefix_unique h
    obtain ⟨c, d⟩ := List.append_inj b a
    have e : y = z := by have := congrArg payloadNat c; rwa [payloadNat_bits, payloadNat_bits] at this
    exact ⟨zs, by rw [e], d⟩

def digits (w : Bits) : List ℕ := w.map Bool.toNat

theorem pair_fields (xs : List ℕ) (w : Bits) : pair (encodeFields xs) w = encodeFields (digits w ++ 2 :: xs) := by
  induction w with
  | nil => rw [pair_nil, comma_eq]; exact (fields_cons 2 xs).symm
  | cons b w ih => rw [pair_cons, mark_eq, ih]; exact (fields_cons _ _).symm

theorem pair_inv {x w : Bits} {zs : List ℕ} (h : pair x w = encodeFields zs) :
    ∃ xs, x = encodeFields xs ∧ zs = digits w ++ 2 :: xs := by
  induction w generalizing zs with
  | nil =>
    rw [pair_nil, comma_eq] at h
    obtain ⟨xs, a, b⟩ := peel h
    exact ⟨xs, b, a⟩
  | cons b w ih =>
    rw [pair_cons, mark_eq] at h
    obtain ⟨ys, rfl, e⟩ := peel h
    obtain ⟨xs, a, rfl⟩ := ih e
    exact ⟨xs, a, rfl⟩

/-! ## Decision machines -/

/-- A multitape Turing machine answers 1 exactly on V, in polynomial time. -/
def PolyDecides (V : Bits → Prop) : Prop := ∃ f, PolyTime f ∧ ∀ y, f y = [true] ↔ V y

/-- NP with a deterministic polynomial-time verifier. -/
def NPTime (L : Bits → Prop) : Prop := ∃ V, PolyDecides V ∧ ∃ c d : ℕ, ∀ x,
  L x ↔ ∃ w : Bits, w.length ≤ c*(x.length+1)^d ∧ V (pair x w)

/-- Keep the first bit only. -/
theorem first_stack : StackTime fun y => [y.head? == some true] := by
  refine ⟨(pop (.inr 2)).bind fun c => drain ;; say [c == some (some true)], .fixed 2*.input + .fixed 4, fun y => ?_⟩
  have key (c : Option Cell) (s : Stacks (Work Reg) Cell) (h : (s (.inr 2)).length ≤ y.length)
      (r : Runs (pop (.inr 2)) (input y) c s 1) : ∃ s, Runs ((pop (.inr 2)).bind fun c => drain ;; say [c == some (some true)])
        (input y) () s (2*y.length + 4) ∧ s (.inr 2) = word [c == some (some true)] := by
    obtain ⟨u, k, e⟩ := drain_runs s
    refine ⟨_, Runs.mono (r.bind (q := fun c => drain ;; say [c == some (some true)]) (k.andThen (say_runs _ u))) ?_, by simp [e, word]⟩
    simp only [List.length_singleton]; omega
  cases y with
  | nil => exact key none _ (by simp [input, word]) (Runs.none (by simp [input, word]))
  | cons b y =>
    have := key (some (some b)) _ (by simp [word]) (Runs.some (l := word y) (by simp [input, word]))
    cases b <;> exact this

/-- As `PolyDecides`, for a stack program. Such maps can be composed. -/
def StackDecides (V : Bits → Prop) : Prop := ∃ f, StackTime f ∧ ∀ y, f y = [true] ↔ V y

theorem StackDecides.poly {V : Bits → Prop} (h : StackDecides V) : PolyDecides V := by
  obtain ⟨f, a, b⟩ := h
  exact ⟨f, a.polyTime, b⟩

/-- Every store that occurs has polynomial size in the size of the first. -/
def Plan.Good (p : Plan) : Prop := ∃ g : Bound, ∀ (n : ℕ) (M : Store), Fits n M →
  p.Safe (g.eval n) M ∧ Fits (g.eval n) (p.run M)

theorem Plan.Good.straight {p : Plan} (s : p.straight = true) (f : p.fine = true) : p.Good :=
  ⟨p.grow, fun _ _ h => p.safe_straight s f h⟩

theorem StackDecides.plan {V : Bits → Prop} (p : Plan) (r : Slot) (good : p.Good) (fine : p.fine = true)
    (h : ∀ xs, V (encodeFields xs) ↔ p.run (single xs) r ≠ []) (other : ∀ y, V y → ∃ xs, y = encodeFields xs) : StackDecides V := by
  classical
  obtain ⟨b, hb⟩ := good
  let g : Bits → Bits := fun y => if e : ∃ xs, y = encodeFields xs then encodeFields (p.run (single e.choose) r) else [false]
  have gv (xs : List ℕ) : g (encodeFields xs) = encodeFields (p.run (single xs) r) := by
    have e : ∃ ys, encodeFields xs = encodeFields ys := ⟨xs, rfl⟩
    simp only [g, dif_pos e, ← fields_injective e.choose_spec]
  have go (y : Bits) (n : ∀ xs, y ≠ encodeFields xs) : g y = [false] := dif_neg fun ⟨xs, e⟩ => n xs e
  refine ⟨_, (StackTime.plan p r [false] b fine (fun xs => hb _ _ (single_fits xs)) gv go).comp first_stack, fun y => ?_⟩
  simp only [Function.comp_apply]
  by_cases e : ∃ xs, y = encodeFields xs
  · obtain ⟨xs, rfl⟩ := e
    rw [gv, h]
    cases p.run (single xs) r with
    | nil => simp [encodeFields]
    | cons a l => rw [fields_cons]; simp
  · rw [go y fun xs h => e ⟨xs, h⟩]
    exact iff_of_false (by simp) fun v => e (other y v)

theorem PolyDecides.straight {V : Bits → Prop} (p : Plan) (r : Slot) (s : p.straight = true) (fine : p.fine = true)
    (h : ∀ xs, V (encodeFields xs) ↔ p.run (single xs) r ≠ []) (other : ∀ y, V y → ∃ xs, y = encodeFields xs) : PolyDecides V :=
  (StackDecides.plan p r (.straight s fine) fine h other).poly

/-! ## Tests with a certificate -/

/-- Position of the separator. -/
def cutAt : Exp := .sum (len 0) (less (.sum (.add (var 0) (num 1)) (.eq (get 0 (var 0)) (num 2))) (num 1) (num 1) (num 0))
/-- List 0 is a certificate, a separator and an input. -/
def paired : Exp := .and (lt cutAt (len 0)) (.all cutAt (lt (get 0 (var 0)) (num 2)))
def splitPlan : Plan := .seq (.set 6 (.one paired)) (.seq (.set 1 (.each cutAt (.one (get 0 (var 0)))))
  (.set 0 (.each (.sub (len 0) (.add cutAt (num 1))) (.one (get 0 (.add (.add cutAt (num 1)) (var 0)))))))
/-- Accept if the pair is well formed and the test t holds after the plan p. -/
def checkPlan (p : Plan) (t : Exp) : Plan := .seq splitPlan (.seq p (.set 5 (.each (.and (get 6 (num 0)) t) (.one (num 0)))))

theorem cut_first (zs : List ℕ) (M : Store) (h : M 0 = zs) (s : List ℕ) :
    cutAt.val M s = Sat.firstHit (fun i => zs.getD i 0 = 2) zs.length := by
  simp only [cutAt, val, eq_val, h, List.getD_cons_zero]; rfl

theorem digit_lt (w : Bits) : ∀ x ∈ digits w, x < 2 := by
  intro x hx
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx
  cases b <;> decide

theorem digits_getD (w : Bits) (i : ℕ) : (digits w).getD i 0 = (w.getD i false).toNat := by
  simp only [digits, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> rfl

theorem cut_pair (w : Bits) (xs : List ℕ) (M : Store) (h : M 0 = digits w ++ 2 :: xs) (s : List ℕ) :
    cutAt.val M s = (digits w).length := by
  rw [cut_first _ M h]
  refine Sat.firstHit_some _ _ (by simp) (by simp [List.getD_eq_getElem?_getD]) fun i hi e => ?_
  have m : (digits w)[i] ∈ digits w := List.getElem_mem hi
  have := digit_lt w _ m
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, List.getElem?_eq_getElem hi, Option.getD_some] at e
  omega

theorem split_pair (w : Bits) (xs : List ℕ) : let L := splitPlan.run (single (digits w ++ 2 :: xs))
    L 0 = xs ∧ L 1 = digits w ∧ L 6 = [1] := by
  intro L
  let zs := digits w ++ 2 :: xs
  have zl : zs.length = (digits w).length + 1 + xs.length := by simp [zs]; omega
  let M1 : Store := Function.update (single zs) 6 [paired.val (single zs) []]
  have s0 : single zs 0 = zs := Function.update_self _ _ _
  have m0 : M1 0 = zs := (Function.update_of_ne (by decide) _ _).trans s0
  let M2 : Store := Function.update M1 1 ((Emit.each cutAt (.one (get 0 (var 0)))).out M1 [])
  have m2 : M2 0 = zs := (Function.update_of_ne (by decide) _ _).trans m0
  have hL : L = Function.update M2 0 ((Emit.each (.sub (len 0) (.add cutAt (num 1))) (.one (get 0 (.add (.add cutAt (num 1)) (var 0))))).out M2 []) := rfl
  have flag : paired.Tr (single zs) [] := by
    rw [paired, tr_and, tr_lt, tr_all, cut_pair w xs _ s0]
    refine ⟨by simp only [val, s0]; omega, fun i hi => ?_⟩
    simp only [tr_lt, val, s0, List.getD_cons_zero, zs]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
    exact digit_lt w _ (List.getElem_mem hi)
  refine ⟨?_, ?_, ?_⟩
  · rw [hL, Function.update_self]
    simp only [Emit.out, val, cut_pair w xs _ m2, m2, List.getD_cons_zero]
    obtain ⟨a, b⟩ := list_out (zs.length - ((digits w).length + 1)) fun i => zs.getD ((digits w).length + 1 + i) 0
    refine list_ext (by rw [a]; omega) fun i hi => ?_
    rw [a] at hi
    rw [b i hi]
    simp only [zs, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), show (digits w).length + 1 + i - (digits w).length = i + 1 by omega, List.getElem?_cons_succ]
  · rw [hL, Function.update_of_ne (by decide)]
    change (Emit.each cutAt (.one (get 0 (var 0)))).out M1 [] = _
    simp only [Emit.out, val, cut_pair w xs _ m0, m0, List.getD_cons_zero]
    obtain ⟨a, b⟩ := list_out (digits w).length fun i => zs.getD i 0
    refine list_ext a fun i hi => ?_
    rw [a] at hi
    rw [b i hi]
    simp only [zs, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left hi]
  · rw [hL, Function.update_of_ne (by decide)]
    change [paired.val (single zs) []] = [1]
    have : paired.val (single zs) [] = 1 := by
      classical
      unfold paired at flag ⊢
      rw [and_val, if_pos (tr_and.mp flag)]
    rw [this]

theorem split_flag (zs : List ℕ) (h : (splitPlan.run (single zs)) 6 ≠ [0]) : ∃ w xs, zs = digits w ++ 2 :: xs := by
  classical
  have s0 : single zs 0 = zs := Function.update_self _ _ _
  have e : (splitPlan.run (single zs)) 6 = [paired.val (single zs) []] := rfl
  have t : paired.Tr (single zs) [] := fun z => h (by rw [e, z])
  rw [paired, tr_and, tr_lt, tr_all, cut_first zs _ s0] at t
  simp only [val, tr_lt, s0, List.getD_cons_zero] at t
  obtain ⟨lt, small⟩ := t
  have ex : ∃ i < zs.length, zs.getD i 0 = 2 := by
    by_contra n
    push_neg at n
    rw [Sat.firstHit_none _ _ n] at lt
    omega
  obtain ⟨-, two, -⟩ := Sat.firstHit_spec _ _ ex
  let k := Sat.firstHit (fun i => zs.getD i 0 = 2) zs.length
  have hk : k < zs.length := lt
  have two : zs.getD k 0 = 2 := two
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at two
  refine ⟨(zs.take k).map fun x => decide (x = 1), zs.drop (k+1), ?_⟩
  have d : digits ((zs.take k).map fun x => decide (x = 1)) = zs.take k := by
    unfold digits
    rw [List.map_map]
    refine (List.map_congr_left fun x hx => ?_).trans (List.map_id _)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [List.length_take] at hi
    have := small i (by omega)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < zs.length by omega), Option.getD_some] at this
    simp only [List.getElem_take, Function.comp_apply, id_eq]
    by_cases o : zs[i] = 1
    · simp [o]
    · simp [o]; omega
  rw [d, ← two, List.getElem_cons_drop, List.take_append_drop]

/-- A test in the numerical language decides pairs in polynomial time. -/
theorem StackDecides.check {A : Bits → Bits → Prop} (p : Plan) (t : Exp) (s : p.straight = true) (f1 : p.fine = true)
    (f2 : t.fine = true) (keep : ∀ M, p.run M 6 = M 6)
    (h : ∀ xs w (M : Store), M 0 = xs → M 1 = digits w → (t.Tr (p.run M) [] ↔ A (encodeFields xs) w))
    (enc : ∀ x w, A x w → ∃ xs, x = encodeFields xs) : StackDecides fun y => ∃ x w, y = pair x w ∧ A x w := by
  classical
  have out (zs : List ℕ) : (checkPlan p t).run (single zs) 5 ≠ [] ↔
      (get 6 (num 0)).Tr (p.run (splitPlan.run (single zs))) [] ∧ t.Tr (p.run (splitPlan.run (single zs))) [] := by
    have e : (checkPlan p t).run (single zs) 5 =
        (Emit.each (.and (get 6 (num 0)) t) (.one (num 0))).out (p.run (splitPlan.run (single zs))) [] := by
      change Function.update (p.run (splitPlan.run (single zs))) (5 : Slot) _ 5 = _
      exact Function.update_self (5 : Slot) _ _
    rw [e, Emit.out, and_val]
    split
    · rename_i a; exact iff_of_true (by simp [Emit.out]) a
    · rename_i a; exact iff_of_false (by simp) a
  have flag (zs : List ℕ) : (get 6 (num 0)).Tr (p.run (splitPlan.run (single zs))) [] ↔ (splitPlan.run (single zs)) 6 ≠ [0] := by
    have e : (splitPlan.run (single zs)) 6 = [paired.val (single zs) []] := rfl
    simp only [Tr, val, keep, e, List.getD_cons_zero, ne_eq, List.cons.injEq, and_true]
  have fine : (checkPlan p t).fine = true := by
    have a : splitPlan.fine = true := by decide
    simp [checkPlan, Plan.fine, a, f1, Emit.fine, Exp.and, Exp.fine, Exp.small, f2]
  refine .plan (checkPlan p t) 5 (.straight (by simp [checkPlan, splitPlan, Plan.straight, s]) fine) fine (fun zs => ?_) ?_
  · rw [out, flag]
    constructor
    · rintro ⟨x, w, e, a⟩
      obtain ⟨xs, rfl, rfl⟩ := pair_inv e.symm
      obtain ⟨l0, l1, l6⟩ := split_pair w xs
      exact ⟨by rw [l6]; decide, (h xs w _ l0 l1).mpr a⟩
    · rintro ⟨a, b⟩
      obtain ⟨w, xs, rfl⟩ := split_flag zs a
      obtain ⟨l0, l1, -⟩ := split_pair w xs
      exact ⟨encodeFields xs, w, (pair_fields xs w).symm, (h xs w _ l0 l1).mp b⟩
  · rintro y ⟨x, w, rfl, a⟩
    obtain ⟨xs, rfl⟩ := enc x w a
    exact ⟨_, pair_fields xs w⟩

theorem PolyDecides.check {A : Bits → Bits → Prop} (p : Plan) (t : Exp) (s : p.straight = true) (f1 : p.fine = true)
    (f2 : t.fine = true) (keep : ∀ M, p.run M 6 = M 6)
    (h : ∀ xs w (M : Store), M 0 = xs → M 1 = digits w → (t.Tr (p.run M) [] ↔ A (encodeFields xs) w))
    (enc : ∀ x w, A x w → ∃ xs, x = encodeFields xs) : PolyDecides fun y => ∃ x w, y = pair x w ∧ A x w :=
  (StackDecides.check p t s f1 f2 keep h enc).poly

/-- A counted checker whose answers a machine computes puts its language in NP. -/
theorem NPTime.of_verifier {L : Bits → Prop} {V : Bits → Bits → Bool × ℕ} (T : Split.Cert.Verifier L V)
    (h : PolyDecides fun y => ∃ x w, y = pair x w ∧ (V x w).1 = true) : NPTime L := by
  obtain ⟨c, d, a, -⟩ := T.polynomial
  refine ⟨_, h, c, d, fun x => (a x).trans (exists_congr fun w => and_congr_right fun _ => ?_)⟩
  exact ⟨fun v => ⟨x, w, rfl, v⟩, fun ⟨y, u, e, v⟩ => by obtain ⟨rfl, rfl⟩ := pair_injective e; exact v⟩

end MRCN.Num
