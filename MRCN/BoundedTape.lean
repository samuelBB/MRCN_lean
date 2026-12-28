import MRCN.BoundedCode

/-! # The bounded specification on a Turing machine (C.2)

A plan in the numerical language checks the input, lists the uses of the base
points, finds for each use whether it is the first one and where the next one
is, and writes the bounded specification. So the transformation of Lemma C.2
runs in polynomial time on a multitape machine. -/
set_option autoImplicit false
namespace MRCN.Num.Spec
open Finset (range sum_congr)
open Exp Incidence Incidence.Compute Incidence.Wiring

/-! ## Maps with a preparation, a test and one output -/

/-- Prepare lists 1 to 4, list the output, and keep it if the test holds on the input. -/
def preparedPlan (q : Plan) (g : Exp) (o : Emit) : Plan :=
  .seq (.set 6 (.one g)) (.seq q (.seq (.set 5 o) (.seq (.set 1 (.one (num 0))) (.set 2 (choose (get 6 (num 0)) 5 1)))))

theorem prepared_stack {f : Charge.Bits → Charge.Bits} {q : Plan} {g : Exp} {o : Emit} {G : List ℕ → Prop} (sq : q.straight = true)
    (fq : q.fine = true) (gf : g.fine = true) (of : o.fine = true)
    (keep : ∀ M, q.run M 6 = M 6) (test : ∀ M : Store, g.Tr M [] ↔ G (M 0))
    (yes : ∀ M : Store, G (M 0) → f (encodeFields (M 0)) = encodeFields (o.out (q.run M) []))
    (other : ∀ x, (∀ xs, G xs → x ≠ encodeFields xs) → f x = encodeFields [0]) : StackTime f := by
  classical
  refine .straight (preparedPlan q g o) 2 (encodeFields [0]) (by simp [preparedPlan, Plan.straight, sq]) ?_ (fun xs => ?_)
    fun x h => other x fun xs _ => h xs
  · simp [preparedPlan, Plan.fine, choose, Emit.fine, Exp.fine, Exp.small, Exp.and, Exp.no, fq, gf, of]
  · have s0 : single xs 0 = xs := Function.update_self _ _ _
    have t := test (single xs)
    rw [s0] at t
    let M := Function.update (single xs) 6 [g.val (single xs) []]
    have m0 : M 0 = xs := (Function.update_of_ne (by decide) _ _).trans s0
    have e : (preparedPlan q g o).run (single xs) 2 = if G xs then o.out (q.run M) [] else [0] := by
      simp only [preparedPlan, Plan.run, Function.update_self, choose_out]
      refine if_congr ?_ ?_ rfl
      · rw [← t]
        simp only [Tr, val]
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), keep, Function.update_self]
        rfl
      · rw [Function.update_of_ne (by decide), Function.update_self]
        rfl
    rw [e]
    split
    · rename_i h
      have y := yes M (by rwa [m0])
      rwa [m0] at y
    · rename_i h; exact other _ fun ys hy q => h (fields_injective q ▸ hy)

/-! ## The test of the input -/

def linesN : Exp := get 0 (num 0)
def witnessN : Exp := get 0 (num 1)

/-- If the first test holds, so does the second. -/
def implies (a b : Exp) : Exp := no (.and a (no b))
theorem tr_implies {M : Store} {s : List ℕ} {a b : Exp} : (implies a b).Tr M s ↔ (a.Tr M s → b.Tr M s) := by
  simp [implies, tr_no, tr_and]

/-- Test of triple var 0. -/
def tripleN : Exp :=
  .and (implies (lt (var 0) linesN) (.and (eq (t1 (var 0)) (var 0)) (.and (eq (t2 (var 0)) (num 0)) (eq (t3 (var 0)) (num 2)))))
    (implies (no (lt (var 0) linesN)) (.and (.and (lt (t1 (var 0)) linesN) (lt (t2 (var 0)) witnessN)) (.and (lt (t3 (var 0)) (num 2))
      (.all (var 0) (implies (no (lt (var 0) linesN)) (no (.and (eq (t1 (var 0)) (t1 (var 1))) (eq (t2 (var 0)) (t2 (var 1))))))))))
def specGuard : Exp := .and tripleShape (.and (no (lt nTriples linesN)) (.all nTriples tripleN))

/-- Specifications in the range of the lemma. -/
def GoodSpec (xs : List ℕ) : Prop := ∃ D : Input, xs = specNumbers D ∧ D.WellFormed ∧ D.UniqueKeys

theorem declared_get (n i : ℕ) (h : i < n) (l : List (ℕ × ℕ × ℕ)) : (declared n ++ l).getD i (0,0,0) = (i,0,2) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa [declared] using h)]
  simp [declared, h]

theorem signs_get (n i : ℕ) (l : List (ℕ × ℕ × ℕ)) : (declared n ++ l).getD (n+i) (0,0,0) = l.getD i (0,0,0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [declared])]
  simp [declared, List.getD_eq_getElem?_getD]

theorem guard_iff {M : Store} {a b : ℕ} {ts : List (ℕ × ℕ × ℕ)} (h : M 0 = a :: b :: pack id ts) (s : List ℕ) :
    specGuard.Tr M s ↔ a ≤ ts.length ∧ ∀ i < ts.length, (i < a → ts.getD i (0,0,0) = (i,0,2)) ∧
      (a ≤ i → ((ts.getD i (0,0,0)).1 < a ∧ (ts.getD i (0,0,0)).2.1 < b) ∧ (ts.getD i (0,0,0)).2.2 < 2 ∧
        ∀ j < i, a ≤ j → ¬((ts.getD j (0,0,0)).1 = (ts.getD i (0,0,0)).1 ∧ (ts.getD j (0,0,0)).2.1 = (ts.getD i (0,0,0)).2.1)) := by
  have z : (M 0).getD 0 0 = a := by rw [h]; rfl
  have w : (M 0).getD 1 0 = b := by rw [h]; rfl
  have sh : tripleShape.Tr M s := triple_shape.mpr ⟨a, b, ts, h⟩
  simp only [specGuard, tr_and, sh, true_and, tr_no, tr_lt, tr_all, triples_val h]
  simp only [linesN, val, z, not_lt]
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun _ => ?_
  simp only [tripleN, tr_implies, tr_and, tr_no, tr_lt, tr_eq, tr_all, t1_val h, t2_val h, t3_val h, linesN, witnessN, val, z, w,
    List.getD_cons_zero, List.getD_cons_succ, not_lt]
  refine and_congr (forall_congr' fun _ => ?_) Iff.rfl
  exact ⟨fun ⟨p, q, r⟩ => Prod.ext p (Prod.ext q r), fun e => by rw [e]; exact ⟨rfl, rfl, rfl⟩⟩

theorem spec_guard {M : Store} {s : List ℕ} : specGuard.Tr M s ↔ GoodSpec (M 0) := by
  constructor
  · intro h
    have sh : tripleShape.Tr M s := by simp only [specGuard, tr_and] at h; exact h.1
    obtain ⟨a, b, ts, e⟩ := triple_shape.mp sh
    obtain ⟨le, g⟩ := (guard_iff e s).mp h
    obtain ⟨m, hm⟩ : ∃ m, ts.length = a + m := ⟨ts.length - a, by omega⟩
    let D : Input := ⟨a, b, (ts.drop a).map fun t => (t.1, t.2.1, decide (t.2.2 = 1))⟩
    have at_ (i : ℕ) (hi : i < m) : ts.getD (a+i) (0,0,0) = signCode (D.signs[i]'(by simp [D, hm, hi])) := by
      have b := ((g (a+i) (by omega)).2 (by omega)).2.1
      have e : D.signs[i]'(by simp [D, hm, hi]) = ((ts.getD (a+i) (0,0,0)).1, (ts.getD (a+i) (0,0,0)).2.1, decide ((ts.getD (a+i) (0,0,0)).2.2 = 1)) := by
        simp [D, List.getD_eq_getElem?_getD, show a+i < ts.length by omega]
      rw [e, signCode]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      dsimp only
      generalize (ts.getD (a+i) (0,0,0)).2.2 = c at b ⊢
      interval_cases c <;> rfl
    have len : D.signs.length = m := by simp [D, hm]
    have code : ts = specCode D := by
      refine List.ext_getElem (by simp [specCode, declared, len, hm]; rfl) fun i h1 h2 => ?_
      have x1 : ts[i] = ts.getD i (0,0,0) := by simp [List.getD_eq_getElem?_getD, h1]
      have x2 : (specCode D)[i] = (specCode D).getD i (0,0,0) := by simp [List.getD_eq_getElem?_getD, h2]
      rw [x1, x2, specCode]
      by_cases hi : i < a
      · rw [(g i h1).1 hi]
        exact (declared_get a i hi _).symm
      · obtain ⟨j, rfl⟩ : ∃ j, i = a + j := ⟨i - a, by omega⟩
        have hj : j < m := by omega
        rw [at_ j hj]
        refine Eq.trans ?_ (signs_get a j _).symm
        simp [List.getD_eq_getElem?_getD, len, hj]
    refine ⟨D, by rw [e, specNumbers, ← code], fun i v c hs => ?_, ?_⟩
    · obtain ⟨j, hj, q⟩ := List.mem_iff_getElem.mp hs
      have r := ((g (a+j) (by omega)).2 (by omega)).1
      rw [at_ j (by omega), q] at r
      exact r
    · rw [Input.UniqueKeys, List.Nodup, List.pairwise_iff_getElem]
      intro j i hj hi lt q
      simp only [List.length_map] at hi hj
      have r := ((g (a+i) (by omega)).2 (by omega)).2.2 (a+j) (by omega) (by omega)
      rw [at_ i (by omega), at_ j (by omega)] at r
      simp only [List.getElem_map, Prod.mk.injEq] at q
      exact r q
  · rintro ⟨D, e, wf, unique⟩
    refine (guard_iff (a := D.lines) (b := D.witnesses) (ts := specCode D) e s).mpr ?_
    have len : (specCode D).length = D.lines + D.signs.length := by simp [specCode, declared]
    have at_ (i : ℕ) (hi : i < D.signs.length) : (specCode D).getD (D.lines+i) (0,0,0) = signCode D.signs[i] := by
      rw [specCode, signs_get]
      simp [List.getD_eq_getElem?_getD, hi]
    refine ⟨by omega, fun i hi => ⟨fun lt => declared_get _ _ lt _, fun le => ?_⟩⟩
    obtain ⟨k, rfl⟩ : ∃ k, i = D.lines + k := ⟨i - D.lines, by omega⟩
    rw [at_ k (by omega)]
    refine ⟨wf _ _ _ (List.getElem_mem (by omega : k < D.signs.length)), Bool.toNat_lt _, fun j hj hl q => ?_⟩
    obtain ⟨l, rfl⟩ : ∃ l, j = D.lines + l := ⟨j - D.lines, by omega⟩
    rw [at_ l (by omega)] at q
    have p := List.pairwise_iff_getElem.mp unique l k (by simp; omega) (by simp; omega) (by omega)
    simp only [List.getElem_map] at p
    exact p (Prod.ext q.1 q.2)

theorem specGuard_fine : specGuard.fine = true := by decide

/-! ## Preparation -/

def baseTotal : Exp := .add witnessN (.mul (num 4) linesN)
def supportN (i j : Exp) : Exp := .add (.add witnessN (.mul (num 4) i)) j

/-- The four base points of test var 0. A line test has the third entry 2. -/
def usesN : Emit := .each nTriples
  (.app (.one (supportN (t1 (var 0)) (num 0))) (.app (.one (supportN (t1 (var 0)) (num 1)))
    (.app (.one (less (t3 (var 0)) (num 2) (t2 (var 0)) (supportN (t1 (var 0)) (num 2))))
      (.one (less (t3 (var 0)) (num 2) (supportN (t1 (var 0)) (.add (num 2) (t3 (var 0)))) (supportN (t1 (var 0)) (num 3)))))))

def useAt (i : Exp) : Exp := get 1 i
def firstsN : Emit := .each (len 1) (.one (.all (var 0) (no (eq (useAt (var 0)) (useAt (var 1))))))
def nextsN : Emit := .each (len 1) (.one (.sum (len 1) (.all (.add (var 0) (num 1))
  (no (.and (lt (var 2) (var 0)) (eq (useAt (var 0)) (useAt (var 2))))))))

def constants : List ℕ → Emit
  | [] => .nil
  | a :: l => .app (.one (num a)) (constants l)
theorem constants_out (l : List ℕ) (M : Store) (s : List ℕ) : (constants l).out M s = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [constants, Emit.out, val, ih]; rfl

/-- The bits of the six masks, four for each. -/
def maskBits : List ℕ := [1,0,0,0, 1,0,1,0, 1,1,1,0, 1,0,0,1, 1,1,0,1, 1,0,1,1]
theorem mask_bit : ∀ c < 6, ∀ k < 4, maskBits.getD (4*c+k) 0 = ((masks.getD c 0).testBit k).toNat := by decide

def prepare : Plan := .seq (.set 1 usesN) (.seq (.set 2 firstsN) (.seq (.set 3 nextsN) (.set 4 (constants maskBits))))

section
variable {M : Store} {D : Input} (h : M 0 = specNumbers D)
include h

theorem lines_val (s : List ℕ) : linesN.val M s = D.lines := by simp only [linesN, val, h]; rfl
theorem witness_val (s : List ℕ) : witnessN.val M s = D.witnesses := by simp only [witnessN, val, h]; rfl
theorem tests_val (s : List ℕ) : nTriples.val M s = (tests D).length := by
  rw [triples_val (a := D.lines) (b := D.witnesses) (ts := specCode D) h, specCode_length]
theorem total_val (s : List ℕ) : baseTotal.val M s = baseCount D := by
  simp only [baseTotal, val, lines_val h, witness_val h, baseCount]
theorem support_val (i j : Exp) (s : List ℕ) : (supportN i j).val M s = support D (i.val M s) (j.val M s) := by
  simp only [supportN, val, witness_val h, support]

omit h in
theorem tests_code (i : ℕ) (hi : i < (tests D).length) : let t := (specCode D).getD i (0,0,0)
    ((tests D)[i]).points = [support D t.1 0, support D t.1 1, if t.2.2 < 2 then t.2.1 else support D t.1 2,
      if t.2.2 < 2 then support D t.1 (2+t.2.2) else support D t.1 3] := by
  dsimp only
  have hl : i < D.lines + D.signs.length := by rwa [test_count] at hi
  by_cases lt : i < D.lines
  · rw [specCode, declared_get _ _ lt]
    have e : (tests D)[i] = (support D i 0, support D i 1, support D i 2, support D i 3) := by
      simp only [tests]
      rw [List.getElem_append_left (by simpa using lt)]
      simp
    rw [e]; rfl
  · obtain ⟨j, rfl⟩ : ∃ j, i = D.lines + j := ⟨i - D.lines, by omega⟩
    have hj : j < D.signs.length := by omega
    obtain ⟨⟨a, v, b⟩, q⟩ : ∃ x, x = D.signs[j] := ⟨_, rfl⟩
    have e : (tests D)[D.lines + j] = (support D a 0, support D a 1, v, support D a (if b then 3 else 2)) := by
      simp only [tests]
      rw [List.getElem_append_right (by simp)]
      simp [← q]
    have e' : (specCode D).getD (D.lines + j) (0,0,0) = (a, v, b.toNat) := by
      rw [specCode, signs_get]
      simp [List.getD_eq_getElem?_getD, hj, ← q, signCode]
    rw [e, e']
    cases b <;> rfl

theorem uses_out : usesN.out M [] = uses D := by
  have e : uses D = (List.range (tests D).length).flatMap fun i => ((tests D).getD i (0,0,0,0)).points := by
    have g : tests D = (List.range (tests D).length).map fun i => (tests D).getD i (0,0,0,0) :=
      List.ext_getElem (by simp) fun i h1 h2 => by simp [List.getD_eq_getElem?_getD, h1]
    unfold uses
    conv_lhs => rw [g]
    rw [List.flatMap_map]
  rw [e]
  simp only [usesN, Emit.out, tests_val h]
  refine List.flatMap_congr fun i hi => ?_
  have hi := List.mem_range.mp hi
  have p := tests_code (D := D) i hi
  dsimp only at p
  have q : (tests D).getD i (0,0,0,0) = (tests D)[i] := by simp [List.getD_eq_getElem?_getD, hi]
  have r : M 0 = D.lines :: D.witnesses :: pack id (specCode D) := h
  rw [q, p]
  simp only [val, support_val h, t1_val r, t2_val r, t3_val r, List.getD_cons_zero, List.cons_append, List.nil_append]
end

open scoped Classical in
theorem all_value (n b : Exp) (M : Store) (s : List ℕ) :
    (Exp.all n b).val M s = if ∀ i < n.val M s, b.Tr M (i :: s) then 1 else 0 := by
  have t : (Exp.all n b).Tr M s ↔ _ := tr_all
  by_cases g : ∀ i < n.val M s, b.Tr M (i :: s)
  · rw [if_pos g]
    have q := t.mpr g
    simp only [Tr, Exp.all, val] at q ⊢
    split at q <;> simp_all
  · rw [if_neg g]
    by_contra q
    exact g (t.mp q)

theorem firsts_out {M : Store} {xs : List ℕ} (h : M 1 = xs) :
    firstsN.out M [] = (List.range xs.length).map fun i => (isFirst xs i).toNat := by
  rw [List.map_eq_flatMap]
  simp only [firstsN, Emit.out, val, h]
  refine List.flatMap_congr fun i _ => ?_
  congr 1
  rw [all_value]
  simp only [tr_no, tr_eq, useAt, val, h, List.getD_cons_zero, List.getD_cons_succ, isFirst]
  split <;> rename_i g
  · rw [decide_eq_true g]; rfl
  · rw [decide_eq_false g]; rfl

theorem nexts_out {M : Store} {xs : List ℕ} (h : M 1 = xs) :
    nextsN.out M [] = (List.range xs.length).map (nextUse xs) := by
  classical
  rw [List.map_eq_flatMap]
  simp only [nextsN, Emit.out, val, h]
  refine List.flatMap_congr fun i _ => ?_
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [all_value]
  refine if_congr ?_ rfl rfl
  simp only [tr_no, tr_and, tr_lt, tr_eq, useAt, val, h, List.getD_cons_zero, List.getD_cons_succ]

theorem prepare_run (M : Store) {D : Input} (h : M 0 = specNumbers D) : let L := prepare.run M
    L 0 = specNumbers D ∧ L 1 = uses D ∧ L 2 = (List.range (uses D).length).map (fun i => (isFirst (uses D) i).toNat) ∧
      L 3 = (List.range (uses D).length).map (nextUse (uses D)) ∧ L 4 = maskBits := by
  dsimp only
  simp only [prepare, Plan.run, uses_out h, constants_out]
  rw [firsts_out (xs := uses D) (Function.update_self _ _ _),
    nexts_out (xs := uses D) ((Function.update_of_ne (by decide) _ _).trans (Function.update_self _ _ _))]
  simp [Function.update_of_ne, Function.update_self, h]

theorem prepare_keep (M : Store) : prepare.run M 6 = M 6 := by
  simp only [prepare, Plan.run]
  rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide)]

theorem prepare_fine : prepare.fine = true ∧ prepare.straight = true := by decide

/-! ## Writing the rows -/

def cornerN (u : Exp) (kind : ℕ) : Exp := .add (.add baseTotal (.mul (num 9) u)) (.mul (num 3) (num kind))
/-- Three signs in one row. Variable 0 is the place in the triple. -/
def tripleOut (row corner bit : Exp) : Emit := .each (num 3) (.app (.one row) (.app (.one (.add corner (var 0))) (.one bit)))
def copyRowN (u r : Exp) : Exp := .add (.mul (num 3) u) r
def isFirstN (u : Exp) : Exp := eq (get 2 u) (num 1)
def hasNextN (u : Exp) : Exp := lt (get 3 u) (len 1)

/-- Copy row var 0 of use var 1. -/
def copyOut : Emit :=
  .app (.app (.each (isFirstN (var 1)) (.app (.one (copyRowN (var 2) (var 1))) (.app (.one (useAt (var 2))) (.one (num 0)))))
      (.each (no (isFirstN (var 1))) (tripleOut (copyRowN (var 3) (var 2)) (cornerN (var 3) 0) (num 0))))
    (.app (.each (hasNextN (var 1)) (tripleOut (copyRowN (var 3) (var 2)) (cornerN (get 3 (var 3)) 0) (no (eq (var 2) (var 0)))))
      (.app (tripleOut (copyRowN (var 2) (var 1)) (cornerN (var 2) 1) (no (eq (var 1) (var 0))))
        (tripleOut (copyRowN (var 2) (var 1)) (cornerN (var 2) 2) (eq (var 1) (var 0)))))

/-- Test row var 0 of test var 1. -/
def testOut : Emit := .each (num 4) (tripleOut (.add (.add (.mul (num 3) (len 1)) (.mul (num 6) (var 3))) (var 2))
  (cornerN (.add (.mul (num 4) (var 3)) (var 1)) 1) (get 4 (.add (.mul (num 4) (var 2)) (var 1))))

def boundedOut : Emit :=
  .app (.one (.mul (num 18) nTriples)) (.app (.one (.add baseTotal (.mul (num 9) (len 1))))
    (.app (.each (.mul (num 18) nTriples) (.app (.one (var 0)) (.app (.one (num 0)) (.one (num 2)))))
      (.app (.each (len 1) (.each (num 3) copyOut)) (.each nTriples (.each (num 6) testOut)))))

theorem flag_range (p : Prop) [Decidable p] (f : ℕ → List ℕ) :
    (List.range (if p then 1 else 0)).flatMap f = if p then f 0 else [] := by
  split <;> simp

theorem no_eq_val (a b : Exp) (M : Store) (s : List ℕ) : (no (eq a b)).val M s = (decide (a.val M s ≠ b.val M s)).toNat := by
  simp only [Exp.no, val, eq_val]
  by_cases g : a.val M s = b.val M s <;> simp [g]
theorem eq_bit_val (a b : Exp) (M : Store) (s : List ℕ) : (eq a b).val M s = (decide (a.val M s = b.val M s)).toNat := by
  rw [eq_val]; by_cases g : a.val M s = b.val M s <;> simp [g]
theorem lt_val (a b : Exp) (M : Store) (s : List ℕ) : (lt a b).val M s = if a.val M s < b.val M s then 1 else 0 := rfl

section
variable {M : Store} {D : Input} (h0 : M 0 = specNumbers D) (h1 : M 1 = uses D)
include h0 h1

omit h1 in
theorem corner_val (u : Exp) (kind : ℕ) (s : List ℕ) (j : ℕ) :
    (cornerN u kind).val M s + j = corner (baseCount D) (u.val M s) kind j := by
  simp only [cornerN, val, total_val h0, corner]

omit h1 in
theorem triple_out (row u bit : Exp) (kind : ℕ) (s : List ℕ) : (tripleOut row (cornerN u kind) bit).out M s =
    (List.range 3).flatMap fun j => [row.val M (j :: s), corner (baseCount D) (u.val M (j :: s)) kind j, bit.val M (j :: s)] := by
  simp only [tripleOut, Emit.out, ← corner_val h0]
  rfl

theorem copy_out (h2 : M 2 = (List.range (uses D).length).map fun i => (isFirst (uses D) i).toNat)
    (h3 : M 3 = (List.range (uses D).length).map (nextUse (uses D))) (u r : ℕ) (hu : u < (uses D).length) :
    copyOut.out M [r, u] = copyFields (baseCount D) (uses D) u r := by
  have g2 : (M 2).getD u 0 = (isFirst (uses D) u).toNat := by simp [h2, List.getD_eq_getElem?_getD, hu]
  have g3 : (M 3).getD u 0 = nextUse (uses D) u := by simp [h3, List.getD_eq_getElem?_getD, hu]
  have f1 : (isFirstN (var 1)).val M [r, u] = if isFirst (uses D) u = true then 1 else 0 := by
    simp only [isFirstN, eq_val, val, List.getD_cons_zero, List.getD_cons_succ, g2]
    cases isFirst (uses D) u <;> rfl
  have f2 : (no (isFirstN (var 1))).val M [r, u] = if isFirst (uses D) u = true then 0 else 1 := by
    simp only [Exp.no, val, f1]
    cases isFirst (uses D) u <;> rfl
  have f3 : (hasNextN (var 1)).val M [r, u] = if nextUse (uses D) u < (uses D).length then 1 else 0 := by
    simp only [hasNextN, lt_val, val, List.getD_cons_zero, List.getD_cons_succ, g3, h1]
  have e1 (f : ℕ → List ℕ) : (List.range (if isFirst (uses D) u = true then 0 else 1)).flatMap f = if isFirst (uses D) u = true then [] else f 0 := by
    split <;> simp
  simp only [copyOut, Emit.out, f1, f2, f3, flag_range, e1, triple_out h0, copyRowN, val, no_eq_val, eq_bit_val, useAt,
    List.getD_cons_zero, List.getD_cons_succ, g3, h1, copyFields]
  congr 1
  split <;> simp

theorem test_out (h4 : M 4 = maskBits) (t c : ℕ) (hc : c < 6) :
    testOut.out M [c, t] = testFields (baseCount D) (uses D).length t c := by
  simp only [testOut, Emit.out, triple_out h0, val, List.getD_cons_zero, List.getD_cons_succ, h1, h4, testFields]
  refine List.flatMap_congr fun k hk => List.flatMap_congr fun j _ => ?_
  rw [mask_bit c hc k (List.mem_range.mp hk)]

theorem bounded_out (h2 : M 2 = (List.range (uses D).length).map fun i => (isFirst (uses D) i).toNat)
    (h3 : M 3 = (List.range (uses D).length).map (nextUse (uses D))) (h4 : M 4 = maskBits) :
    boundedOut.out M [] = specNumbers (boundedInput D) := by
  have c : ((List.range (uses D).length).flatMap fun u => (List.range 3).flatMap fun r => copyOut.out M [r, u]) =
      (List.range (uses D).length).flatMap fun u => (List.range 3).flatMap (copyFields (baseCount D) (uses D) u) :=
    List.flatMap_congr fun u hu => List.flatMap_congr fun r _ => copy_out h0 h1 h2 h3 u r (List.mem_range.mp hu)
  have d : ((List.range (tests D).length).flatMap fun t => (List.range 6).flatMap fun c => testOut.out M [c, t]) =
      (List.range (tests D).length).flatMap fun t => (List.range 6).flatMap (testFields (baseCount D) (uses D).length t) :=
    List.flatMap_congr fun t _ => List.flatMap_congr fun c hc => test_out h0 h1 h4 t c (List.mem_range.mp hc)
  rw [bounded_numbers, ← c, ← d]
  simp only [boundedOut, Emit.out, val, tests_val h0, total_val h0, h1, List.getD_cons_zero, List.cons_append, List.nil_append]
end

theorem boundedOut_fine : boundedOut.fine = true := by decide

/-! ## The map -/

open scoped Classical in
/-- Write the bounded specification. Other inputs go to a string that is not a specification. -/
noncomputable def boundMap (x : Charge.Bits) : Charge.Bits :=
  if h : ∃ D : Input, x = specBits D ∧ D.WellFormed ∧ D.UniqueKeys then specBits (boundedInput h.choose) else encodeFields [0]

theorem boundMap_value {D : Input} (wf : D.WellFormed) (unique : D.UniqueKeys) : boundMap (specBits D) = specBits (boundedInput D) := by
  have h : ∃ E : Input, specBits D = specBits E ∧ E.WellFormed ∧ E.UniqueKeys := ⟨D, rfl, wf, unique⟩
  rw [boundMap, dif_pos h, ← specBits_injective h.choose_spec.1]

theorem bound_stack : StackTime boundMap := by
  refine prepared_stack (q := prepare) (g := specGuard) (o := boundedOut) (G := GoodSpec) prepare_fine.2 prepare_fine.1 specGuard_fine
    boundedOut_fine prepare_keep (fun M => spec_guard) (fun M g => ?_) fun x h => ?_
  · obtain ⟨D, e, wf, unique⟩ := g
    obtain ⟨h0, h1, h2, h3, h4⟩ := prepare_run M e
    rw [bounded_out h0 h1 h2 h3 h4, e]
    exact boundMap_value wf unique
  · exact dif_neg fun ⟨D, e, wf, unique⟩ => h _ ⟨D, rfl, wf, unique⟩ e

/-- Realizable sign specifications, as a language of bit strings. -/
def specLanguage (y : Charge.Bits) : Prop := ∃ D : Input, y = specBits D ∧ D.WellFormed ∧ D.UniqueKeys ∧ D.Realizable

/-- At most twelve signs on each line and at most nine at each witness. -/
def Sparse (D : Input) : Prop := (∀ i, D.signs.countP (fun s => decide (s.1 = i)) ≤ 12) ∧ ∀ v, D.signs.countP (fun s => decide (s.2.1 = v)) ≤ 9

/-- The same language with the two bounds. -/
def sparseLanguage (y : Charge.Bits) : Prop := ∃ D : Input, y = specBits D ∧ D.WellFormed ∧ D.UniqueKeys ∧ Sparse D ∧ D.Realizable

theorem bound_correct (x : Charge.Bits) : specLanguage x ↔ sparseLanguage (boundMap x) := by
  by_cases h : ∃ D : Input, x = specBits D ∧ D.WellFormed ∧ D.UniqueKeys
  · obtain ⟨D, rfl, wf, unique⟩ := h
    rw [boundMap_value wf unique]
    have r := bounded_realizable D wf unique
    constructor
    · rintro ⟨E, e, -, -, y⟩
      cases specBits_injective e
      exact ⟨_, rfl, bounded_wf D wf, bounded_unique D wf unique, ⟨bounded_line D, bounded_witness D wf unique⟩, r.mpr y⟩
    · rintro ⟨E, e, -, -, -, y⟩
      cases specBits_injective e
      exact ⟨D, rfl, wf, unique, r.mp y⟩
  · refine iff_of_false (fun ⟨D, e, wf, unique, _⟩ => h ⟨D, e, wf, unique⟩) ?_
    rw [boundMap, dif_neg h]
    rintro ⟨D, e, -⟩
    have e := fields_injective e
    simp [specNumbers] at e

/-- Lemma C.2 on bit lists. A multitape Turing machine computes the bounded
specification in polynomial time. For n lines, p witnesses and γ signs it has
18(n+γ) lines, p+4n+36(n+γ) witnesses and at most 216(n+γ) signs, at most twelve signs on each line
and at most nine at each witness, and it is realizable exactly when the input
is. In each of its realizations the original witnesses keep their numbers,
and each original line is the join of two output witnesses. -/
theorem bounded_tape : PolyTime boundMap ∧ (∀ x, specLanguage x ↔ sparseLanguage (boundMap x)) ∧
    ∀ D : Input, D.WellFormed → D.UniqueKeys → boundMap (specBits D) = specBits (boundedInput D) ∧
      (boundedInput D).lines = 18*(D.lines + D.signs.length) ∧
      (boundedInput D).witnesses = D.witnesses + 4*D.lines + 36*(D.lines + D.signs.length) ∧
      (boundedInput D).signs.length ≤ 216*(D.lines + D.signs.length) ∧ Sparse (boundedInput D) ∧
      ∀ (z : ℕ → Pt) (L : ℕ → Form), (∀ i < (boundedInput D).lines, Source.Genuine (L i) ∧ ∀ v b, (i,v,b) ∈ (boundedInput D).signs →
          if b then 0 < (L i).val (z v) else (L i).val (z v) < 0) → ∀ i < D.lines,
        z (support D i 0) ≠ z (support D i 1) ∧ ∃ G : Form, Source.Genuine G ∧
          (∀ x, G.val x = 0 ↔ det (z (support D i 0)) (z (support D i 1)) x = 0) ∧
          ∀ v b, (i,v,b) ∈ D.signs → if b then 0 < G.val (z v) else G.val (z v) < 0 :=
  ⟨bound_stack.polyTime, bound_correct, fun D wf unique => ⟨boundMap_value wf unique, rfl, rfl, bounded_signs D,
    ⟨bounded_line D, bounded_witness D wf unique⟩, bounded_readout D wf unique⟩⟩

end MRCN.Num.Spec
