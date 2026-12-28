import MRCN.BoundedOutput
import MRCN.TripleTape

/-! # Coding sign specifications as lists of numbers (C.2)

A specification is written as the number of lines, the number of witnesses,
one triple (i,0,2) for each line i, and one triple (i,v,b) for each sign. So
the length of the input is at least the number of its lines and signs. This
file writes the code of the bounded specification with explicit loops. -/
set_option autoImplicit false
namespace MRCN.Incidence.Compute
open Finset (range sum_congr)
open Incidence.Wiring

def declared (n : ℕ) : List (ℕ × ℕ × ℕ) := (List.range n).map fun i => (i,0,2)
def specCode (D : Input) : List (ℕ × ℕ × ℕ) := declared D.lines ++ D.signs.map signCode
def specNumbers (D : Input) : List ℕ := D.lines :: D.witnesses :: pack id (specCode D)
def specBits (D : Input) : List Bool := encodeFields (specNumbers D)

theorem specCode_length (D : Input) : (specCode D).length = (tests D).length := by
  rw [test_count]; simp [specCode, declared]

theorem specBits_injective {D E : Input} (h : specBits D = specBits E) : D = E := by
  have e := fields_injective h
  simp only [specNumbers, List.cons.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  have e := pack_injective Function.injective_id e3
  rw [specCode, specCode, e1] at e
  have inj : Function.Injective signCode := by
    rintro ⟨i, v, b⟩ ⟨j, w, c⟩ q
    simp only [signCode, Prod.mk.injEq] at q
    obtain ⟨rfl, rfl, q⟩ := q
    cases b <;> cases c <;> simp at q ⊢
  have s := List.map_injective_iff.mpr inj (List.append_cancel_left e)
  cases D; cases E; cases e1; cases e2; cases s; rfl

/-! ## Rows with explicit numbers -/

/-- The row r with number i, in three fields for each sign. -/
def rowFields (i : ℕ) (r : List Sign) : List ℕ := r.flatMap fun s => [i, s.1, s.2.toNat]

theorem rowFields_append (i : ℕ) (a b : List Sign) : rowFields i (a ++ b) = rowFields i a ++ rowFields i b := List.flatMap_append

theorem rowFields_triple (i B u kind : ℕ) (σ : ℕ → Bool) :
    rowFields i (triple B u kind σ) = (List.range 3).flatMap fun j => [i, corner B u kind j, (σ j).toNat] := by
  rw [rowFields, triple, List.flatMap_map]

def tableFields (k : ℕ) (rs : List (List Sign)) : List ℕ := pack signCode (rowSigns k rs)

theorem tableFields_nil (k : ℕ) : tableFields k [] = [] := rfl

theorem tableFields_append (k : ℕ) (a b : List (List Sign)) :
    tableFields k (a ++ b) = tableFields k a ++ tableFields (k + a.length) b := by
  induction a generalizing k with
  | nil => rfl
  | cons r a ih =>
    have e (rs : List (List Sign)) : tableFields k (r :: rs) = pack signCode (r.map fun s => (k,s.1,s.2)) ++ tableFields (k+1) rs := by
      simp [tableFields, rowSigns, pack]
    rw [List.cons_append, e, e, ih, List.append_assoc, List.length_cons, Nat.add_right_comm k 1, Nat.add_assoc k]

theorem tableFields_one (k : ℕ) (r : List Sign) : tableFields k [r] = rowFields k r := by
  simp [tableFields, rowSigns, pack, rowFields, signCode, List.flatMap_map]

theorem tableFields_block (f : ℕ → List (List Sign)) (c : ℕ) (n k : ℕ) (h : ∀ i, (f i).length = c) :
    tableFields k ((List.range n).flatMap f) = (List.range n).flatMap fun i => tableFields (k + c*i) (f i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have l : ((List.range n).flatMap f).length = c*n := by
      simp [List.length_flatMap, h, List.map_const', Nat.mul_comm]
    rw [List.range_succ, List.flatMap_append, tableFields_append, ih, List.flatMap_append, l]
    simp

theorem tableFields_map (f : ℕ → List Sign) (n k : ℕ) :
    tableFields k ((List.range n).map f) = (List.range n).flatMap fun i => rowFields (k + i) (f i) := by
  rw [List.map_eq_flatMap, tableFields_block (fun i => [f i]) 1 n k fun _ => rfl]
  exact List.flatMap_congr fun i _ => by rw [tableFields_one, Nat.one_mul]

/-! ## Neighbors in the use list -/

/-- No earlier use of the same point. -/
def isFirst (xs : List ℕ) (i : ℕ) : Bool := decide (∀ j < i, xs.getD j 0 ≠ xs.getD i 0)

/-- Position of the next use of the same point, or the length of the list. -/
def nextUse (xs : List ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ range xs.length, if ∀ l < j+1, ¬(i < l ∧ xs.getD l 0 = xs.getD i 0) then 1 else 0

theorem count_before (q : ℕ → Prop) [DecidablePred q] (n m : ℕ) (hm : m ≤ n) (no : ∀ l < m, ¬q l) (yes : m < n → q m) :
    (∑ j ∈ range n, if ∀ l < j+1, ¬q l then 1 else 0) = m := by
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have : (range n).filter (fun j => ∀ l < j+1, ¬q l) = range m := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨a, b⟩
      by_contra lt
      exact b m (by omega) (yes (by omega))
    · exact fun lt => ⟨by omega, fun l hl => no l (by omega)⟩
  rw [this, Finset.card_range]

theorem neighbors_value (xs : List ℕ) (i : ℕ) (hi : i < xs.length) :
    neighbors xs (xs.getD i 0) i = (isFirst xs i, if nextUse xs i < xs.length then some (nextUse xs i) else none) := by
  obtain ⟨x, hx⟩ : ∃ x, x = xs.getD i 0 := ⟨_, rfl⟩
  let p : ℕ → Bool := fun j => xs[j]? == some x
  have hp {j : ℕ} (hj : j < xs.length) : p j = true ↔ xs.getD j 0 = x := by
    simp [p, List.getD_eq_getElem?_getD, hj]
  have pi : p i = true := (hp hi).mpr hx.symm
  obtain ⟨m, hm⟩ : ∃ m, xs.length = i + (m+1) := ⟨xs.length - i - 1, by omega⟩
  have parts : List.range xs.length = List.range i ++ i :: List.range' (i+1) m := by
    rw [hm, List.range_eq_range', List.range_eq_range', ← List.range'_append (s := 0) (m := i) (n := m+1) (step := 1)]
    simp [List.range'_succ]
  have fib : fiber xs x = (List.range i).filter p ++ i :: (List.range' (i+1) m).filter p := by
    rw [fiber, parts, List.filter_append, List.filter_cons, if_pos pi]
  have notin : i ∉ (List.range i).filter p := fun h => absurd (List.mem_range.mp (List.mem_filter.mp h).1) (lt_irrefl _)
  have idx : (fiber xs x).idxOf i = ((List.range i).filter p).length := by
    rw [fib, List.idxOf_append_of_notMem notin, List.idxOf_cons_self, Nat.add_zero]
  have first : ((fiber xs x).idxOf i == 0) = isFirst xs i := by
    rw [idx, isFirst, beq_eq_decide]
    refine decide_eq_decide.mpr ?_
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    refine ⟨fun h j hj => ?_, fun h j hj => ?_⟩
    · have := h j (List.mem_range.mpr hj)
      rwa [hp (by omega), hx] at this
    · have lj := List.mem_range.mp hj
      rw [hp (by omega), hx]
      exact h j lj
  have next : (fiber xs x)[(fiber xs x).idxOf i + 1]? = (List.range' (i+1) m).find? p := by
    rw [idx, fib, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_cons_succ, ← List.head?_filter,
      List.head?_eq_getElem?]
  have last : (List.range' (i+1) m).find? p = if nextUse xs i < xs.length then some (nextUse xs i) else none := by
    cases h : (List.range' (i+1) m).find? p with
    | none =>
      rw [List.find?_range'_eq_none] at h
      have e : nextUse xs i = xs.length := by
        refine count_before (fun l => i < l ∧ xs.getD l 0 = xs.getD i 0) _ _ le_rfl (fun l hl => ?_) fun lt => absurd lt (lt_irrefl _)
        rintro ⟨a, b⟩
        have c := h l (by omega) (by omega)
        rw [(hp hl).mpr (b.trans hx.symm)] at c
        cases c
      rw [if_neg (by omega)]
    | some n =>
      rw [List.find?_range'_eq_some] at h
      obtain ⟨h1, h2, h3⟩ := h
      simp only [List.mem_range'_1] at h2
      have hn : n < xs.length := by omega
      have e : nextUse xs i = n := by
        refine count_before (fun l => i < l ∧ xs.getD l 0 = xs.getD i 0) _ _ hn.le (fun l hl => ?_)
          fun _ => ⟨by omega, ((hp hn).mp h1).trans hx⟩
        rintro ⟨a, b⟩
        have c := h3 l (by omega) hl
        rw [(hp (by omega)).mpr (b.trans hx.symm)] at c
        cases c
      rw [e, if_pos hn]
  rw [← hx, neighbors]
  exact Prod.ext first (next.trans last)

/-! ## The table with explicit loops -/

/-- Fields of copy row r at use u. -/
def copyFields (B : ℕ) (xs : List ℕ) (u r : ℕ) : List ℕ :=
  (if isFirst xs u then [3*u+r, xs.getD u 0, 0] else (List.range 3).flatMap fun j => [3*u+r, corner B u 0 j, 0]) ++
  ((if nextUse xs u < xs.length then (List.range 3).flatMap fun j => [3*u+r, corner B (nextUse xs u) 0 j, (decide (r ≠ j)).toNat] else []) ++
  (((List.range 3).flatMap fun j => [3*u+r, corner B u 1 j, (decide (r ≠ j)).toNat]) ++
    ((List.range 3).flatMap fun j => [3*u+r, corner B u 2 j, (decide (r = j)).toNat])))

/-- Fields of test row c of test t. -/
def testFields (B U t c : ℕ) : List ℕ := (List.range 4).flatMap fun k => (List.range 3).flatMap fun j =>
  [3*U+6*t+c, corner B (4*t+k) 1 j, ((masks.getD c 0).testBit k).toNat]

theorem copy_fields (B : ℕ) (xs : List ℕ) (u : ℕ) (hu : u < xs.length) :
    tableFields (3*u) (copyRows B xs (xs.getD u 0) u) = (List.range 3).flatMap (copyFields B xs u) := by
  rw [copyRows, neighbors_value xs u hu, copyRowsFrom, tableFields_map]
  refine List.flatMap_congr fun r _ => ?_
  dsimp only
  have b1 (j : ℕ) : (r != j) = decide (r ≠ j) := by by_cases h : r = j <;> simp [h]
  have b2 (j : ℕ) : (r == j) = decide (r = j) := by rw [beq_eq_decide]
  rw [rowFields_append, rowFields_append, rowFields_append, rowFields_triple, rowFields_triple, copyFields, List.append_assoc, List.append_assoc]
  simp only [b1, b2]
  congr 1
  · split
    · rfl
    · rw [rowFields_triple]; rfl
  · congr 1
    split
    · simp only [Option.toList, List.flatMap_cons, List.flatMap_nil, List.append_nil, rowFields_triple]
    · rfl

theorem test_fields (B U t : ℕ) : tableFields (3*U+6*t) (testRows B t) = (List.range 6).flatMap (testFields B U t) := by
  have e : testRows B t = (List.range 6).map fun c => (List.range 4).flatMap fun k => triple B (4*t+k) 1 fun _ => (masks.getD c 0).testBit k := rfl
  rw [e, tableFields_map]
  refine List.flatMap_congr fun c _ => ?_
  rw [rowFields, List.flatMap_assoc]
  exact List.flatMap_congr fun k _ => rowFields_triple _ _ _ _ _

theorem table_fields (D : Input) : tableFields 0 (table D) =
    ((List.range (uses D).length).flatMap fun u => (List.range 3).flatMap (copyFields (baseCount D) (uses D) u)) ++
      (List.range (tests D).length).flatMap fun t => (List.range 6).flatMap (testFields (baseCount D) (uses D).length t) := by
  have z : ((uses D).zipIdx.flatMap fun (x,i) => copyRows (baseCount D) (uses D) x i) =
      (List.range (uses D).length).flatMap fun i => copyRows (baseCount D) (uses D) ((uses D).getD i 0) i := by
    rw [zip_by_position, List.flatMap_map, ← List.map_coe_finRange, List.flatMap_map]
    refine List.flatMap_congr fun i _ => ?_
    simp [List.getD_eq_getElem?_getD]
  have l : ((List.range (uses D).length).flatMap fun i => copyRows (baseCount D) (uses D) ((uses D).getD i 0) i).length = 3*(uses D).length := by
    simp [List.length_flatMap, copy_count, List.map_const', Nat.mul_comm]
  have tb : table D = ((uses D).zipIdx.flatMap fun (x,i) => copyRows (baseCount D) (uses D) x i) ++
    (List.range (tests D).length).flatMap (testRows (baseCount D)) := rfl
  rw [tb, z, tableFields_append, l, tableFields_block _ 3 _ _ fun i => copy_count _ _ _ i, tableFields_block _ 6 _ _ (test_rows_count _)]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · refine List.flatMap_congr fun u hu => ?_
    rw [Nat.zero_add, copy_fields _ _ _ (List.mem_range.mp hu)]
  · refine List.flatMap_congr fun t _ => ?_
    rw [Nat.zero_add, test_fields]

theorem bounded_numbers (D : Input) : specNumbers (boundedInput D) =
    18*(tests D).length :: (baseCount D + 9*(uses D).length) ::
      (((List.range (18*(tests D).length)).flatMap fun i => [i, 0, 2]) ++
      (((List.range (uses D).length).flatMap fun u => (List.range 3).flatMap (copyFields (baseCount D) (uses D) u)) ++
      (List.range (tests D).length).flatMap fun t => (List.range 6).flatMap (testFields (baseCount D) (uses D).length t))) := by
  have a : (boundedInput D).lines = 18*(tests D).length := by rw [(bounded_size D).1, table_count]
  have s : pack id (specCode (boundedInput D)) = pack id (declared (18*(tests D).length)) ++ tableFields 0 (table D) := by
    rw [specCode, a]
    simp [pack, tableFields, boundedInput, List.flatMap_map]
  rw [specNumbers, (bounded_size D).2, a, s, table_fields]
  simp [pack, declared, List.flatMap_map]

end MRCN.Incidence.Compute
