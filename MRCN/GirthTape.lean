import MRCN.GirthList
import MRCN.TableTape
import MRCN.NumberGraph

/-! # The reduction of Theorem 1.2 on a Turing machine

A numerical program writes the list `girthEdges` from the sign table of a
wiring diagram. The constants a, b, g with 2a < b fix the class: every cycle
of length k has g ≤ k and N^a ≤ k^b. The half length h of the paths is g plus
the a-th power of a polynomial in the number of wires, plus one. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Girth
open Num Num.Exp DenseOut Charge
open Split hiding no
open Arrangement Arrangement.Sweep Arrangement.Sweep.Raw Incidence Incidence.Wiring
open List (range)
open scoped Classical

/-! ## Languages -/

/-- The threshold problem of 1.1 on the graphs of the class `HighGirth a b g`. -/
def girthLanguage (a b g : ℕ) (y : Bits) : Prop := ∃ N K es, ∃ p : Plain N es,
  HighGirth a b g (StarOut.table N es p.1) ∧ y = graphBits N K es ∧ K ≤ Kind.straight.best (StarOut.table N es p.1)

/-- Inputs that are graphs of the class, with any threshold. -/
def girthInput (a b g : ℕ) (y : Bits) : Prop := ∃ N K es, ∃ p : Plain N es,
  HighGirth a b g (StarOut.table N es p.1) ∧ y = graphBits N K es

/-! ## A straight plan as a map on all bit strings -/

def planMap (p : Plan) (r : Slot) (x : Bits) : Bits :=
  if e : ∃ xs, x = encodeFields xs then encodeFields (p.run (single e.choose) r) else []

theorem planMap_value (p : Plan) (r : Slot) (xs : List ℕ) : planMap p r (encodeFields xs) = encodeFields (p.run (single xs) r) := by
  have e : ∃ ys, encodeFields xs = encodeFields ys := ⟨xs, rfl⟩
  rw [planMap, dif_pos e, ← fields_injective e.choose_spec]

theorem planMap_stack (p : Plan) (r : Slot) (s : p.straight = true) (f : p.fine = true) : StackTime (planMap p r) :=
  .straight p r [] s f (planMap_value p r) fun _ h => dif_neg fun ⟨xs, e⟩ => h xs e

/-! ## Expressions -/

def powE (e : Exp) : ℕ → Exp
  | 0 => num 1
  | a+1 => mul (powE e a) e

theorem powE_val (e : Exp) (a : ℕ) (M : Store) (s : List ℕ) : (powE e a).val M s = e.val M s ^ a := by
  induction a with
  | zero => rfl
  | succ a ih => rw [powE, val, ih, pow_succ]

theorem powE_fine {e : Exp} (h : e.fine = true) (a : ℕ) : (powE e a).fine = true := by
  induction a with
  | zero => rfl
  | succ a ih => simp [powE, fine, ih, h]
theorem powE_small {e : Exp} (h : e.small = true) (a : ℕ) : (powE e a).small = true := by
  induction a with
  | zero => rfl
  | succ a ih => simp [powE, small, ih, h]

/-- The number of wires, as a limit for loops. -/
def nE : Exp := sum (len 0) (less (var 0) (get 0 (num 0)) (num 1) (num 0))
def chooseE (e : Exp) : Exp := half (mul e (sub e (num 1)))
def mE : Exp := add (add (num 1) nE) (chooseE nE)
def cE : Exp := add (mul (num 4) mE) (num 3)
def polyE : Exp :=
  add (add (add mE (mul (num 4) nE)) (mul cE nE)) (mul nE (mul (mul nE cE) (mul nE cE)))

section
variable (a g : ℕ)
def hE : Exp := add (add (num g) (powE polyE a)) (num 1)
def LE : Exp := add (mul (num 2) (hE a g)) (num 1)
def WE : Exp := add (chooseE (mul (mul nE cE) (LE a g))) (num 1)
def baseE : Exp := add mE (mul (num 3) nE)
def totalE : Exp := add (add baseE (mul (mul (num 2) (hE a g)) (mul cE nE))) (mul (WE a g) nE)
def quotaE : Exp := add (add (add mE (num 1)) (mul (sub nE (num 1)) (add (mul (num 3) mE) (num 2))))
  (mul (mul (num 2) (hE a g)) (mul nE cE))
def levelE : Exp := add (mul (chooseE nE) (mul (WE a g) (WE a g))) (mul (mul nE (WE a g)) (quotaE a g))

def spotE (x y j k : Exp) : Exp :=
  less k (num 1) x (less (sub k (num 1)) (mul (num 2) (hE a g))
    (add baseE (add (mul (mul (num 2) (hE a g)) j) (sub k (num 1)))) y)
/-- The edges of one path. Variable 0 is the position in the path. -/
def pathE (x y j : Exp) : Emit :=
  .each (LE a g) (.app (.one (spotE a g x y j (var 0))) (.one (spotE a g x y j (add (var 0) (num 1)))))

def centerE (i : Exp) : Exp := add mE (mul (num 3) i)
def rowE : Emit :=
  .app (.each (num 2) (.each (add mE (num 1))
      (pathE a g (add (add (centerE (var 3)) (num 1)) (var 2)) (centerE (var 3))
        (add (mul cE (var 3)) (add (mul (var 2) (add mE (num 1))) (var 1))))))
    (.app (pathE a g (add (centerE (var 1)) (num 1)) (add (centerE (var 1)) (num 2)) (add (mul cE (var 1)) (mul (num 2) (add mE (num 1)))))
      (.each mE (.app
        (pathE a g (centerE (var 2)) (var 1) (add (mul cE (var 2)) (add (add (mul (num 2) mE) (num 3)) (mul (num 2) (var 1)))))
        (pathE a g (add (add (centerE (var 2)) (num 1)) (get 0 (add (add (mul (var 1) nE) (var 2)) (num 1)))) (var 1)
          (add (mul cE (var 2)) (add (add (add (mul (num 2) mE) (num 3)) (mul (num 2) (var 1))) (num 1)))))))
def leafE : Emit := .each nE (.each (WE a g) (.app (.one (centerE (var 1)))
  (.one (add (add baseE (mul (mul (num 2) (hE a g)) (mul cE nE))) (add (mul (WE a g) (var 1)) (var 0))))))

def girthE : Emit := .app (.one (totalE a g)) (.app (.one (levelE a g)) (.app (leafE a g) (.each nE (rowE a g))))

/-- Bad input goes to a graph with one vertex and threshold one. -/
def girthPlan : Plan :=
  .seq (.set 1 (girthE a g)) (.seq (.set 2 (.app (.one (num 1)) (.one (num 1)))) (.set 3 (choose (Exp.no (eq (len 0) (num 2))) 1 2)))

theorem girthPlan_straight : (girthPlan a g).straight = true := rfl

theorem girthPlan_fine : (girthPlan a g).fine = true := by
  have n1 : nE.fine = true := rfl
  have n2 : nE.small = true := rfl
  have p1 := powE_fine (show polyE.fine = true from rfl) a
  have p2 := powE_small (show polyE.small = true from rfl) a
  have h1 : (hE a g).fine = true := by simp [hE, fine, p1]
  have h2 : (hE a g).small = true := by simp [hE, small, p2]
  have m1 : mE.fine = true := rfl
  have m2 : mE.small = true := rfl
  have c1 : cE.fine = true := rfl
  have c2 : cE.small = true := rfl
  have b1 : baseE.fine = true := rfl
  have L1 : (LE a g).fine = true := by simp [LE, fine, h1]
  have L2 : (LE a g).small = true := by simp [LE, small, h2]
  have w1 : (WE a g).fine = true := by simp [WE, chooseE, fine, L1, n1, c1]
  have w2 : (WE a g).small = true := by simp [WE, chooseE, small, L2, n2, c2]
  have t : (choose (Exp.no (eq (len 0) (num 2))) 1 2).fine = true := rfl
  simp [girthPlan, Plan.fine, girthE, Emit.fine, leafE, rowE, pathE, spotE, centerE, totalE, levelE, quotaE, chooseE, fine, small, t,
    n1, n2, h1, m1, m2, c1, b1, L1, L2, w1, w2]
end

theorem flat_map {α : Type} (r : List α) (f : α → ℕ × ℕ) : flat (r.map f) = r.flatMap fun x => [(f x).1, (f x).2] := by
  simp [flat, List.flatMap_map]
theorem flat_flatMap {α : Type} (r : List α) (f : α → List (ℕ × ℕ)) : flat (r.flatMap f) = r.flatMap fun x => flat (f x) := by
  simp [flat, List.flatMap_assoc]

/-! ## Values -/

section
variable {a g n : ℕ} {l : List ℕ} {M : Store} (h0 : M 0 = n :: l) (len : n ≤ l.length + 1)

def polyN (n : ℕ) : ℕ := let m := count n
  m + 4*n + (4*m+3)*n + n*(n*(4*m+3))^2
def halfN (a g n : ℕ) : ℕ := g + polyN n ^ a + 1
def starN (a g n : ℕ) : ℕ := (n*(4*count n+3)*(2*halfN a g n+1)).choose 2 + 1

theorem chooseE_val {e : Exp} {s : List ℕ} {x : ℕ} (h : e.val M s = x) : (chooseE e).val M s = x.choose 2 := by
  simp only [chooseE, val, h, Nat.choose_two_right]

include h0 len
theorem nE_val (s : List ℕ) : nE.val M s = n := by
  simp only [nE, val, h0, List.length_cons, List.getD_cons_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
  have : (Finset.range (l.length+1)).filter (· < n) = Finset.range n := by ext x; simp; omega
  rw [this, Finset.card_range]
theorem mE_val (s : List ℕ) : mE.val M s = count n := by
  simp only [mE, val, chooseE_val (nE_val h0 len s), nE_val h0 len]; rfl
theorem cE_val (s : List ℕ) : cE.val M s = 4*count n+3 := by simp only [cE, val, mE_val h0 len]
theorem hE_val (s : List ℕ) : (hE a g).val M s = halfN a g n := by
  simp only [hE, val, powE_val, polyE, mE_val h0 len, nE_val h0 len, cE_val h0 len, halfN, polyN, pow_two]
theorem LE_val (s : List ℕ) : (LE a g).val M s = 2*halfN a g n + 1 := by simp only [LE, val, hE_val h0 len]
theorem WE_val (s : List ℕ) : (WE a g).val M s = starN a g n := by
  simp only [WE, val, starN]
  rw [chooseE_val (x := n*(4*count n+3)*(2*halfN a g n+1))]
  simp only [val, nE_val h0 len, cE_val h0 len, LE_val h0 len]
theorem baseE_val (s : List ℕ) : baseE.val M s = count n + 3*n := by simp only [baseE, val, mE_val h0 len, nE_val h0 len]

theorem spotE_val {x y j k : Exp} {s : List ℕ} {x' y' j' k' : ℕ} (hx : x.val M s = x') (hy : y.val M s = y') (hj : j.val M s = j')
    (hk : k.val M s = k') : (spotE a g x y j k).val M s = spotNum (count n) n (halfN a g n) x' y' j' k' := by
  simp only [spotE, val, hx, hy, hj, hk, hE_val h0 len, baseE_val h0 len]; rfl

theorem pathE_out {x y j : Exp} {s : List ℕ} {x' y' j' : ℕ} (hx : ∀ k, x.val M (k :: s) = x') (hy : ∀ k, y.val M (k :: s) = y')
    (hj : ∀ k, j.val M (k :: s) = j') : (pathE a g x y j).out M s = flat (pathEdges (count n) n (halfN a g n) x' y' j') := by
  rw [pathEdges, flat_map, pathE, Emit.out, LE_val h0 len]
  refine List.flatMap_congr fun k _ => ?_
  simp only [Emit.out]
  rw [spotE_val h0 len (hx k) (hy k) (hj k) (k' := k) rfl, spotE_val h0 len (hx k) (hy k) (hj k) (k' := k+1) rfl]
  rfl

theorem rowE_out (i : ℕ) : (rowE a g).out M [i] =
    flat (rowEdges (count n) n (halfN a g n) (fun v i => l.getD (v*n+i) 0) i) := by
  have mv := mE_val h0 len
  have cv := cE_val h0 len
  have nv := nE_val h0 len
  unfold rowE rowEdges
  simp only [Emit.out, flat_append, flat_flatMap]
  congr 1
  · simp only [val, mv]
    refine List.flatMap_congr fun s _ => List.flatMap_congr fun o _ => ?_
    exact pathE_out h0 len (fun k => by simp [centerE, val, mv]) (fun k => by simp [centerE, val, mv]) fun k => by simp [val, cv, mv]
  · congr 1
    · exact pathE_out h0 len (fun k => by simp [centerE, val, mv]) (fun k => by simp [centerE, val, mv]) fun k => by simp [val, cv, mv]
    · simp only [mv]
      refine List.flatMap_congr fun v _ => ?_
      congr 1
      · exact pathE_out h0 len (fun k => by simp [centerE, val, mv]) (fun k => by simp [val]) fun k => by simp [val, cv, mv]
      · exact pathE_out h0 len (fun k => by simp [centerE, val, mv, nv, h0]) (fun k => by simp [val]) fun k => by simp [val, cv, mv]

theorem girthE_out : (girthE a g).out M [] = total (count n) n (halfN a g n) (starN a g n) ::
    level n (count n) (halfN a g n) (starN a g n) ::
      flat (girthEdges (count n) n (halfN a g n) (starN a g n) fun v i => l.getD (v*n+i) 0) := by
  have mv := mE_val h0 len
  have cv := cE_val h0 len
  have nv := nE_val h0 len
  have hv := hE_val (a := a) (g := g) h0 len
  have wv := WE_val (a := a) (g := g) h0 len
  have bv := baseE_val h0 len
  unfold girthE girthEdges
  simp only [Emit.out, flat_append, flat_flatMap, flat_map, List.singleton_append]
  congr 1
  · simp only [totalE, val, bv, hv, cv, nv, wv]; rfl
  · congr 1
    · simp only [levelE, quotaE, val, chooseE_val (nv []), mv, hv, cv, nv, wv, level, quota, pow_two]
    · congr 1
      · simp only [leafE, Emit.out, nv, wv, centerE, val, mv, bv, hv, cv]
        rfl
      · simp only [nv, rowE_out h0 len]
end

theorem girthPlan_run (a g : ℕ) (xs : List ℕ) : (girthPlan a g).run (single xs) 3 =
    if xs.length = 2 then [1, 1] else (girthE a g).out (single xs) [] := by
  simp only [girthPlan, Plan.run, Function.update_self, choose_out, tr_no, tr_eq, val]
  by_cases h : xs.length = 2 <;> simp [h, single, Emit.out, val]

/-! ## Correctness -/

def girthMap (a g : ℕ) (x : Bits) : Bits := planMap (girthPlan a g) 3 (tableMap x)

theorem girth_stack (a g : ℕ) : StackTime (girthMap a g) :=
  table_stack.comp (planMap_stack _ _ (girthPlan_straight a g) (girthPlan_fine a g))

theorem single_class (a b g : ℕ) (p : Plain 1 []) : HighGirth a b g (StarOut.table 1 [] p.1) := by
  refine ⟨StarOut.table_simple p, fun P _ x y => by rw [Subsingleton.elim x y], fun P ⟨v, pv⟩ => ⟨v, pv, ?_⟩, fun k q c => ?_⟩
  · show ∑ i : Fin 0, _ ≤ 2
    simp
  · have := c.2.1 0 (by have := c.1; omega) 1 (by have := c.1; omega) (Subsingleton.elim _ _)
    omega

theorem plain_one : Plain 1 [] := by simp [Plain]

theorem realizable_table {n : ℕ} (rows : List (List Bool)) :
    (∃ F, RealizesTable n rows F) ↔ Realizable fun (v : Fin rows.length) (i : Fin n) => (rows[v]).getD i false := by
  constructor
  · rintro ⟨F, gen, h⟩
    choose z hz using fun v : Fin rows.length => h _ (List.getElem_mem v.isLt)
    exact ⟨z, F, fun i => ⟨gen i, fun v => hz v i⟩⟩
  · rintro ⟨z, F, h⟩
    refine ⟨F, fun i => (h i).1, fun r hr => ?_⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_iff_getElem.mp hr
    exact ⟨z ⟨v, hv⟩, fun i => (h i).2 ⟨v, hv⟩⟩

theorem girthMap_diagram {a b g n : ℕ} (ab : 2*a < b) (D : Diagram n) : ∃ N K es, ∃ p : Plain N es,
    HighGirth a b g (StarOut.table N es p.1) ∧ girthMap a g (diagramBits D) = graphBits N K es ∧
      (ETR.Stretchable D ↔ K ≤ Kind.straight.best (StarOut.table N es p.1)) := by
  obtain ⟨rows, hrows⟩ : ∃ rows, rows = (tableL D).1 := ⟨_, rfl⟩
  have width : ∀ r ∈ rows, r.length = n := hrows ▸ row_width D
  have lr : rows.length = count n := hrows ▸ tableL_length D
  have dl : (Machines.Wire.digits rows).length = count n*n := hrows ▸ table_digits D
  have cp : 1 + n ≤ count n := by unfold count; omega
  have long : n ≤ (Machines.Wire.digits rows).length + 1 := by
    rw [dl]; exact (Nat.le_mul_of_pos_left n (by omega)).trans (Nat.le_succ _)
  have sign (v : Fin rows.length) (i : Fin n) : (Machines.Wire.digits rows).getD (v*n+i) 0 = ((rows[v]).getD i false).toNat := by
    have q := flatten_get n rows width v i i.isLt
    unfold Machines.Wire.digits
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, q, List.getElem?_eq_getElem v.isLt]
    have : i.val < (rows[v.val]).length := by rw [width _ (List.getElem_mem v.isLt)]; exact i.isLt
    simp [List.getD_eq_getElem?_getD, this]
  have val : girthMap a g (diagramBits D) = encodeFields ((girthE a g).out (single (n :: Machines.Wire.digits rows)) []) := by
    rw [girthMap, tableMap_value, tableBits, planMap_value, girthPlan_run, if_neg, hrows]
    rw [← hrows, List.length_cons, dl]
    intro e
    have : count n*n = 1 := by omega
    have := Nat.eq_one_of_mul_eq_one_left this
    subst this
    simp [count] at e
  rw [girthE_out (l := Machines.Wire.digits rows) (n := n) rfl long] at val
  have c := list_correct (h := halfN a g n) (W := starN a g n) (a := a) (b := b) (g := g) (n := n) (m := rows.length)
    (fun v i => (rows[v]).getD i false) (fun v i => (Machines.Wire.digits rows).getD (v*n+i) 0) sign ab (Nat.le_add_left _ _)
    (by omega) (fun z => by rw [lr, z]; rfl) (by rw [lr]; rfl) (by rw [lr]; exact Nat.le_succ _)
  rw [← lr] at val
  obtain ⟨p, cl, thr⟩ := c
  refine ⟨_, _, _, p, cl, val, ?_⟩
  rw [stretchable_table, ← hrows, realizable_table]
  exact thr

/-- Stretchability of wiring diagrams reduces to the class, and every output is a graph of the class. -/
theorem girth_correct {a b g : ℕ} (ab : 2*a < b) (x : Bits) :
    (stretchLanguage x ↔ girthLanguage a b g (girthMap a g x)) ∧ girthInput a b g (girthMap a g x) := by
  cases hd : decodeDiagram x with
  | none =>
    have e : girthMap a g x = graphBits 1 1 [] := by
      rw [girthMap, tableMap, hd]
      show planMap _ _ (encodeFields [0, 1]) = _
      rw [planMap_value, girthPlan_run, if_pos (by rfl)]; rfl
    rw [e]
    refine ⟨iff_of_false ?_ ?_, 1, 1, [], plain_one, single_class a b g plain_one, rfl⟩
    · rintro ⟨n, D, rfl, -⟩
      rw [decodeDiagram_value] at hd
      contradiction
    · rintro ⟨N, K, es, p, -, e, le⟩
      obtain ⟨rfl, rfl, rfl⟩ := graphBits_injective e
      have b := ETR.opt_le_choose Split.straight (StarOut.table 1 [] p.1)
      exact absurd (le.trans b) (by decide)
  | some q =>
    obtain ⟨n, D⟩ := q
    obtain rfl := (decodeDiagram_iff x D).mp hd
    obtain ⟨N, K, es, p, cl, e, iff⟩ := girthMap_diagram (g := g) ab D
    refine ⟨?_, N, K, es, p, cl, e⟩
    constructor
    · rintro ⟨k, E, e', yes⟩
      have := decodeDiagram_value E
      rw [← e', decodeDiagram_value] at this
      cases this
      exact ⟨N, K, es, p, cl, e, iff.mp yes⟩
    · rintro ⟨N', K', es', p', -, e', le⟩
      obtain ⟨rfl, rfl, rfl⟩ := graphBits_injective (e.symm.trans e')
      exact ⟨n, D, rfl, iff.mpr le⟩

theorem girth_tape {a b g : ℕ} (ab : 2*a < b) : PolyTime (girthMap a g) ∧
    ∀ x, (stretchLanguage x ↔ girthLanguage a b g (girthMap a g x)) ∧ girthInput a b g (girthMap a g x) :=
  ⟨(girth_stack a g).polyTime, girth_correct ab⟩
end MRCN.Girth
