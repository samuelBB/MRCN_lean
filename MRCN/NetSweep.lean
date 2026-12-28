import MRCN.NumberGraph
import MRCN.ChainCost

/-! # Marking sweeps in the numerical language

List 1 holds the edges of a graph, list 3 one mark for every vertex, and list
4 a counter. `sweepN` makes one pass over the edges and marks both ends of an
edge that has a marked end. It agrees with `Lists.sweep` step by step. -/
set_option autoImplicit false
namespace MRCN.Num
open Finset (range sum_congr)
open Exp DenseOut
open Split.Chain.Lists (Net on on_set touch touch_length marks sweeps sweeps_length)

theorem list_ext {l r : List ℕ} (h : l.length = r.length) (e : ∀ x < l.length, l.getD x 0 = r.getD x 0) : l = r := by
  refine List.ext_getElem h fun x h1 h2 => ?_
  have := e x h1
  simpa [List.getD_eq_getElem?_getD, h1, h2] using this

theorem list_out (n : ℕ) (f : ℕ → ℕ) : ((List.range n).flatMap fun i => [f i]).length = n ∧
    ∀ x < n, ((List.range n).flatMap fun i => [f i]).getD x 0 = f x := by
  rw [← List.map_eq_flatMap]
  exact ⟨by simp, fun x h => by simp [List.getD_eq_getElem?_getD, h]⟩

/-! ## Marks as numbers -/

def ticks (S : List Bool) : List ℕ := S.map Bool.toNat

theorem ticks_length (S : List Bool) : (ticks S).length = S.length := List.length_map _

theorem ticks_getD (S : List Bool) (x : ℕ) : (ticks S).getD x 0 = if on S x = true then 1 else 0 := by
  simp only [ticks, on, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases S[x]? with
  | none => rfl
  | some b => cases b <;> rfl

theorem ticks_lt {S : List Bool} {m : ℕ} (hm : 1 ≤ m) : ∀ x ∈ ticks S, x < 2^m := by
  intro x hx
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx
  have : 2^1 ≤ 2^m := Nat.pow_le_pow_right (by decide) hm
  cases b <;> (simp; try omega)

/-! ## The current edges -/

def hereN : Exp := half (len 1)
def tailE (i : Exp) : Exp := get 1 (.mul (num 2) i)
def headE (i : Exp) : Exp := get 1 (.add (.mul (num 2) i) (num 1))
def pairN (a b : Exp) : Emit := .app (.one a) (.one b)

theorem flat_at (es : List (ℕ × ℕ)) (i : ℕ) :
    (flat es).getD (2*i) 0 = (es.getD i (0, 0)).1 ∧ (flat es).getD (2*i+1) 0 = (es.getD i (0, 0)).2 := by
  by_cases h : i < es.length
  · obtain ⟨a, b⟩ := ends_at (N := 0) (c := 0) h
    rw [show es.getD i (0, 0) = es[i] by simp [List.getD_eq_getElem?_getD, h]]
    exact ⟨a, b⟩
  · have l := DenseOut.flat_length es
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    exact ⟨rfl, rfl⟩

section
variable {M : Store} {es : List (ℕ × ℕ)} (h1 : M 1 = flat es)
include h1

theorem here_val (s : List ℕ) : hereN.val M s = es.length := by
  simp only [hereN, val, h1, DenseOut.flat_length]; omega
theorem tail_val (i : Exp) (s : List ℕ) : (tailE i).val M s = (es.getD (i.val M s) (0, 0)).1 := by
  simp only [tailE, val, h1, (flat_at es _).1]
theorem head_val (i : Exp) (s : List ℕ) : (headE i).val M s = (es.getD (i.val M s) (0, 0)).2 := by
  simp only [headE, val, h1, (flat_at es _).2]
end

/-! ## One edge of a sweep -/

def idx : Exp := get 4 (num 0)
/-- Mark both ends of edge idx if one of them is marked. -/
def touchN : Emit := .each (len 3) (.one (less
  (.mul (.add (get 3 (tailE idx)) (get 3 (headE idx))) (.add (.eq (var 0) (tailE idx)) (.eq (var 0) (headE idx))))
  (num 1) (get 3 (var 0)) (num 1)))

theorem on_touch (S : List Bool) (e : ℕ × ℕ) {x : ℕ} (hx : x < S.length) :
    on (touch S e) x = true ↔ on S x = true ∨ ((on S e.1 = true ∨ on S e.2 = true) ∧ (x = e.1 ∨ x = e.2)) := by
  unfold touch
  split
  · rename_i h
    have h : on S e.1 = true ∨ on S e.2 = true := by simpa using h
    rw [on_set, on_set, List.length_set]
    constructor
    · rintro ((a | a) | a)
      · exact .inl a
      · exact .inr ⟨h, .inl a.1.symm⟩
      · exact .inr ⟨h, .inr a.1.symm⟩
    · rintro (a | ⟨-, a | a⟩)
      · exact .inl (.inl a)
      · exact .inl (.inr ⟨a.symm, a ▸ hx⟩)
      · exact .inr ⟨a.symm, a ▸ hx⟩
  · rename_i h
    have h : ¬(on S e.1 = true ∨ on S e.2 = true) := by simpa using h
    simp only [h, false_and, or_false]

theorem touch_out {M : Store} {es : List (ℕ × ℕ)} {S : List Bool} {j : ℕ} (h1 : M 1 = flat es) (h3 : M 3 = ticks S)
    (h4 : M 4 = [j]) : touchN.out M [] = ticks (touch S (es.getD j (0, 0))) := by
  have i4 (s : List ℕ) : idx.val M s = j := by simp only [idx, val, h4]; rfl
  simp only [touchN, Emit.out]
  obtain ⟨a, b⟩ := list_out ((len 3).val M []) fun x => (less
    (.mul (.add (get 3 (tailE idx)) (get 3 (headE idx))) (.add (.eq (var 0) (tailE idx)) (.eq (var 0) (headE idx))))
    (num 1) (get 3 (var 0)) (num 1)).val M [x]
  have l : (len 3).val M [] = S.length := by simp only [val, h3, ticks_length]
  refine list_ext (by rw [a, l, ticks_length, touch_length]) fun x hx => ?_
  rw [a] at hx
  rw [b x hx, ticks_getD, if_congr (on_touch S _ (l ▸ hx)) rfl rfl]
  simp only [val, eq_val, tail_val h1, head_val h1, i4, h3, ticks_getD, List.getD_cons_zero]
  by_cases p : on S x = true <;> by_cases q : on S (es.getD j (0, 0)).1 = true <;>
    by_cases r : on S (es.getD j (0, 0)).2 = true <;> by_cases t : x = (es.getD j (0, 0)).1 <;>
    by_cases u : x = (es.getD j (0, 0)).2 <;> simp_all

/-! ## Sweeps -/

def edgeStep : Plan := .seq (.set 3 touchN) (.set 4 (.one (.add idx (num 1))))
def sweepN : Plan := .seq (.set 4 (.one (num 0))) (.iter hereN edgeStep)

/-- L' is L with marks S, up to the counter. -/
structure Near (m : ℕ) (L L' : Store) (S : List Bool) : Prop where
  mark : L' 3 = ticks S
  same : ∀ r, r ≠ 3 → r ≠ 4 → L' r = L r
  fits : Fits m L'

theorem Near.count {m : ℕ} {L M : Store} {S : List Bool} (h : Near m L M S) {j : ℕ} (hj : j ≤ m) (hm : 1 ≤ m) :
    Near m L (Function.update M 4 [j]) S := by
  refine ⟨(Function.update_of_ne (by decide) _ _).trans h.mark, fun r a b => (Function.update_of_ne b _ _).trans (h.same r a b),
    h.fits.set hm fun x hx => ?_⟩
  rw [List.mem_singleton.mp hx]
  exact hj.trans_lt Nat.lt_two_pow_self

theorem Near.marks {m : ℕ} {L M : Store} {S T : List Bool} (h : Near m L M S) (e : T.length = S.length) (hm : 1 ≤ m) :
    Near m L (Function.update M 3 (ticks T)) T := by
  refine ⟨Function.update_self _ _ _, fun r a b => (Function.update_of_ne a _ _).trans (h.same r a b),
    h.fits.set ?_ (ticks_lt hm)⟩
  have := (h.fits 3).1
  rw [h.mark, ticks_length] at this
  rwa [ticks_length, e]

variable {m : ℕ} {L M : Store} {es : List (ℕ × ℕ)} {S : List Bool}

theorem edge_near (h1 : L 1 = flat es) (hm : es.length < m) (h : Near m L M S) {j : ℕ} (h4 : M 4 = [j]) (hj : j < es.length) :
    edgeStep.Safe m M ∧ Near m L (edgeStep.run M) (touch S (es.getD j (0, 0))) ∧ edgeStep.run M 4 = [j+1] := by
  have o := touch_out ((h.same 1 (by decide) (by decide)).trans h1) h.mark h4
  have n1 := h.marks (T := touch S (es.getD j (0, 0))) (touch_length _ _) (by omega)
  have n2 := n1.count (j := j+1) (by omega) (by omega)
  have i4 : (Emit.one (.add idx (num 1))).out (Function.update M 3 (ticks (touch S (es.getD j (0, 0))))) [] = [j+1] := by
    simp [Emit.out, idx, val, h4]
  simp only [edgeStep, Plan.Safe, Plan.run, o, i4]
  exact ⟨⟨h.fits, n1.fits⟩, n2, Function.update_self _ _ _⟩

theorem pass_near (h1 : L 1 = flat es) (hm : es.length < m) (h : Near m L M S) (h4 : M 4 = [0]) {t : ℕ} (ht : t ≤ es.length) :
    Near m L (edgeStep.run^[t] M) ((es.take t).foldl touch S) ∧ (edgeStep.run^[t] M) 4 = [t] := by
  induction t with
  | zero => exact ⟨h, h4⟩
  | succ t ih =>
    obtain ⟨a, b⟩ := ih (by omega)
    obtain ⟨-, c, d⟩ := edge_near h1 hm a b (by omega)
    rw [Function.iterate_succ_apply', List.take_succ_eq_append_getElem (by omega), List.foldl_append]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at c
    exact ⟨c, d⟩

theorem sweep_near (h1 : L 1 = flat es) (hm : es.length < m) (h : Near m L M S) :
    sweepN.Safe m M ∧ Near m L (sweepN.run M) (Split.Chain.Lists.sweep es S) := by
  have n0 := h.count (j := 0) (by omega) (by omega)
  have z : (Emit.one (num 0)).out M [] = [0] := rfl
  have e : hereN.val (Function.update M 4 [0]) [] = es.length := here_val ((n0.same 1 (by decide) (by decide)).trans h1) _
  have p {t : ℕ} (ht : t ≤ es.length) := pass_near h1 hm n0 (Function.update_self _ _ _) ht
  simp only [sweepN, Plan.Safe, Plan.run, z, e]
  refine ⟨⟨h.fits, n0.fits, fun i hi => (edge_near h1 hm (p hi.le).1 (p hi.le).2 hi).1⟩, ?_⟩
  have := (p le_rfl).1
  rwa [List.take_length] at this

theorem sweeps_near (h1 : L 1 = flat es) (hm : es.length < m) (h : Near m L M S) (k : ℕ) :
    Near m L (sweepN.run^[k] M) (sweeps es k S) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact (sweep_near h1 hm ih).2

end MRCN.Num
