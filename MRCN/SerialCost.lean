import MRCN.SerialSize
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Step count for producing the encoded graph

The cost model is the one of `tableL`: one unit per list cell visited or
emitted. `getC` walks a list to an index, `lookupC` reads a table bit by two
walks, at most `c + i + 2` steps (`lookupC_eq`). Producing the encoded graph
of a raw diagram costs the table, one unit per vertex label, one per core and
pole edge, and one lookup plus two emissions per reader pair. `inputSteps`
is that total; `inputSteps_le` bounds it by an explicit polynomial in `n`.
-/

set_option autoImplicit false
noncomputable section
namespace MRCN.Arrangement.Serial
open Sweep Sweep.Raw

/-- Walk to index `c`, counting visited cells. -/
def getC {α : Type} : List α → ℕ → Option α × ℕ
  | [], _ => (none, 1)
  | x :: _, 0 => (some x, 1)
  | _ :: xs, c + 1 => ((getC xs c).1, (getC xs c).2 + 1)

theorem getC_eq {α : Type} : ∀ (l : List α) (c : ℕ), (getC l c).1 = l[c]? ∧ (getC l c).2 ≤ c + 1
  | [], _ => ⟨rfl, by simp [getC]⟩
  | x :: _, 0 => ⟨rfl, le_rfl⟩
  | _ :: xs, c + 1 => by
    obtain ⟨e, b⟩ := getC_eq xs c
    exact ⟨by simp [getC, e], by simp only [getC]; omega⟩

/-- Table bit `i` of row `c`, with its step count. -/
def lookupC (L : List (List Bool)) (c i : ℕ) : Bool × ℕ :=
  match getC L c with
  | (none, s) => (false, s)
  | (some r, s) => ((getC r i).1.getD false, s + (getC r i).2)

theorem lookupC_eq (L : List (List Bool)) (c i : ℕ) :
    (lookupC L c i).1 = lookup L c i ∧ (lookupC L c i).2 ≤ c + i + 2 := by
  obtain ⟨e, b⟩ := getC_eq L c
  unfold lookupC lookup
  rcases h : getC L c with ⟨_ | r, s⟩
  · rw [h] at e b
    simp only at e b
    simp only [← e, Option.bind_none, Option.getD_none]
    exact ⟨trivial, by omega⟩
  · rw [h] at e b
    simp only at e b
    obtain ⟨e', b'⟩ := getC_eq r i
    simp only [← e, Option.bind_some, e']
    exact ⟨trivial, by omega⟩

variable {n : ℕ}

/-- Steps for the reader edges: one lookup and two emissions per pair. -/
def readerSteps (D : Diagram n) : ℕ :=
  ((List.range n).flatMap fun i => (List.range (count n + 2)).map fun c =>
    (lookupC (tableL D).1 c i).2 + 2).sum

/-- Steps to produce the encoded graph: table, vertex labels, core and pole
edges, reader edges. -/
def inputSteps (D : Diagram n) : ℕ :=
  (tableL D).2 + (input D).vertices.length +
    (n * (2 * (n * (count n + 2)) + 3) ^ 2 + 1) + readerSteps D

theorem readerSteps_le (D : Diagram n) :
    readerSteps D ≤ n * (count n + 2) * (count n + n + 5) := by
  unfold readerSteps
  have bound : ∀ x ∈ (List.range n).flatMap (fun i => (List.range (count n + 2)).map fun c =>
      (lookupC (tableL D).1 c i).2 + 2), x ≤ count n + n + 5 := by
    intro x hx
    simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hx
    obtain ⟨i, hi, c, hc, rfl⟩ := hx
    have := (lookupC_eq (tableL D).1 c i).2
    omega
  have h := List.sum_le_card_nsmul _ _ bound
  simp only [List.length_flatMap, List.length_map, List.length_range, List.map_const',
    List.sum_replicate, smul_eq_mul] at h
  exact h

/-- Producing the encoded graph takes polynomially many unit steps. -/
theorem inputSteps_le (D : Diagram n) :
    inputSteps D ≤ 2 * n * count n + (count n + 2 + n * 2 * (2 * (n * (count n + 2)) + 3)) +
      (n * (2 * (n * (count n + 2)) + 3) ^ 2 + 1) + n * (count n + 2) * (count n + n + 5) := by
  unfold inputSteps
  have t := (tableL_cost D).2
  have v := (input_counts D).1
  have r := readerSteps_le D
  rw [v]
  omega

end MRCN.Arrangement.Serial
