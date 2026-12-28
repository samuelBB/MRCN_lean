import MRCN.SerialEdges
import MRCN.WiringTable
import MRCN.EncodedCost
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The encoded graph of a raw wiring diagram

Cells are numbered as the rows of `tableL` (`cellNum`), and the normalized
table bit of cell `c` against wire `i` is read from those computed rows
(`lookup_table`). `input D` is the graph as an `Encoded.Input`: vertex labels
`0, …, N-1` and the numbered edge list. `input_spec` shows its vertex labels
are exactly the numbered vertices and its edges exactly the numbered ends of
the edge labels of the bipolarized graph, one entry per label. `input_counts`
gives the polynomial counts with `K = 2n(count n + 2) + 3`.
-/

set_option autoImplicit false
noncomputable section
namespace MRCN.Arrangement.Serial
open Finset Sweep Sweep.Raw

variable {n : ℕ}

/-- Cells numbered as the rows of `tableL`: initial cuts, then events. -/
def cellNum (n : ℕ) : Cell n ≃ Fin (count n) :=
  finSumFinEquiv.trans (finCongr (by unfold count; omega))

theorem cellNum_inl (k : Fin (n + 1)) : (cellNum n (.inl k)).val = k.val := by
  simp [cellNum, finSumFinEquiv_apply_left]

theorem cellNum_inr (e : Event n) : (cellNum n (.inr e)).val = n + 1 + e.val := by
  simp [cellNum, finSumFinEquiv_apply_right]
  omega

/-- Entry `i` of computed row `c`, false when absent. -/
def lookup (L : List (List Bool)) (c i : ℕ) : Bool := ((L[c]?).bind fun r => r[i]?).getD false

theorem lookup_table (D : Diagram n) (top : Fin n → Bool) (v : Cell n) (i : Fin n) :
    lookup (tableL D).1 (cellNum n v).val i.val =
      normalize (table (D.wiring top)) (upper n) v i := by
  rw [normalized]
  have hrow : (tableL D).1[(cellNum n v).val]? = some (List.ofFn (below (D.wiring top) v)) := by
    obtain ⟨hk, he⟩ := tableL_rows D top
    cases v with
    | inl k => rw [cellNum_inl]; exact hk k
    | inr e => rw [cellNum_inr]; exact he e
  simp [lookup, hrow]

theorem width_eq : width (Fin n) (Cell n) = 2 * (n * (count n + 2)) + 1 := by
  simp only [width, Fintype.card_fin, card_cells]

/-- The bipolarized graph of a raw diagram as an encoded input. -/
def input (D : Diagram n) : Split.Encoded.Input :=
  ⟨List.range (count n + 2 + n * 2 * (width (Fin n) (Cell n) + 2)),
   edgesL (I := Fin n) (V := Cell n) (m := count n) (nI := n) (lookup (tableL D).1)⟩

theorem input_spec (D : Diagram n) (top : Fin n → Bool) :
    (input D).vertices.toFinset =
        univ.image (vnum (table (D.wiring top)) (upper n) (cellNum n) (Equiv.refl (Fin n))) ∧
      (∀ e, e ∈ (input D).edges ↔ ∃ ℓ : Graph.Label (rows (table (D.wiring top)) (upper n)),
        enum (table (D.wiring top)) (upper n) (cellNum n) (Equiv.refl (Fin n)) ℓ = e) ∧
      (input D).edges.length = Fintype.card (Graph.Label (rows (table (D.wiring top)) (upper n))) := by
  refine ⟨?_, fun e => mem_edgesL _ _ _ _ (fun v i => lookup_table D top v i) e, ?_⟩
  · rw [vnum_image]
    exact List.toFinset_range _
  · exact (edgesL_length).trans (card_labels _ _ (cellNum n) (Equiv.refl (Fin n))).symm

theorem input_counts (D : Diagram n) :
    (input D).vertices.length = count n + 2 + n * 2 * (2 * (n * (count n + 2)) + 3) ∧
      (input D).edges.length =
        n * (2 * (n * (count n + 2)) + 3) ^ 2 + (n * ((count n + 2) * 2) + 1) := by
  constructor
  · show (List.range _).length = _
    rw [List.length_range, width_eq]
  · show (edgesL _).length = _
    rw [edgesL_length, width_eq]

end MRCN.Arrangement.Serial
