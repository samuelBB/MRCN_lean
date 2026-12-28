import MRCN.IncidenceReaders
import Mathlib.Algebra.BigOperators.Fin

/-! Edge and vertex positions for the executable four-private-vertex gadget. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Incidence.Compute
open Weighted
open scoped Classical

variable {I V : Type} {W : I → MRCN.Row V}
    {rs : List (List Sign)} {B : ℕ}

/-- Every input row has its own position, even if its list equals another. -/
structure Layout (W : I → MRCN.Row V) (rs : List (List Sign)) (B : ℕ) where
  row : I ≃ Fin rs.length
  vertex : V ≃ Fin B
  labels : ∀ i, List ↥(W i).R
  size : ∀ i, (labels i).length = (W i).R.card
  covers : ∀ i v, v ∈ labels i
  read : ∀ i, rs[(row i).val] = (labels i).map fun v => ((vertex v.val).val,(W i).pos v.val)

namespace Layout
variable (l : Layout W rs B)
variable [Fintype I]

include l in
theorem row_count : rs.length = Fintype.card I := by
  rw [Fintype.card_congr l.row,Fintype.card_fin]

include l in
theorem sign_count : weightSum rs = ∑ i, (W i).R.card := by
  have h : weightSum rs = ∑ j : Fin rs.length, (rs.get j).length := by
    unfold weightSum
    conv_lhs => rw [← List.ofFn_get rs, List.map_ofFn, List.sum_ofFn]
    rfl
  rw [h, ← Equiv.sum_comp l.row]
  exact Finset.sum_congr rfl fun i _ => by simp [List.get_eq_getElem,l.read,l.size]

include l in
theorem fee_eq : coreWeight rs = uniformFee W := by
  rw [coreWeight,sign_count l,row_count l,uniformFee]

include l in
theorem cutoff_eq : (twiceThreshold rs.length (weightSum rs) (coreWeight rs) : ℝ) =
    2 * reference W (fun _ => uniformFee W) := by
  rw [fee_eq l, sign_count l, row_count l, threshold_encoding]

def number := vertexNumber B (fun i => (l.row i).val) (fun v => (l.vertex v).val)

omit [Fintype I] in
theorem number_bound (v : Weighted.Node I V) : l.number v < B + 4 * rs.length := by
  rcases v with v | ⟨i, (b | b)⟩
  · simp only [number,vertexNumber]
    omega
  all_goals cases b <;> simp only [number,vertexNumber] <;> omega

omit [Fintype I] in
theorem number_injective : Function.Injective l.number := by
  rintro (v | ⟨i, (b | b)⟩) (w | ⟨j, (c | c)⟩) h
  · exact congrArg Sum.inl (l.vertex.injective (Fin.ext h))
  all_goals try cases b
  all_goals try cases c
  all_goals simp only [number,vertexNumber] at h
  all_goals try omega
  all_goals
    have eq : i = j := l.row.injective (Fin.ext (by omega))
    rw [eq]

def vertexEquiv [Fintype V] : Weighted.Node I V ≃ Fin (B + 4 * rs.length) :=
  Equiv.ofBijective (fun v => ⟨l.number v,l.number_bound v⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => l.number_injective (congrArg Fin.val h), by
        rw [vertices, Fintype.card_congr l.vertex, Fintype.card_congr l.row]
        simp [Nat.mul_comm]⟩)

def edgeCode (e : Label W) : Edge :=
  (l.number (graph W e).1,l.number (graph W e).2,weights W (fun _ => uniformFee W) e)

def block (j : Fin rs.length) := rowLabels W (l.row.symm j) (l.labels (l.row.symm j))

omit [Fintype I] in
theorem block_row (i : I) : l.block (l.row i) = rowLabels W i (l.labels i) :=
  congrArg (fun j => rowLabels W j (l.labels j)) (l.row.symm_apply_apply i)

omit [Fintype I] in
theorem block_all (e : Label W) : e ∈ (List.finRange rs.length).flatMap l.block := by
  apply List.mem_flatMap.mpr
  rcases e with i | ⟨i,m⟩
  · exact ⟨l.row i,List.mem_finRange _,by rw [block_row]; exact List.mem_append_left _ (by simp)⟩
  refine ⟨l.row i,List.mem_finRange _,?_⟩
  rw [block_row,rowLabels]
  rcases m with (u | b) | ⟨v,b⟩
  · cases u; simp
  · cases b <;> simp
  · apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨v,l.covers i v,by cases b <;> simp⟩

theorem edge_positions :
    ∃ e : Label W ≃ Fin (graphEdges B rs).length, ∀ x,
      (graphEdges B rs)[(e x).val] = l.edgeCode x := by
  apply map_positions ((List.finRange rs.length).flatMap l.block) _ _ l.block_all
  · rw [graphEdges_length,edges,sign_count l,row_count l]
  · simp only [graphEdges,zip_by_position,List.flatMap_map,List.map_flatMap]
    apply List.flatMap_congr
    intro j _
    obtain ⟨i,rfl⟩ := l.row.surjective j
    rw [block_row, l.read, fee_eq l]
    exact (row_encoding B (uniformFee W) (fun i => (l.row i).val) (fun v => (l.vertex v).val)
      W i (l.labels i) (l.size i)).symm

end Layout
end MRCN.Incidence.Compute
