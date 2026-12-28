import MRCN.MaxCutContract
import Mathlib.LinearAlgebra.BilinearMap

set_option autoImplicit false
noncomputable section
namespace MRCN.Split.Ascent
open Finset

variable {X : Type} [DecidableEq X]
abbrev Form (X : Type) := (X → ℚ) →ₗ[ℚ] (X → ℚ) →ₗ[ℚ] ℚ

def eliminate (B : Form X) (p : X → ℚ) : (X → ℚ) →ₗ[ℚ] (X → ℚ) :=
  LinearMap.id - ((B p p)⁻¹ • B p).smulRight p

theorem eliminate_apply (B : Form X) (p x : X → ℚ) :
    eliminate B p x = x - ((B p p)⁻¹ * B p x) • p := rfl

/-- A nonnegative pivot gives a direction, a negative pivot is eliminated. -/
def pivot (B : Form X) : List X → (X → X → ℚ) → Option (X → ℚ)
  | [], _ => none
  | i :: is, v =>
    if B (v i) (v i) < 0 then pivot B is (fun j => eliminate B (v i) (v j))
    else some (v i)

theorem pivot_some (B : Form X) (l : List X) (v : X → X → ℚ)
    (nd : l.Nodup) (eye : ∀ i ∈ l, ∀ j ∈ l, v i j = if i = j then 1 else 0)
    {z : X → ℚ} (h : pivot B l v = some z) :
    0 ≤ B z z ∧ ∃ i, z i = 1 := by
  induction l generalizing v with
  | nil => simp [pivot] at h
  | cons i l ih =>
    rw [pivot] at h
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    split at h
    · refine ih _ nd ?_ h
      intro j hj k hk
      have ne : i ≠ k := by rintro rfl; contradiction
      simp [eliminate_apply,eye i (by simp) k (by simp [hk]),ne,
        eye j (by simp [hj]) k (by simp [hk])]
    · cases h
      exact ⟨by linarith, i, by simpa using eye i (by simp) i (by simp)⟩

theorem pivot_none (B : Form X) (sym : ∀ x y, B x y = B y x)
    (l : List X) (v : X → X → ℚ) (nd : l.Nodup) (c : X → ℚ)
    (h : pivot B l v = none) :
    let z := ∑ i ∈ l.toFinset, c i • v i
    B z z ≤ 0 := by
  induction l generalizing v with
  | nil => simp
  | cons i l ih =>
    rw [pivot] at h
    split at h
    · rename_i neg
      obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
      have prev := ih _ nd h
      let z := ∑ j ∈ (i::l).toFinset, c j • v j
      let p := v i
      have hp : B p p ≠ 0 := ne_of_lt neg
      have eq : eliminate B p z = ∑ j ∈ l.toFinset, c j • eliminate B p (v j) := by
        have ep : eliminate B p p = 0 := by simp [eliminate_apply,hp]
        unfold z
        rw [List.toFinset_cons,sum_insert (by simpa using out),map_add,map_smul,ep,
          smul_zero,zero_add,map_sum]
        simp only [map_smul]
      have proj : B (eliminate B p z) (eliminate B p z) ≤ 0 := by rw [eq]; exact prev
      have id : B (eliminate B p z) (eliminate B p z) =
          B z z - (B p p)⁻¹ * (B p z)^2 := by
        rw [eliminate_apply,LinearMap.map_sub₂,LinearMap.map_smul₂]
        simp only [map_sub,map_smul,smul_eq_mul,sym z p]
        field_simp
        <;> ring
      change B z z ≤ 0
      rw [id] at proj
      exact (sub_nonpos.mp proj).trans
        (mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr neg.le) (sq_nonneg _))
    · contradiction

end MRCN.Split.Ascent
