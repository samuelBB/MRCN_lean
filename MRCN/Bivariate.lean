import MRCN.Dominance
set_option autoImplicit false
noncomputable section
namespace MRCN.Sample
open Finset
variable {I : Type} [Fintype I]

/-- Group equal exponent pairs first. The unique nonzero contribution
with t-degree zero witnesses a surviving integer coefficient. -/
theorem bivariate (c : I → ℤ) (p q : I → ℕ) (o : I) (base : c o ≠ 0) (z : p o = 0)
    (unique : ∀ i, c i ≠ 0 → p i = 0 → i = o) {D : ℕ} (deg : ∀ i, q i ≤ D)
    {B t x : ℝ} (bp : 1 < B) (mass : ∑ i, |(c i:ℝ)| < B) (xp : B ≤ |x|)
    (tp : B*|x|^D ≤ t) :
    ∑ i, (c i:ℝ)*(t^(p i)*x^(q i)) ≠ 0 := by
  classical
  let f (i : I) := (p i,q i)
  let S := univ.image f
  let g (j : ℕ × ℕ) := ∑ i ∈ univ.filter (fun i => f i = j), c i
  let w (j : ℕ × ℕ) := t^j.1*x^j.2
  have mem (i : I) (_ : i ∈ univ) : f i ∈ S := mem_image_of_mem _ (mem_univ _)
  have gm : ∑ j ∈ S, |(g j:ℝ)| < B := by
    apply lt_of_le_of_lt _ mass
    rw [← sum_fiberwise_of_maps_to mem]
    apply sum_le_sum
    intro j _
    unfold g
    push_cast
    exact abs_sum_le_sum_abs _ _
  have pres : ∃ j ∈ S, g j ≠ 0 := by
    refine ⟨f o,mem o (mem_univ _),?_⟩
    unfold g
    rw [sum_eq_single o]
    · exact base
    · intro i hi ne
      have a := (mem_filter.mp hi).2
      by_contra cne
      exact ne (unique i cne ((congrArg Prod.fst a).trans z))
    · simp
  have h : 0 < t := lt_of_lt_of_le (mul_pos (zero_lt_one.trans bp) (pow_pos (zero_lt_one.trans (bp.trans_le xp)) _)) tp
  have ne : x ≠ 0 := abs_pos.mp (zero_lt_one.trans (bp.trans_le xp))
  have pos (j) (_ : j ∈ S) : 0 < |w j| := abs_pos.mpr (by unfold w;positivity)
  have cap (i) (hi : i ∈ S) : i.2 ≤ D := by
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    exact deg u
  have sep (i) (hi : i ∈ S) (j) (hj : j ∈ S) (m : i ≠ j) (l : |w i| ≤ |w j|) :
      B*|w i| ≤ |w j| := by
    by_cases e : i.1 < j.1 ∨ i.1 = j.1 ∧ i.2 < j.2
    · exact separated_powers bp xp tp (cap _ hi) e
    have b : j.1 < i.1 ∨ j.1 = i.1 ∧ j.2 < i.2 := by
      have diff : i.1 ≠ j.1 ∨ i.2 ≠ j.2 := by by_contra! c; exact m (Prod.ext c.1 c.2)
      omega
    have d : B*|w j| ≤ |w i| := separated_powers bp xp tp (cap _ hj) b
    exact False.elim ((not_lt_of_ge (d.trans l)) (lt_mul_of_one_lt_left (pos _ hj) bp))
  have r := dominant S g w B gm pres pos sep
  rw [← sum_fiberwise_of_maps_to mem]
  convert r using 2
  rename_i j
  simp only [g,Int.cast_sum,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [← (mem_filter.mp hi).2]
end MRCN.Sample
