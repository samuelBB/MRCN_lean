import MRCN.Rounding
set_option autoImplicit false
noncomputable section
namespace MRCN.Sample
open Finset
variable {I : Type}

/-- When consecutive nonzero weights are separated by more than the total
coefficient mass, integral coefficients cannot cancel the leading term. -/
theorem dominant (s : Finset I) (c : I → ℤ) (w : I → ℝ) (B : ℝ)
    (large : (∑ i ∈ s, |(c i:ℝ)|) < B)
    (present : ∃ i ∈ s, c i ≠ 0)
    (pos : ∀ i ∈ s, 0 < |w i|)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → |w i| ≤ |w j| → B*|w i| ≤ |w j|) :
    ∑ i ∈ s, (c i:ℝ)*w i ≠ 0 := by
  classical
  obtain ⟨i,hi,ci⟩ := present
  obtain ⟨m,hm,best⟩ := exists_max_image (s.filter (fun i => c i ≠ 0)) (fun i => |w i|)
    ⟨i,mem_filter.mpr ⟨hi,ci⟩⟩
  obtain ⟨ms,cm⟩ := mem_filter.mp hm
  have g : (1:ℝ) ≤ |(c m:ℝ)| := by exact_mod_cast (Int.one_le_abs cm)
  have bp := (sum_nonneg (s:=s) (fun i _ => abs_nonneg (c i:ℝ))).trans_lt large
  intro e
  rw [← add_sum_erase s _ ms] at e
  have h : B*|∑ i ∈ s.erase m, (c i:ℝ)*w i| < B*|(c m:ℝ)*w m| := by
    calc
      _ ≤ B * ∑ i ∈ s.erase m, |(c i:ℝ)*w i| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) bp.le
      _ ≤ ∑ i ∈ s.erase m, |(c i:ℝ)| *|w m| := by
        rw [mul_sum]
        refine sum_le_sum fun j hj => ?_
        obtain ⟨ne,js⟩ := mem_erase.mp hj
        by_cases z : c j = 0
        · simp [z]
        rw [abs_mul,mul_left_comm]
        exact mul_le_mul_of_nonneg_left (sep j js m ms ne (best j (mem_filter.mpr ⟨js,z⟩)))
          (abs_nonneg _)
      _ ≤ (∑ i ∈ s, |(c i:ℝ)|)*|w m| := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right
          (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => abs_nonneg _)) (abs_nonneg _)
      _ < B*|w m| := mul_lt_mul_of_pos_right large (pos m ms)
      _ ≤ _ := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg _) g) bp.le
  rw [eq_neg_of_add_eq_zero_right e,abs_neg] at h
  exact (lt_irrefl _) h

theorem separated_powers {B t x : ℝ} {D : ℕ} (bp : 1 < B) (xp : B ≤ |x|)
    (tp : B*|x|^D ≤ t) {i j k l : ℕ} (jD : j ≤ D)
    (e : i < k ∨ i = k ∧ j < l) :
    B*|t^i*x^j| ≤ |t^k*x^l| := by
  have a := bp.le.trans xp
  have b : 1 ≤ t := (one_le_mul_of_one_le_of_one_le bp.le (one_le_pow₀ a)).trans tp
  simp only [abs_mul,abs_pow,abs_of_pos (zero_lt_one.trans_le b)]
  rcases e with u|⟨rfl,u⟩
  · calc
      _ = (B*|x|^j)*t^i := by ring
      _ ≤ t*t^i := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ a jD) (zero_le_one.trans bp.le)).trans tp)
        (pow_nonneg (zero_le_one.trans b) _)
      _ ≤ t^k := by rw [← pow_succ'];exact pow_le_pow_right₀ b u
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ a)
  · rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (mul_le_mul_of_nonneg_right xp (by positivity)).trans
      (by rw [← pow_succ'];exact pow_le_pow_right₀ a u)
end MRCN.Sample
