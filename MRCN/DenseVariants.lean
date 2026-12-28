import MRCN.Dense

/-!
# Numerical variants of the candidate gap (Corollary 4.9 and the remark after it)

With `q_i = k_i + 2` and `λ_ij = 1 - 2R_i/q_i - 2R_j/q_j`:
* uniform size `q ≥ 2(R_i + R_j)` for all pairs gives `Fits` (`fits_of_uniform`);
* `q = 2R + 3` gives `λ_ij ≥ 3/q` (`uniform_lambda`);
* `q_i ≥ 8R_i` gives `λ_ij ≥ 1/2` (`lambda_half`);
* a row with `budget R < k_i²`, for instance `k_i ≥ 2R + 1`, is good in every
  drawing reaching the target (`protected_row`, `protected_of_size`), so a
  fixed set of indispensable rows can be protected one by one;
* erasing bad rows leaves a realized partial system (`erase_bad`), and the
  protected rows are realized simultaneously (`protected_realized`).
-/

set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace MRCN
variable {I V : Type} [Fintype I] (T : I → Row V) (z : V → Pt) (p m : V)

theorem q_pos (k : ℕ) : 0 < q k := by unfold q; positivity

omit [Fintype I] in
/-- Corollary 4.9, first condition, for a uniform size. -/
theorem fits_of_uniform (Q : ℝ) (hq : ∀ i, q (T i).k = Q)
    (h : ∀ i j, i ≠ j → 2 * (((T i).R.card : ℝ) + (T j).R.card) ≤ Q) : Fits T := by
  intro i j ne
  have pos := q_pos (T i).k
  rw [hq i] at pos
  unfold coeff
  rw [hq i, hq j, ← add_div, div_le_one pos]
  linarith [h i j ne]

/-- For `q = 2R + 3` every pair coefficient is at least `3/q`. -/
theorem uniform_lambda (h : ∀ i, ((T i).k : ℝ) = 2 * readers T + 1) {i j : I} (ne : i ≠ j) :
    3 / q (T i).k ≤ 1 - coeff (T i) - coeff (T j) := by
  have hp : ((T i).R.card : ℝ) + (T j).R.card ≤ readers T := by
    have e := sum_le_sum_of_subset_of_nonneg (f := fun a => ((T a).R.card : ℝ))
      (subset_univ ({i, j} : Finset I)) (fun _ _ _ => Nat.cast_nonneg _)
    rw [sum_pair ne] at e
    exact e
  have qi : q (T i).k = 2 * readers T + 3 := by unfold q; rw [h i]; ring
  have qj : q (T j).k = 2 * readers T + 3 := by unfold q; rw [h j]; ring
  have pos : 0 < 2 * readers T + 3 := by linarith [readers_nn T]
  unfold coeff
  rw [qi, qj]
  rw [show 1 - 2 * ((T i).R.card : ℝ) / (2 * readers T + 3) - 2 * ((T j).R.card : ℝ) / (2 * readers T + 3) =
      (2 * readers T + 3 - 2 * (((T i).R.card : ℝ) + (T j).R.card)) / (2 * readers T + 3) by
    field_simp; ring]
  apply div_le_div_of_nonneg_right _ pos.le
  linarith

omit [Fintype I] in
/-- Remark after Corollary 4.9: `q_i ≥ 8R_i` gives `λ_ij ≥ 1/2`. -/
theorem lambda_half (h : ∀ i, 8 * ((T i).R.card : ℝ) ≤ q (T i).k) (i j : I) :
    1 / 2 ≤ 1 - coeff (T i) - coeff (T j) := by
  have c : ∀ a, coeff (T a) ≤ 1 / 4 := by
    intro a
    unfold coeff
    rw [div_le_iff₀ (q_pos _)]
    linarith [h a]
  linarith [c i, c j]

omit [Fintype I] in
theorem fits_of_eight (h : ∀ i, 8 * ((T i).R.card : ℝ) ≤ q (T i).k) : Fits T := by
  intro i j _
  linarith [lambda_half T h i j]

/-- Corollary 4.9, quantitative form for one row: a bad row costs `k_i²`. -/
theorem bad_bound (hf : Fits T) (i : I) (hb : ¬Good (T i) z p m) :
    score T z p m ≤ target T + budget (readers T) - ((T i).k : ℝ) ^ 2 := by
  unfold score
  linarith only [bad_row T z p m hf i hb, residual_cap T z p m]

/-- A protected row is good in every drawing reaching the target. -/
theorem protected_row (hf : Fits T) (i : I) (hk : budget (readers T) < ((T i).k : ℝ) ^ 2)
    (hu : target T ≤ score T z p m) : Good (T i) z p m := by
  by_contra hb
  linarith only [bad_bound T z p m hf i hb, hu, hk]

theorem protected_of_size (hf : Fits T) (i : I) (hk : 2 * readers T + 1 ≤ ((T i).k : ℝ))
    (hu : target T ≤ score T z p m) : Good (T i) z p m := by
  apply protected_row T z p m hf i _ hu
  have r := readers_nn T
  unfold budget
  nlinarith

omit [Fintype I] in
/-- Erasing bad rows leaves a realized partial system: one form per row,
realized on every good row, with the witnesses fixed. -/
theorem erase_bad (valid : ∀ i, Valid (T i) p m) :
    ∃ F : I → Form, ∀ i, Good (T i) z p m → Realized (T i) z (F i) := by
  have h : ∀ i, ∃ f : Form, Good (T i) z p m → Realized (T i) z f := by
    intro i
    by_cases g : Good (T i) z p m
    · obtain ⟨a, b, hab⟩ := decode _ _ _ _ (valid i) g
      exact ⟨_, fun _ => hab⟩
    · exact ⟨⟨0, 0, 0⟩, fun h => absurd h g⟩
  exact Classical.skolem.mp h

/-- Protected rows are realized, simultaneously, in every drawing reaching the target. -/
theorem protected_realized (valid : ∀ i, Valid (T i) p m) (hf : Fits T)
    (hu : target T ≤ score T z p m) :
    ∃ F : I → Form, ∀ i, 2 * readers T + 1 ≤ ((T i).k : ℝ) → Realized (T i) z (F i) := by
  obtain ⟨F, hF⟩ := erase_bad T z p m valid
  exact ⟨F, fun i hk => hF i (protected_of_size T z p m hf i hk hu)⟩

end MRCN
