import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.Lipschitz

/-! # A continuous logarithm on the square
A nonvanishing continuous map on the unit square has a continuous logarithm,
given by a finite telescoping sum. No covering theory is used.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk
open Complex Finset
local notation "J" => unitInterval

private theorem ratio_slit {a b : ℂ} (ha : a ≠ 0) (h : ‖b - a‖ < ‖a‖) : b / a ∈ slitPlane := by
  left
  have e : b / a - 1 = (b - a) / a := by field_simp
  have n : ‖b / a - 1‖ < 1 := by
    rw [e, norm_div]
    exact (div_lt_one (norm_pos_iff.mpr ha)).mpr h
  have r := (abs_re_le_norm (b / a - 1)).trans_lt n
  rw [sub_re, one_re, abs_lt] at r
  linarith [r.1]

private def grid (N k : ℕ) : J := Set.projIcc 0 1 zero_le_one ((k : ℝ) / N)

private theorem grid_zero (N : ℕ) : grid N 0 = 0 := by
  simp [grid, Set.projIcc_left]

private theorem grid_last {N : ℕ} (h : 0 < N) : grid N N = 1 := by
  have : (N : ℝ) / N = 1 := div_self (by exact_mod_cast h.ne')
  simp [grid, this, Set.projIcc_right]

private theorem grid_step (N k : ℕ) (h : 0 < N) : dist (grid N (k + 1)) (grid N k) ≤ 1 / N := by
  have p : (0 : ℝ) < N := by exact_mod_cast h
  refine (LipschitzWith.projIcc (zero_le_one (α := ℝ))).dist_le_mul _ _ |>.trans ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  have : ((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N = 1 / N := by push_cast; ring
  rw [this, abs_of_pos (by positivity)]

private theorem scaled {A : Type} [TopologicalSpace A] {f g : A → J} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun a => f a * g a :=
  continuous_induced_rng.2
    ((continuous_subtype_val.comp hf).mul (continuous_subtype_val.comp hg))

/-- A continuous logarithm on the square, by a finite telescoping sum. -/
theorem exists_log (F : C(J × J, ℂ)) (hF : ∀ z, F z ≠ 0) :
    ∃ L : C(J × J, ℂ), ∀ z, exp (L z) * F (0, 0) = F z := by
  let H : J × (J × J) → ℂ := fun q => F (q.1 * q.2.1, q.1 * q.2.2)
  have cH : Continuous H := F.continuous.comp
    ((scaled continuous_fst (continuous_fst.comp continuous_snd)).prodMk
      (scaled continuous_fst (continuous_snd.comp continuous_snd)))
  obtain ⟨z₀, _, low⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := J × J))
    (continuous_norm.comp F.continuous).continuousOn
  have pos : 0 < ‖F z₀‖ := norm_pos_iff.mpr (hF z₀)
  have low' : ∀ z, ‖F z₀‖ ≤ ‖F z‖ := fun z => low (Set.mem_univ z)
  obtain ⟨d, dpos, near⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous cH) _ pos
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt dpos
  let N := n + 1
  have hN : 0 < N := Nat.succ_pos n
  have close (k : ℕ) (z : J × J) : ‖H (grid N (k + 1), z) - H (grid N k, z)‖ < ‖H (grid N k, z)‖ := by
    refine lt_of_lt_of_le ?_ (low' _)
    rw [← dist_eq_norm]
    apply near
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    refine (grid_step N k hN).trans_lt ?_
    simpa [N] using hn
  have ne (k : ℕ) (z : J × J) : H (grid N k, z) ≠ 0 := hF _
  let f (k : ℕ) (z : J × J) := log (H (grid N (k + 1), z) / H (grid N k, z))
  have cf (k : ℕ) : Continuous (f k) := by
    refine Continuous.clog ?_ fun z => ratio_slit (ne k z) (close k z)
    exact (cH.comp (by fun_prop)).div (cH.comp (by fun_prop)) (ne k)
  refine ⟨⟨fun z => ∑ k ∈ range N, f k z, continuous_finset_sum _ fun k _ => cf k⟩, fun z => ?_⟩
  have tel (m : ℕ) : exp (∑ k ∈ range m, f k z) * H (grid N 0, z) = H (grid N m, z) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, exp_add, mul_right_comm, ih, exp_log (div_ne_zero (ne _ z) (ne m z)),
        mul_div_cancel₀ _ (ne m z)]
  have := tel N
  rw [grid_zero, grid_last hN] at this
  simpa [H] using this

end MRCN.Split.Pseudolinear.Disk
