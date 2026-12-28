import MRCN.CutRuntime

set_option autoImplicit false
noncomputable section
namespace MRCN.Split.MaxCutContract

open Finset

/-- An optimum-based guarantee for each restriction supplies the comparison
cut guarantee expected by the crossing driver. -/
def ofOptimum {X I Ω : Type} [Fintype I] [Fintype Ω] (G : I → Pair X)
    (weight : Ω → ℝ) (nonnegative : ∀ ω, 0 ≤ weight ω)
    (normalized : ∑ ω, weight ω = 1) (run : Finset I → Ω → X → Bool)
    (ratio : ∀ E, (0.878 : ℝ) * mc (Mass.restrictEdges G E) ≤
      ∑ ω, weight ω * cut (Mass.restrictEdges G E) (run E ω)) : Mass.CutOracle (Ω := Ω) G where
  weight := weight
  nonnegative := nonnegative
  normalized := normalized
  run := run
  ratio := by
    intro E c
    exact (mul_le_mul_of_nonneg_left
      (by exact_mod_cast le_mc (Mass.restrictEdges G E) c) (by norm_num)).trans (ratio E)

theorem ratio_optimum {X I Ω : Type} [Fintype I] [Fintype Ω] (G : I → Pair X)
    (O : Mass.CutOracle (Ω := Ω) G) (E : Finset I) :
    (0.878 : ℝ) * mc (Mass.restrictEdges G E) ≤
      ∑ ω, O.weight ω * cut (Mass.restrictEdges G E) (O.run E ω) := by
  obtain ⟨c,hc⟩ := best (Mass.restrictEdges G E)
  simpa only [hc] using O.ratio E c

/-- A bounded nonnegative observable loses at most its range bound times the
one-sided mass deficit. For normalized laws on a finite set, that deficit
is their total variation distance. -/
theorem rounding_loss {Ω : Type} [Fintype Ω] (p q f : Ω → ℝ) (B δ : ℝ)
    (f0 : ∀ i, 0 ≤ f i) (fB : ∀ i, f i ≤ B)
    (tv : (∑ i, max (p i - q i) 0) ≤ δ) (hB : 0 ≤ B) :
    (∑ i, p i * f i) - δ * B ≤ ∑ i, q i * f i := by
  have per (i : Ω) : (p i - q i) * f i ≤ max (p i - q i) 0 * B :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (f0 i)).trans
      (mul_le_mul_of_nonneg_left (fB i) (le_max_right _ _))
  have sum := sum_le_sum (s := (univ : Finset Ω)) fun i _ => per i
  simp only [sub_mul,sum_sub_distrib,← sum_mul] at sum
  have err := mul_le_mul_of_nonneg_right tv hB
  linarith

/-- The unweighted optimum is an integer. For a positive optimum, SDP
objective deficit and expected rounding loss of at most 1/4000 each
fit below the gap from the certified GW constant to 0.878. -/
theorem gw_margin (opt : ℕ) (α ε exactMean finiteMean : ℝ)
    (alpha : (0.87856 : ℝ) ≤ α) (eps : ε ≤ 1/4000)
    (rounded : α * ((opt : ℝ) - ε) ≤ exactMean)
    (loss : exactMean - 1/4000 ≤ finiteMean) (nonneg : 0 ≤ finiteMean) :
    (0.878 : ℝ) * opt ≤ finiteMean := by
  by_cases zero : opt = 0
  · simpa [zero] using nonneg
  · have one : (1 : ℝ) ≤ opt := by exact_mod_cast (Nat.pos_of_ne_zero zero)
    have multiplier : 0 ≤ (opt : ℝ) - ε := by linarith
    have q := (mul_le_mul_of_nonneg_right alpha multiplier).trans rounded
    have slack := mul_nonneg (show 0 ≤ (0.87856 : ℝ) - 0.878 by norm_num)
      (show 0 ≤ (opt : ℝ) - 1 by linarith)
    linarith only [q,loss,eps,slack]

/-- Finite cut distributions may be compared on the set of Boolean cuts.
Here the error budget is stated without division, so it also covers an empty
edge restriction. No independence between different queries is required. -/
theorem finite_ratio {X I : Type} [DecidableEq X] [Fintype X] [Fintype I] (G : I → Pair X)
    (p q : (X → Bool) → ℝ) (q0 : ∀ c, 0 ≤ q c) (α ε : ℝ)
    (alpha : (0.87856 : ℝ) ≤ α) (eps : ε ≤ 1/4000)
    (ideal : α * ((mc G : ℝ) - ε) ≤ ∑ c, p c * cut G c)
    (tv : (∑ c, max (p c - q c) 0) * (Fintype.card I : ℝ) ≤ 1/4000) :
    (0.878 : ℝ) * mc G ≤ ∑ c, q c * cut G c := by
  classical
  have b (c : X → Bool) : (cut G c : ℝ) ≤ Fintype.card I := by exact_mod_cast cut_le G c
  have loss := rounding_loss p q (fun c => (cut G c : ℝ)) (Fintype.card I)
    (∑ c, max (p c - q c) 0) (fun _ => Nat.cast_nonneg _) b le_rfl (Nat.cast_nonneg _)
  have stable : (∑ c, p c * (cut G c : ℝ)) - 1/4000 ≤ ∑ c, q c * (cut G c : ℝ) := by
    linarith only [tv,loss]
  exact gw_margin (mc G) α ε _ _ alpha eps ideal stable
    (sum_nonneg fun c _ => mul_nonneg (q0 c) (Nat.cast_nonneg _))

/-- A solver can bound the rounding error by controlling the separation
probabilities of the actual edges, without bounding the whole cut law. -/
theorem cut_expectation_loss {X I Ω : Type} [Fintype I] [Fintype Ω]
    (G : I → Pair X) (p q : Ω → ℝ) (cutOf : Ω → X → Bool) (err : I → ℝ)
    (each : ∀ i, (∑ ω, p ω * (tick (cutOf ω (G i).1 ≠ cutOf ω (G i).2) : ℝ)) -
      err i ≤ ∑ ω, q ω * (tick (cutOf ω (G i).1 ≠ cutOf ω (G i).2) : ℝ)) :
    (∑ ω, p ω * (cut G (cutOf ω) : ℝ)) - ∑ i, err i ≤ ∑ ω, q ω * (cut G (cutOf ω) : ℝ) := by
  have sum := sum_le_sum (s := (univ : Finset I)) fun i _ => each i
  simp only [sum_sub_distrib] at sum
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i ω => q ω *
    (tick (cutOf ω (G i).1 ≠ cutOf ω (G i).2) : ℝ))] at sum
  simpa only [cut,Nat.cast_sum,mul_sum] using sum

end MRCN.Split.MaxCutContract
