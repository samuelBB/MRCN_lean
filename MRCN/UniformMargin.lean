import MRCN.WeightedBounded

/-! # A relative margin for the common core weight
In the compact weighted gadget the light-light score is at most half
the square of the light mass. The other half pays for a loss in score
without losing even one row. This argument uses no copying-tree locality.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace MRCN.Weighted
open Finset
open scoped Classical

theorem half_mass {E : Type} [Fintype E] (w : E → ℕ) (e : E → Edge) :
    2 * sumScore w e ≤ mass w ^ 2 := by
  rw [sumScore,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),mass,pow_two,sum_mul]
  simp only [mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_of_le_one_right (show (0:ℝ) ≤ (w i:ℝ)*w j by positivity) (mark_le _)

variable {I V : Type} [Fintype I] (W : I → Row V) (w : I → ℕ)
  (d : Node I V → Pt)

theorem half_deficit :
    2 * (score (graph W) (weights W w) d + ∑ i, charge W w d i) ≤
      2 * reference W w + mass (rate W)^2 := by
  have u := sum_le_sum (s:=univ) fun i _ => row_budget W w d i
  rw [sum_add_distrib] at u
  rw [accounts,reference]
  linarith only [u,cores_le w (Graph.draw hubs d),half_mass (rate W) (Graph.draw (aux W) d)]

theorem seen_with_margin (i : I) (big : mass (rate W)^2 < (w i:ℝ))
    (high : reference W w ≤ score (graph W) (weights W w) d + (w i:ℝ)/2) :
    seen W d i := by
  by_contra bad
  have q := summand _ (charge_nn W w d) (mem_univ i)
  have f : charge W w d i = (w i:ℝ) := if_neg bad
  linarith only [q,high,f,big,half_deficit W w d]

end MRCN.Weighted

namespace MRCN.WeightedBounded
open Weighted Finset
open scoped Classical
variable {I V : Type} [Fintype I] [Fintype V] (R : I → Finset V) (pos : I → V → Bool)

private theorem scale_loss {N W S δ : ℝ} (n : 1 ≤ N) (p : 0 < W) (cap : W ≤ 2601*N^2+1)
    (size : 2*S ≤ (2*N*W)^2) (nn : 0 ≤ δ) (tol : 10408*δ*N^4 ≤ 1) :
    δ*S ≤ W/2 := by
  have u : W ≤ 2602*N^2 := by nlinarith
  have v := mul_le_mul_of_nonneg_left u (show 0 ≤ 4*δ*N^2*W by positivity)
  linarith only [v,mul_le_mul_of_nonneg_right tol p.le,mul_le_mul_of_nonneg_left size nn]

/-- A common core weight suffices to retain every row at this accuracy.
The witness drawing need only reach the explicit reference score. -/
theorem all_seen_near
    (d₀ d : Node (Incidence.Bounded.Row R pos) (Incidence.Bounded.Wit R pos) → Pt)
    (att : reference (rows R pos) (wt R pos) ≤
      Weighted.score (graph (rows R pos)) (weights (rows R pos) (wt R pos)) d₀)
    {δ : ℝ} (nn : 0 ≤ δ)
    (tol : 10408*δ*(Fintype.card (Node (Incidence.Bounded.Row R pos)
      (Incidence.Bounded.Wit R pos)) : ℝ)^4 ≤ 1)
    (near : (1-δ)*Weighted.score (graph (rows R pos)) (weights (rows R pos) (wt R pos)) d₀ ≤
      Weighted.score (graph (rows R pos)) (weights (rows R pos) (wt R pos)) d) :
    ∀ i, seen (rows R pos) d i := by
  intro i
  let T := rows R pos
  let F := (fee R pos : ℝ)
  let N := (Fintype.card (Node (Incidence.Bounded.Row R pos) (Incidence.Bounded.Wit R pos)) : ℝ)
  let S := Weighted.score (graph T) (weights T (wt R pos)) d₀
  have big : mass (rate T)^2 < F := uniform_ok T
  have fp := (sq_nonneg _).trans_lt big
  have cap : F ≤ 2601*N^2+1 := by unfold F N; exact_mod_cast fee_le R pos
  have nr : (Fintype.card (Incidence.Bounded.Row R pos):ℝ) ≤ N := by
    unfold N
    rw [vertices]
    exact_mod_cast (by omega : Fintype.card (Incidence.Bounded.Row R pos) ≤
      Fintype.card (Incidence.Bounded.Wit R pos) + Fintype.card (Incidence.Bounded.Row R pos) * 4)
  have n : 1 ≤ N := le_trans (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩) nr
  have one : 1 ≤ F := by
    have q : 0 < fee R pos := by unfold F at fp; exact_mod_cast fp
    unfold F
    exact_mod_cast q
  have m : mass (weights T (wt R pos)) ≤ 2*N*F := by
    rw [weight_mass]
    have e : mass (wt R pos) = (Fintype.card (Incidence.Bounded.Row R pos):ℝ)*F := by
      simp [mass,wt,F]
    have a : mass (rate T) ≤ F := by nlinarith
    rw [e]
    linarith only [a,mul_le_mul_of_nonneg_right nr fp.le,mul_le_mul_of_nonneg_right n fp.le]
  have bound : 2*S ≤ (2*N*F)^2 := by
    unfold S
    rw [asSum]
    exact (half_mass _ _).trans (pow_le_pow_left₀
      (sum_nonneg fun _ _ => Nat.cast_nonneg _) m 2)
  have loss := scale_loss n fp cap bound nn tol
  apply seen_with_margin T (wt R pos) d i big
  change reference T (wt R pos) ≤ S at att
  change (1-δ)*S ≤ Weighted.score (graph T) (weights T (wt R pos)) d at near
  change reference T (wt R pos) ≤ Weighted.score (graph T) (weights T (wt R pos)) d + F/2
  linarith only [loss,att,near]

end MRCN.WeightedBounded
