import MRCN.Safeguards
set_option autoImplicit false
noncomputable section
namespace MRCN.Band
open Weighted Copies Record Finset
open scoped Classical
variable {I V : Type} [Fintype I] [Fintype V] {D : Source.Raw I V} {h n : ℕ} {δ : ℝ}

theorem heavy_bits (sz : Source.LinearSize D h) (src : Source.realizable D)
    (layout : Layout (Source.rawSheet D) h)
    (size : n ≤ h) (nn : 0 ≤ δ) (tol : Tolerance h n δ)
    (d : X (extra D h) V → Pt)
    (good : (1-δ)*reference (table D) (whole D h) ≤
      Weighted.score (Copies.edges (table D) (extra D h)) (wt (table D) (extra D h) (fee D h)) d)
    (bits : ℕ) (grid : Grid d bits) : 2^(2^n/2) < 22+48*bits := by
  obtain ⟨y,move,bill⟩ := project (table D) (extra D h) (fee D h) d
  let cost := charge (table D) (whole D h) y
  have cap : (∑ i, cost i) ≤ risk h + δ*reference (table D) (whole D h) := by
    unfold cost whole
    unfold whole at good
    linarith only [good,bill,Weighted.residual_cap D sz]
  have base : ((2:ℝ)^h)^2 ≤ risk h := by
    unfold risk;linarith only [sq_nonneg ((2:ℝ)^h)]
  have pos := (show (0:ℝ) < (2^h)^2 by positivity).trans_le base
  have s := slack size nn tol base (weighted_upper sz src) cap
  have price (i) (miss : ¬seen (table D) y i) :
      (2:ℝ)^h*cost i = 32*risk h*Size.cost h (D.owner i) := by
    unfold cost;rw [charge,if_neg miss,full_price]
  have nc (i) : 0 ≤ cost i := charge_nn _ _ _ _
  have prot : ∀ i, D.owner i = none → seen (table D) y i := by
    intro i e
    by_contra bad
    have u := (summand cost nc (mem_univ i)).trans_lt
      (protect pos s (sum_nonneg fun j _ => nc j))
    have t := price i bad
    rw [e,Size.cost] at t
    linarith only [t,mul_lt_mul_of_pos_left u (show (0:ℝ)<2^h by positivity)]
  have lost : 16*(n+1)*Bypass.loss h (gone D y) ≤ 2^h*(h+1) := by
    refine Bypass.cost_of_erasure D.owner cost nc pos ?_ s
    intro v e
    obtain ⟨i,hi,bad⟩ := of_decide_eq_true e
    exact ⟨i,hi,by rw [price i bad,hi,Size.cost]⟩
  obtain ⟨r⟩ := Weighted.decode D y (move bits grid) prot
  exact Bypass.all_bands bits (assemble layout r) size lost

theorem limits (sz : Source.LinearSize D h) (e : E (table D) (extra D h)) :
    0 < wt (table D) (extra D h) (fee D h) e ∧
    wt (table D) (extra D h) (fee D h) e ≤ 10^12*Fintype.card (X (extra D h) V)^2 := by
  have lo : Fintype.card (Node I V) ≤ Fintype.card (X (extra D h) V) := by
    rw [Copies.size];omega
  have project (j : Label (table D)) := max_weight sz j
  have take (j : Label (table D)) :=
    And.intro (project j).1 ((project j).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lo 2)))
  cases e with
  | inl c => exact take (.inl c.1)
  | inr j => exact take (.inr j)
end MRCN.Band
