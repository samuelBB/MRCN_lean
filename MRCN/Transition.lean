import MRCN.WeightedBands
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace MRCN.Band
open Copies Record Weighted

/-- The weighted lower half of Theorem 7.3. The same simple graph and
integer weights work simultaneously for all k=n+1 in [1,h+1]. -/
theorem weighted (h : ℕ) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : E → V × V) (w : E → ℕ) (d₀ : V → Pt),
      let N := Fintype.card V
      Graph.Simple G ∧ Graph.gp d₀ ∧ 2^h ≤ N ∧ N ≤ 50037*2^h ∧ Fintype.card E ≤ 60037*N ∧
      (∀ e, 0 < w e ∧ w e ≤ 10^12*N^2) ∧
      ∀ n : ℕ, n ≤ h → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → Tolerance h n δ →
        ∀ d : V → Pt, (1-δ)*Weighted.score G w d₀ ≤ Weighted.score G w d →
        ∀ bits, Grid d bits → 2^(2^n/2) < 22+48*bits := by
  obtain ⟨A⟩ := Model.atlas h
  let D := Slots.data A
  let W := table D
  let r := extra D h
  let Y := X r (Slots.Lab h)
  have sz : Source.LinearSize D h := Slots.small A
  have fit : Feasible W := Slots.realized A
  obtain ⟨d₀,g,att⟩ := Copies.attain W r (fee D h) fit
  obtain ⟨lo,hi,ed⟩ := Weighted.order sz
  have u := sum_extra D h sz.loads
  have sizes := Copies.size (V:=Slots.Lab h) r
  have count := Copies.count W r
  have t : 2^h ≤ Fintype.card Y ∧ Fintype.card Y ≤ 50037*2^h ∧
      Fintype.card (E W r) ≤ 60037*Fintype.card Y := by
    unfold Y
    unfold W r at *
    omega
  refine ⟨Y,E W r,inferInstance,inferInstance,Copies.edges W r,wt W r (fee D h),d₀,
    Copies.simple W r,g,t.1,t.2.1,t.2.2,limits sz,?_⟩
  intro n size δ nn le tol d near bits grid
  exact heavy_bits sz (Slots.realized A) (Slots.layout A) size nn tol d
    ((mul_le_mul_of_nonneg_left att (sub_nonneg.mpr le)).trans near) bits grid
end MRCN.Band
