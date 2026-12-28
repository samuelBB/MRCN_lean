import MRCN.LossScale
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace MRCN.Precision
open Weighted Record

/-- Weighted Theorem 1.5. Graph size, number of edges, integer weight budget,
threshold and near-optimal versions for a single family of graphs. -/
theorem weighted (bound : ℕ) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : E → V × V) (w : E → ℕ),
      let N := Fintype.card V
      Graph.Simple G ∧ bound < N ∧ Fintype.card E ≤ 60000*N ∧
      (∀ e, 0 < w e ∧ w e ≤ 10^12*N^2) ∧
      ∃ (k : ℕ) (K : ℝ) (d₀ : V → Pt), N ≤ 200000*k ∧ Graph.gp d₀ ∧
        K ≤ Weighted.score G w d₀ ∧
        (∀ (d : V → Pt) (b : ℕ), Grid d b → K ≤ Weighted.score G w d → 2^k ≤ b) ∧
        ∀ L : ℕ, N < 2^L → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
          10^20*δ*(N:ℝ)^2*(L:ℝ)^2 ≤ 1 →
          ∀ d : V → Pt, (1-δ)*Weighted.score G w d₀ ≤ Weighted.score G w d →
            ∀ b, Grid d b → 2^k ≤ b := by
  let h := bound+4
  obtain ⟨A⟩ := Model.atlas h
  let D := Slots.data A
  let W := table D
  let X := Node (Slots.Line h) (Slots.Lab h)
  have sz := Slots.small A
  have fit : Feasible W := Slots.realized A
  obtain ⟨d₀,g,att⟩ := completeness W (fee D h) fit
  obtain ⟨lo,hi,ed⟩ := Weighted.order sz
  have big : 16 ≤ (2:ℕ)^h :=
    Nat.pow_le_pow_right (n:=2) (by decide) (show 4 ≤ h by unfold h;omega)
  have lb : bound < 2^h := lt_trans (by unfold h;omega) (Nat.lt_two_pow_self (n:=h))
  have mid : Fintype.card X ≤ 100000*((7*2^h)/8) := by
    change Fintype.card X ≤ 50000*2^h at hi
    omega
  obtain ⟨k,kn,kb⟩ := plain (by omega) mid
  have get (d : X → Pt) (b : ℕ) (grid : Grid d b)
      (s : threshold D h ≤ Weighted.score (graph W) (weights W (fee D h)) d) :
      2^k ≤ b := kb b (additive sz (Slots.layout A) d s b grid)
  have nn : 0 ≤ risk h := by unfold risk;positivity
  refine ⟨X,Label W,inferInstance,inferInstance,graph W,weights W (fee D h),simple W,lb.trans_le lo,
    ed.trans (Nat.mul_le_mul_left _ lo),max_weight sz,k,threshold D h,d₀,kn,g,
    (sub_le_self _ nn).trans att,get,?_⟩
  intro L l δ n _ tol d near b grid
  exact get d b grid ((relative sz d₀ att l n tol).trans near)
end MRCN.Precision
