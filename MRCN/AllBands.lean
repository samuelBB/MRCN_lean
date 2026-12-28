import MRCN.IntegralStock
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace MRCN.Template
open Slots Bypass
def stockBits (d : ℕ) := Sample.budget (230+110*d)

/-- The explicit exponent is linear in the number of prototypes. -/
theorem stock_formula (d : ℕ) : stockBits d = 9+3*2^(2306+1100*d) := by
  unfold stockBits Sample.budget Sample.exponent
  rw [show 2*(5*(230+110*d)+1)+4 = 2306+1100*d by omega]

theorem small_charts (d : ℕ) : SmallCharts d (stockBits d) := by
  classical
  intro F X hf hx P M e
  have h : 2*(Fintype.card ↥F + Fintype.card ↥X) ≤ 230+110*d := by
    simp only [Fintype.card_coe];omega
  obtain ⟨a,c,w,u,t,r⟩ := Sample.integer_stock (fun i : ↥F => i.val) (fun v : ↥X => v.val)
    P M (fun i => e i.val i.property) h
  refine ⟨fun i => if hi : i ∈ F then a ⟨i,hi⟩ else 0,
    fun i => if hi : i ∈ F then c ⟨i,hi⟩ else 0,
    fun v => if hv : v ∈ X then w ⟨v,hv⟩ else 0,?_,?_,?_⟩
  · intro i hi
    simpa only [dif_pos hi,stockBits] using u ⟨i,hi⟩
  · intro v hv
    simpa only [dif_pos hv,stockBits] using t ⟨v,hv⟩
  · intro i hi v hv s p
    simpa only [dif_pos hi,dif_pos hv] using r ⟨i,hi⟩ ⟨v,hv⟩ s p

/-- Unconditional finite lower and upper statements on the same two graph
families. The witness B fixes the graphs before K (the band index) and δ. -/
theorem all_bands_verified (h : ℕ) :
    ∃ B : Bank (capacity h), Plain B ∧ Heavy B ∧
      (∀ j, ((spec B).used (cmp j)).card ≤ 45) ∧
      ∀ K ≤ h, ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → Enough h K δ →
        Both B (stockBits (capacity K)) δ := by
  obtain ⟨B,l,r,m,s⟩ := fixed_bands h
  exact ⟨B,l,r,m,fun K k => (s K k).2 _ (small_charts _)⟩
end MRCN.Template
