import MRCN.StockChart
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace MRCN.Template
open Slots Bypass
variable {h K b : ℕ} (B : Bank (capacity h))

def Near {X : Type} [Fintype X] (h b : ℕ) (s : (X → Pt) → ℝ) (δ : ℝ) :=
  ∃ d, Good (h:=h) d (allowanceBits h b) ∧ ∀ x, (1-δ)*s x ≤ s d

def Both (b : ℕ) (δ : ℝ) :=
  Near h b (Precision.crossings (plainGraph B)) δ ∧
  Near h b (Weighted.score (heavyGraph B) (weights B)) δ

theorem conditional_upper {p : Plan h} {g : ℕ → Bool}
    (q : Compressed B K p g) (band : K ≤ h)
    (model : SmallCharts (capacity K) b) {δ : ℝ} (nn : 0 ≤ δ)
    (lt : δ ≤ 1) (en : Enough h K δ) : Both B b δ := by
  obtain ⟨C,e,large⟩ := small_chart B q.1 model
  obtain ⟨⟨y,u,a⟩,z,v,c⟩ := expand B q e large (le_refl _)
  have bill : (K+1:ℝ)*(loss h g:ℝ) ≤ 2*2^h*h := by exact_mod_cast q.2.1
  exact ⟨⟨y,u,fun x => pay_gap band nn lt en (floor_dense B) (dense_ceiling B x) a bill⟩,
         ⟨z,v,fun x => pay_gap band nn lt en (floor_heavy B) (heavy_ceiling B x) c bill⟩⟩

/-- The only remaining upper-bound premise is a small integer realization
of a bounded number of strict point/line signs. The bank (and hence both
graphs) is fixed before the accuracy, the small-model budget or the error. -/
theorem fixed_bands (h : ℕ) :
    ∃ B : Bank (capacity h), Plain B ∧ Heavy B ∧
      (∀ j, ((spec B).used (cmp j)).card ≤ 45) ∧
      ∀ K ≤ h, (∃ p g, Compressed B K p g) ∧
        ∀ b, SmallCharts (capacity K) b → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
          Enough h K δ → Both B b δ := by
  obtain ⟨B,d,w,m,t⟩ := fixed_graphs h
  refine ⟨B,d,w,m,fun K k => ?_⟩
  obtain ⟨p,g,q⟩ := t K k
  exact ⟨⟨p,g,q⟩,fun _ model _ nn lt en => conditional_upper B q k model nn lt en⟩
end MRCN.Template
