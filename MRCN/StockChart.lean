import MRCN.ReferenceGap
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace MRCN.Template
open Slots Bypass Finset Lattice
variable {h K b : ℕ} (B : Bank (capacity h))

/-- Geometric input, independent of the graph height. Zeros impose no condition.
The functions outside F and X can be set to arbitrary values. -/
def SmallCharts (n b : ℕ) :=
  ∀ (F : Finset Form) (X : Finset Pt), F.card ≤ 37+17*n → X.card ≤ 78+38*n →
  ∀ P M : Pt, (∀ f ∈ F, 0 < f.val P ∧ f.val M < 0) →
  ∃ (a c : Form → ℝ) (w : Pt → Pt),
    (∀ f ∈ F, Expansion.Z (a f) ∧ Expansion.Z (c f) ∧ |a f| ≤ 2^b ∧ |c f| ≤ 2^b) ∧
    (∀ v ∈ X, Integral (w v) ∧ Box (2^b) (w v)) ∧
    ∀ f ∈ F, ∀ v ∈ X, ∀ s, Record.Strict s (f.val v) →
      Record.Strict s ((w v).2 - a f*(w v).1 - c f)

def allowanceBits (h b : ℕ) := max b (54+3*h)

theorem small_chart {p : Plan h} (stocked : Stock B p (capacity K))
    (model : SmallCharts (capacity K) b) :
    ∃ C : Model h (2^(allowanceBits h b)), CopiesSigns B p C ∧ USize B ≤ 2^(allowanceBits h b) := by
  classical
  obtain ⟨F,X,lo,hi,fs,xs⟩ := stocked
  let G := univ.image (normal B p)
  have count : G.card ≤ 37+17*capacity K := by
    have t : G ⊆ F.image (orient B.P) := by
      intro f m
      obtain ⟨i,_,rfl⟩ := mem_image.mp m
      exact mem_image_of_mem _ (fs i)
    exact (card_le_card t).trans (card_image_le.trans lo)
  have poles : ∀ f ∈ G, 0 < f.val B.P ∧ f.val B.M < 0 := by
    intro f m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact poles_fixed B p i
  obtain ⟨a,c,w,hf,hw,ht⟩ := model G X count hi B.P B.M poles
  have incl (i) : normal B p i ∈ G := mem_image_of_mem _ (mem_univ _)
  let H := 2^(allowanceBits h b)
  have large : (2:ℕ)^(54+3*h) ≤ H := Nat.pow_le_pow_right (by decide) (le_max_right _ _)
  have ge : 4 ≤ H := le_trans (show 2^2 ≤ (2:ℕ)^(54+3*h) from
    Nat.pow_le_pow_right (by decide) (by omega)) large
  have bound : (2:ℝ)^b ≤ (H:ℝ) := by
    exact_mod_cast (show (2:ℕ)^b ≤ H from Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have rows : Fintype.card (Line h) ≤ H := by
    have e : Fintype.card (Line h) ≤ 10000*2^h := by
      exact_mod_cast (Slots.small (original B)).upper
    apply e.trans
    apply le_trans _ large
    rw [pow_add]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by decide) (by omega))
  let C : Model h H := ⟨ge,rows,w ∘ withPoles B p,a ∘ normal B p,c ∘ normal B p,
    fun v => (hw _ (xs v)).1,fun i => (hf _ (incl i)).1,fun i => (hf _ (incl i)).2.1,
    fun v => ⟨(hw _ (xs v)).2.1.trans bound,(hw _ (xs v)).2.2.trans bound⟩,
    fun i => (hf _ (incl i)).2.2.1.trans bound,fun i => (hf _ (incl i)).2.2.2.trans bound⟩
  exact ⟨C,fun i v => ht _ (incl i) _ (xs v),(sizes B).1.2.trans large⟩
end MRCN.Template
