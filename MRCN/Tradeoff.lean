import MRCN.BandBudget
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace MRCN.Template
open Slots Bypass Record Lattice

variable {X : Type} [Fintype X] {h K : ℕ}
def close (s : (X → Pt) → ℝ) (d : X → Pt) (δ : ℝ) :=
  ∀ x, (1-δ)*s x ≤ s d

def Trade (s : (X → Pt) → ℝ) (h : ℕ) :=
  ∀ k : ℕ, 1 ≤ k → k ≤ h+1 →
    (∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 / (10^30 * scaleCost h k) →
      ∀ d, close s d δ → ∀ b, Grid d b → 2^(2^k/4) < 22+48*b) ∧
    ∃ d, Generic d ∧ (∀ i, Integral (d i)) ∧
      Grid d (allowance (Fintype.card X) k) ∧ close s d (errorAt h k)

theorem trade {s : (X → Pt) → ℝ} (n : 2^h ≤ Fintype.card X)
    (lo : ∃ d₀, ∀ j ≤ h, ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → Band.Tolerance h j δ →
      ∀ d, (1-δ)*s d₀ ≤ s d → ∀ b, Grid d b → 2^(2^j/2) < 22+48*b)
    (hi : ∀ j ≤ h, Near h (stockBits (capacity j)) s (errorAt h (j+1))) :
    Trade s h := by
  obtain ⟨x,l⟩ := lo
  rintro (_|j) a c
  · omega
  have t : j ≤ h := Nat.le_of_succ_le_succ c
  constructor
  · intro δ nn b d g u w
    have one : (1:ℝ) ≤ 10^30 * scaleCost h (j+1) := by
      unfold scaleCost
      push_cast
      exact one_le_mul_of_one_le_of_one_le (by norm_num)
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ (by norm_num))) (by simp))
          (by simp))
    have q := (le_div_iff₀ (zero_lt_one.trans_le one)).mp b
    have le : δ ≤ 1 := (le_mul_of_one_le_right nn one).trans q
    have e : Band.Tolerance h j δ := by
      unfold scaleCost at q
      push_cast at q
      unfold Band.Tolerance
      linarith only [q]
    rw [pow_succ,show 2^j*2/4 = 2^j/2 by omega]
    exact l j t δ nn le e d (g x) u w
  · obtain ⟨d,⟨gd,id',b⟩,r⟩ := hi j t
    refine ⟨d,gd,id',fun i => ?_,r⟩
    have m := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (final_bits (K:=j) n)
    have lift {x : ℝ} {a b : ℝ} (p : a ≤ b) (q : Height.small a x) : Height.small b x := by
      obtain ⟨u,v,e,f,g,w⟩ := q
      exact ⟨u,v,e,f.trans p,g.trans p,w⟩
    exact ⟨lift m (b i).1,lift m (b i).2⟩

/-- Both accuracy regimes for each k, with explicit constants and the actual
order of each graph in the logarithmic term. -/
theorem intermediate (h : ℕ) :
    ∃ B : Bank (capacity h), Plain B ∧ Heavy B ∧
      Trade (Precision.crossings (plainGraph B)) h ∧
      Trade (Weighted.score (heavyGraph B) (weights B)) h := by
  obtain ⟨B,a,b,_,g⟩ := fixed_graphs h
  obtain ⟨n,m⟩ := readers_lower B
  have hi (j) (k : j ≤ h) : Both B (stockBits (capacity j)) (errorAt h (j+1)) := by
    obtain ⟨p,r,q⟩ := g j k
    exact upper_at B q k
  refine ⟨B,a,b,trade n ?_ (fun j k => (hi j k).1),trade m ?_ (fun j k => (hi j k).2)⟩
  · obtain ⟨x,_,_,l⟩ := a.2.2.2
    exact ⟨x,l⟩
  · obtain ⟨x,_,_,l⟩ := b.2.2.2.2.2
    exact ⟨x,l⟩
end MRCN.Template
