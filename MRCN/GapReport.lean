import MRCN.ChainBuild
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace MRCN.Split.Chain
open Finset Band
open scoped Classical
variable {V I : Type} (G : I → Pair V)

def ratio (k : ℕ) : ℝ := 1 - 1 / (49 * (k:ℝ) * k)

theorem strict_report {k m x B : ℕ} (hk : 1 ≤ k) (hm : 40*k ≤ m)
    (capX : 2*x ≤ (24*k*m)*(24*k*m))
    (high : B + 6*m*m ≤ x) {z : ℝ} (a : ratio k * x ≤ z) : (B:ℝ) < z := by
  have h : 0 < k := hk
  have g : 0 < m := by omega
  have e : x < 6*m*m*(49*k*k) := by
    have u : 0 < k*k*m*m := by positivity
    linarith only [capX,u]
  have u : (x:ℝ) / (49*k*k) < 6*m*m := by
    rw [div_lt_iff₀ (by positivity)]
    exact_mod_cast e
  have w : (B:ℝ) + 6*m*m ≤ x := by exact_mod_cast high
  rw [ratio,sub_mul,one_mul,div_mul_eq_mul_div,one_mul] at a
  linarith only [a,w,u]

def threshold (k m f v : ℕ) := cutoff (width k m) f (v + (f-m))

/-- Source and output use the same offset, visible from edge counts.
The reported score is a real number; no integrality is required. -/
theorem transfer {k m f u v c y x : ℕ}
    (hk : 1 ≤ k) (hm : 40*k ≤ m) (hf : f ≤ 4*m) (gap : k*v + m ≤ k*u)
    (shift : y = c + (f-m))
    (lo : 3*(choose2 (width k m) + width k m*y) + 2 ≤ 3*x + 10*width k m)
    (hi : x ≤ cutoff (width k m) f y)
    (capX : 2*x ≤ (24*k*m)*(24*k*m)) :
    let B := threshold k m f v
    (u ≤ c → B + 6*m*m ≤ x) ∧ (c ≤ v → x ≤ B) ∧
    ∀ z : ℝ, ratio k * x ≤ z → z ≤ x →
       (u ≤ c → (B:ℝ) < z) ∧ (c ≤ v → z ≤ B) := by
  have yesCase (a : u ≤ c) : threshold k m f v + 6*m*m ≤ x := by
    apply margin hk hm hf _ lo
    rw [shift,mul_add,mul_add]
    have := Nat.mul_le_mul_left k a
    omega
  have noCase (a : c ≤ v) : x ≤ threshold k m f v := by
    apply hi.trans
    have p := Nat.mul_le_mul_left (width k m) (Nat.add_le_add_right a (f-m))
    unfold threshold cutoff
    rw [shift]
    omega
  refine ⟨yesCase,noCase,fun z a b => ⟨fun p => strict_report hk hm capX (yesCase p) a,?_⟩⟩
  exact fun d => b.trans (Nat.cast_le.mpr (noCase d))

theorem opt_cap [Fintype V] [Fintype I] (M : Model V) {n : ℕ}
    (h : Fintype.card I ≤ n) : 2*opt M G ≤ n*n := by
  obtain ⟨T,t,e⟩ := attained M G
  rw [← e]
  exact (Nat.mul_le_mul_left 2 (cap G (M.laws T t))).trans (pair_bound h)
end MRCN.Split.Chain
