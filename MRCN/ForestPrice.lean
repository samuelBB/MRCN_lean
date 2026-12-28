import MRCN.ForestDecode

/-! # Charging by subtree size in Corollary C.3
Let r = 2^h, H = h+1. Bound the total light weight by C r and the
sum of assigned subtree sizes by C r H. A row of price s receives
integer core weight 32 C² r s. Neither distinct core weights nor
large minimum core weights are required by the attainment lemma. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace MRCN.Branch
open Weighted Bypass Finset
open scoped Classical
variable {J V : Type} [Fintype J] (W : J → Row V) (h C : ℕ) (bill : J → ℕ)

def tariff (j : J) := 32 * C^2 * 2^h * price h (bill j)
def reserve (h C : ℕ) : ℝ := (C:ℝ)^2 * (2^h)^2

def affordable (h C : ℕ) (δ : ℝ) :=
  0 ≤ δ ∧ δ * (32*(C:ℝ)+1)^2 * reserve h C * (h+1:ℝ)^2 ≤ 1

private theorem spend {d : Weighted.Node J V → Pt} (c : 0 < C)
    (light : Weighted.mass (rate W) ≤ C * (2:ℝ)^h)
    (load : (∑ i, price h (bill i)) ≤ C * 2^h * (h+1)) {δ : ℝ}
    (tol : affordable h C δ) :
    δ * Weighted.score (graph W) (weights W (tariff h C bill)) d ≤ reserve h C := by
  have cp : (1:ℝ) ≤ C := by exact_mod_cast c
  have a : (1:ℝ) ≤ C * (2:ℝ)^h := one_le_mul_of_one_le_of_one_le cp (Size.leaf h)
  have b : (C:ℝ) * 2^h ≤ reserve h C * (h+1:ℝ) := by
    rw [reserve,← mul_pow]
    exact (show (C:ℝ)*2^h ≤ ((C:ℝ)*2^h)^2 by nlinarith).trans
      (le_mul_of_one_le_right (sq_nonneg _) (by simp))
  have main : Weighted.mass (tariff h C bill) ≤ 32*C*reserve h C*(h+1:ℝ) := by
    have e : (∑ i, (price h (bill i):ℝ)) ≤ C * (2:ℝ)^h * (h+1:ℝ) := by exact_mod_cast load
    simp only [Weighted.mass,tariff,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_sum]
    exact (mul_le_mul_of_nonneg_left e (by positivity)).trans (by unfold reserve; apply le_of_eq; ring)
  have total : Weighted.mass (weights W (tariff h C bill)) ≤
      (32*C+1)*reserve h C*(h+1:ℝ) := by
    rw [weight_mass]
    linarith only [main,light,b]
  have score := (Weighted.bounds (weights W (tariff h C bill)) (Graph.draw (graph W) d)).2
  rw [← Weighted.asSum] at score
  have u := score.trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => Nat.cast_nonneg _) total 2)
  apply (mul_le_mul_of_nonneg_left u tol.1).trans
  have t := mul_le_mul_of_nonneg_right tol.2 (show 0 ≤ reserve h C by unfold reserve; positivity)
  linarith only [t]

theorem failed_budget (c : 0 < C)
    (light : Weighted.mass (rate W) ≤ C * (2:ℝ)^h)
    (load : (∑ i, price h (bill i)) ≤ C * 2^h * (h+1))
    (d₀ d : Weighted.Node J V → Pt)
    (att : reference W (tariff h C bill) ≤ Weighted.score (graph W) (weights W (tariff h C bill)) d₀)
    {δ : ℝ} (tol : affordable h C δ)
    (near : (1-δ)*Weighted.score (graph W) (weights W (tariff h C bill)) d₀ ≤
      Weighted.score (graph W) (weights W (tariff h C bill)) d) :
    ∃ m, 4*loss h m ≤ 2^h ∧ ∀ i, m (bill i) = false → seen W d i := by
  let m (v) := decide (∃ i, bill i = v ∧ ¬ seen W d i)
  let w := tariff h C bill
  let f := Weighted.charge W w d
  have bp : 0 < reserve h C := by unfold reserve; positivity
  have light' : Weighted.mass (rate W)^2 ≤ reserve h C := by
    rw [reserve,← mul_pow]
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ => Nat.cast_nonneg _) light 2
  have cost : (∑ i, f i) ≤ 2*reserve h C := by
    have e := spend W h C bill (d:=d₀) c light load tol
    unfold f w
    linarith only [att,near,deficit W (tariff h C bill) d,light',e]
  have mapped (v) (bad : m v = true) :
      ∃ i, some (bill i) = some v ∧ 32*reserve h C*price h v ≤ (2:ℝ)^h*f i := by
    obtain ⟨i,rfl,fail⟩ := of_decide_eq_true bad
    refine ⟨i,rfl,?_⟩
    rw [show f i = (w i:ℝ) from if_neg fail]
    simp only [w,tariff,reserve,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    apply le_of_eq
    ring
  have lim := cost_of_erasure (h:=h) (n:=h) (g:=m) (fun i => some (bill i)) f
    (charge_nn W w d) bp mapped (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right cost (by positivity))
  have est : 16 * loss h m ≤ 2^h := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos h)
    rw [show 16 * loss h m * (h+1) = 16 * (h+1) * loss h m by ring]
    exact lim
  refine ⟨m,by omega,?_⟩
  intro i hi
  by_contra fail
  exact Bool.false_ne_true (hi.symm.trans (decide_eq_true ⟨i,rfl,fail⟩))

end MRCN.Branch
