import MRCN.Compact
set_option autoImplicit false
noncomputable section
namespace MRCN.Weighted
open Bypass Record Finset
open scoped Classical
variable {I V : Type} [Fintype I] (D : Source.Raw I V)

def table (i : I) : Row V := ⟨0,fun _ => (0,0),fun _ => (0,0),D.used i,D.pos i⟩
def risk (h : ℕ) : ℝ := 10^10*((2:ℝ)^h)^2
def unitFee (h : ℕ) := 32*10^10*(2:ℕ)^h
def load (h : ℕ) : Option ℕ → ℕ
  | none => 2^h
  | some v => price h v
def fee (h : ℕ) (i : I) := unitFee h * load h (D.owner i)

theorem price_cap (h v : ℕ) : price h v ≤ 2^h := by
  induction h generalizing v with
  | zero => simp [price]
  | succ n ih =>
    rw [price]
    split_ifs
    · exact le_rfl
    · exact (ih _).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    · exact (ih _).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

theorem load_info (h : ℕ) (o : Option ℕ) :
    0 < load h o ∧ load h o ≤ 2^h ∧ (load h o:ℝ) ≤ Size.cost h o := by
  cases o
  · simp only [load,Size.cost,Nat.cast_pow,Nat.cast_ofNat]
    exact ⟨by positivity,le_rfl,le_mul_of_one_le_right (by positivity) (by simp)⟩
  · exact ⟨Bypass.positive,price_cap _ _,le_rfl⟩

omit [Fintype I] in
theorem fees (h : ℕ) (i : I) : 0 < fee D h i ∧ fee D h i ≤ 32*10^10*(2^h)^2 := by
  obtain ⟨a,b,_⟩ := load_info h (D.owner i)
  unfold fee unitFee
  exact ⟨by positivity,by rw [sq,← mul_assoc];exact Nat.mul_le_mul_left _ b⟩

theorem total_fees {h : ℕ} (e : Size.Loads D.owner h) :
    mass (fee D h) ≤ 10^14*((2:ℝ)^h)^2*(h+1:ℝ) := by
  simp only [mass,fee,Nat.cast_mul,← mul_sum]
  have u := (sum_le_sum (s:=univ) fun i _ =>
    (load_info h (D.owner i)).2.2).trans (Size.mass_cost D.owner h e)
  apply (mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) (unitFee h))).trans
  simp only [unitFee,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [show 0 ≤ ((2:ℝ)^h)^2*(h+1:ℝ) by positivity]

theorem gamma : readers (table D) ≤ Source.total D :=
  sum_le_sum fun i _ => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)

theorem light_cap [Fintype V] {h : ℕ} (sz : Source.LinearSize D h) :
    mass (rate (table D)) ≤ 10^5*(2:ℝ)^h := by
  rw [light_mass]
  linarith only [(gamma D).trans sz.signs,sz.upper,Size.leaf h]

theorem residual_cap [Fintype V] {h : ℕ} (sz : Source.LinearSize D h) :
    mass (rate (table D))^2 ≤ risk h := by
  have u := pow_le_pow_left₀ (show 0 ≤ mass (rate (table D)) by
    unfold mass;exact sum_nonneg fun i _ => Nat.cast_nonneg _) (light_cap D sz) 2
  rw [mul_pow,← pow_mul] at u
  exact u
end MRCN.Weighted
