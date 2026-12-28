import MRCN.DrawingBits
set_option autoImplicit false
noncomputable section
namespace MRCN.Size
open Bypass Finset
open scoped Classical
variable {I V : Type} [Fintype I] (owner : I → Option ℕ) (h : ℕ)

def cost (h : ℕ) : Option ℕ → ℝ
  | none => 2^h * (h+1:ℝ)
  | some v => price h v

structure Loads (owner : I → Option ℕ) (h : ℕ) : Prop where
  legal : ∀ i v, owner i = some v → v ≤ last h
  shared : (univ.filter (fun i => owner i = none)).card ≤ 37
  localRows : ∀ v, (univ.filter (fun i => owner i = some v)).card ≤ 18

theorem by_owner (a : Loads owner h) (g : Option ℕ → ℝ) (nn : ∀ j, 0 ≤ g j) :
    (∑ i, g (owner i)) ≤ 37*g none + 18*∑ j ∈ range (last h+1), g (some j) := by
  let s := (range (last h+1)).image (some : ℕ → Option ℕ)
  have mem : ∀ i ∈ univ, owner i ∈ insert none s := by
    intro i _
    cases e : owner i with
    | none => exact mem_insert_self _ _
    | some v => exact mem_insert_of_mem (mem_image_of_mem _ (mem_range.mpr
        (Nat.lt_succ_of_le (a.legal i v e))))
  let ct := fun j => ((univ.filter fun i => owner i = j).card:ℝ)
  have eq (j : Option ℕ) : (∑ i ∈ univ.filter (fun i => owner i = j), g (owner i)) =
      ct j*g j := by
    rw [sum_congr (g:=fun _ => g j) rfl (fun i hi => congrArg g (mem_filter.mp hi).2)]
    simp [ct]
  rw [← sum_fiberwise_of_maps_to mem, sum_insert (by simp [s])]
  simp only [eq]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (nn _)) ?_
  · unfold ct;exact_mod_cast a.shared
  · unfold s
    rw [sum_image (fun _ _ _ _ e => Option.some.inj e),mul_sum]
    exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_right
      (show ct (some v) ≤ 18 by unfold ct;exact_mod_cast a.localRows v) (nn _)

theorem levels (h : ℕ) : (h:ℝ)+1 ≤ 2^h := by
  exact_mod_cast (show h+1 ≤ (2:ℕ)^h from Nat.lt_two_pow_self)

theorem leaf (h : ℕ) : (1:ℝ) ≤ 2^h := one_le_pow₀ (by norm_num)

theorem base (h : ℕ) (i : Option ℕ) : 1 ≤ cost h i := by
  cases i with
  | none => exact one_le_mul_of_one_le_of_one_le (leaf h) (by simp)
  | some v => rw [cost];exact_mod_cast (show 1 ≤ price h v from positive)

theorem mass_cost (a : Loads owner h) :
    (∑ i, cost h (owner i)) ≤ 73*2^h*(h+1:ℝ) := by
  have eq : (∑ j ∈ range (last h+1), cost h (some j)) = 2*2^h*(h+1:ℝ) := by
    have e := (sum_charge h (fun _ s => s)).trans (mass h)
    simp only [cost]
    exact_mod_cast e
  have b := by_owner owner h a (cost h) (fun j => zero_le_one.trans (base _ _))
  rw [eq,cost] at b
  linarith only [b]

theorem root_cost_sum (a : Loads owner h) :
    (∑ i, Real.sqrt (cost h (owner i))) ≤ 181*2^h := by
  have b := by_owner owner h a (fun i => Real.sqrt (cost h i)) (fun _ => Real.sqrt_nonneg _)
  simp only [cost,sqrt_price] at b
  have c : Real.sqrt (2^h*(h+1:ℝ)) ≤ 2^h := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by rw [sq];exact mul_le_mul_of_nonneg_left (levels h) (by positivity)⟩
  simp only [cost]
  linarith only [b,c,linear_sqrt h]

variable (W : I → Row V)
def energy := ∑ i, q (W i).k ^ 2
theorem squares (f : I → ℝ) (nn : ∀ i, 0 ≤ f i) :
    (∑ i, (f i)^2) ≤ (∑ i, f i)^2 := by
  rw [sq, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (summand f nn (mem_univ _)) (nn _)

theorem target_bound (big : ∀ i, 8*((W i).R.card:ℝ) ≤ q (W i).k) :
    target W ≤ 4 * (energy W)^2 := by
  have qt (i) : 2 ≤ q (W i).k := by unfold q;linarith [Nat.cast_nonneg (α:=ℝ) (W i).k]
  have rd (i) : ((W i).R.card:ℝ) ≤ (q (W i).k)^2 := by
    nlinarith [qt i,big i]
  have self (i) : withinMax (W i) + ownMax (W i) ≤ 2*((q (W i).k)^2)^2 := by
    have t := qt i
    have u := big i
    have h₁ : q (W i).k * (q (W i).k - 1)/2 ≤ (q (W i).k)^2/2 := by linarith
    have h₂ := pow_le_pow_left₀ (div_nonneg (mul_nonneg (qpos _).le (by linarith)) (by norm_num)) h₁ 2
    unfold withinMax ownMax
    linarith only [h₂,mul_le_mul_of_nonneg_right u (sq_nonneg (q (W i).k)),
      mul_le_mul_of_nonneg_right (show q (W i).k ≤ q (W i).k ^2 by nlinarith) (sq_nonneg (q (W i).k)),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) (W i).R.card) (qpos (W i).k).le,
      mul_le_mul_of_nonneg_right (show 1 ≤ q (W i).k ^2 by nlinarith) (sq_nonneg (q (W i).k))]
  have pair (i j) : (if i = j then 0 else betweenMax (W i) (W j)) ≤
      3*(q (W i).k)^2*(q (W j).k)^2 := by
    split
    · positivity
    · unfold betweenMax
      linarith only [mul_le_mul_of_nonneg_right (rd i) (sq_nonneg (q (W j).k)),
        mul_le_mul_of_nonneg_right (rd j) (sq_nonneg (q (W i).k))]
  have u := sum_le_sum (s:=univ) fun i _ => self i
  have v := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => pair i j
  rw [← mul_sum] at u
  simp only [← mul_sum,← sum_mul] at v
  have t := squares (fun i => q (W i).k ^ 2) (fun i => sq_nonneg _)
  unfold target energy
  linarith only [u,v,t,sq_nonneg (∑ i, q (W i).k^2)]
end MRCN.Size
