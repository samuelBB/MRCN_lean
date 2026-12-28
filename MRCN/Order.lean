import MRCN.Sizing
set_option autoImplicit false
noncomputable section
namespace MRCN.Size
open Bypass Graph Finset Real
variable {I V : Type} [Fintype I] {W : I → Row V} {owner : I → Option ℕ} {h : ℕ}
theorem width_sum (c : Counts W owner h) :
    2^h * √((2:ℝ)^h) ≤ ∑ i, q (W i).k ∧
    (∑ i, q (W i).k) ≤ 20000000*2^h * √((2:ℝ)^h) := by
  have t : 1 ≤ √((2:ℝ)^h) := le_sqrt_of_sq_le (by simpa using leaf h)
  constructor
  · have e (i : I) : √((2:ℝ)^h) ≤ q (W i).k :=
      ((sqrt_le_sqrt (request_low c (owner i))).trans
        (widths (c.widths i)).2.1).trans (by unfold q;linarith)
    have d := sum_le_sum (s:=univ) fun i _ => e i
    rw [sum_const,card_univ,nsmul_eq_mul] at d
    exact (mul_le_mul_of_nonneg_right c.rows (sqrt_nonneg _)).trans d
  · have d := sum_le_sum (s:=univ) fun i _ => width_upper c i
    simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at d
    have u := mul_le_mul_of_nonneg_left (root_cost_sum owner h c.loads)
      (show (0:ℝ) ≤ 100000*√((2:ℝ)^h) by positivity)
    have f := c.hi
    unfold readers at f
    linarith only [d,u,f,c.upper,le_mul_of_one_le_right (by positivity : (0:ℝ)≤2^h) t,leaf h]

theorem width_sq (c : Counts W owner h) (i : I) :
    (q (W i).k)^2 ≤ 192*((W i).R.card:ℝ)^2+27+30000000000*2^h*cost h (owner i) := by
  have nn := zero_le_one.trans (base h (owner i))
  have aux (x y z : ℝ) : (x+y+z)^2 ≤ 3*x^2+3*y^2+3*z^2 := by
    linarith only [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]
  apply (pow_le_pow_left₀ (qpos _).le (width_upper c i) 2).trans
  apply (aux _ _ _).trans
  rw [mul_pow (100000*_),mul_pow (100000:ℝ),sq_sqrt nn,sq_sqrt (by positivity)]
  exact le_of_eq (by ring)

theorem energy_upper (c : Counts W owner h) :
    energy W ≤ 10^13 * ((2:ℝ)^h)^2 * (h+1:ℝ) := by
  have d := sum_le_sum (s:=univ) fun i _ => width_sq c i
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at d
  have r := (squares (fun i => ((W i).R.card:ℝ)) (fun _ => Nat.cast_nonneg _)).trans
    (pow_le_pow_left₀ (readers_nn W) c.hi 2)
  have e := mul_le_mul_of_nonneg_left (mass_cost owner h c.loads)
    (show (0:ℝ) ≤ 30000000000*2^h by positivity)
  have p := mul_le_mul_of_nonneg_left (leaf h) (show (0:ℝ) ≤ 2^h by positivity)
  unfold energy
  linarith only [d,r,e,c.upper,p,sq_nonneg ((2:ℝ)^h),
    mul_nonneg (sq_nonneg ((2:ℝ)^h)) (Nat.cast_nonneg (α:=ℝ) h)]

theorem threshold_upper (c : Counts W owner h) :
    target W ≤ 10^27 * ((2:ℝ)^h)^4 * (h+1:ℝ)^2 := by
  apply (target_bound W (fun i => (widths (c.widths i)).1)).trans
  have nn : 0 ≤ energy W := sum_nonneg fun _ _ => sq_nonneg _
  have g := pow_le_pow_left₀ nn (energy_upper c) 2
  linarith only [g,sq_nonneg (energy W)]

variable [Fintype V]
theorem order_band (c : Counts W owner h) (cv : (Fintype.card V:ℝ) ≤ 10000*2^h) :
    ((2:ℝ)^h)^3 ≤ (Fintype.card (Vertex W):ℝ)^2 ∧
    (Fintype.card (Vertex W):ℝ)^2 ≤ 10^16 * ((2:ℝ)^h)^3 := by
  have eq : (Fintype.card (Vertex W):ℝ) = Fintype.card V + 2*∑ i, q (W i).k := by
    rw [vertex_size]
    simp [q,← mul_sum]
  have t : 1 ≤ √((2:ℝ)^h) := le_sqrt_of_sq_le (by simpa using leaf h)
  have u := le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ 2^h) t
  have a := width_sum c
  have lo : 2^h * √((2:ℝ)^h) ≤ (Fintype.card (Vertex W):ℝ) := by
    linarith only [eq,a.1,u,leaf h,Nat.cast_nonneg (α:=ℝ) (Fintype.card V)]
  have hi : (Fintype.card (Vertex W):ℝ) ≤ 10^8*2^h * √((2:ℝ)^h) := by
    linarith only [eq,a.2,u,cv,leaf h]
  have l := pow_le_pow_left₀ (by positivity) lo 2
  have g := pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2
  rw [mul_pow,sq_sqrt (by positivity)] at l g
  constructor <;> linarith only [l,g]
end MRCN.Size
