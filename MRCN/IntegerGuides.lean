import MRCN.ExpansionBase
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace MRCN.Expansion.Chart
open Lattice Strip
variable {I V : Type} [Fintype I] {H : ℕ} (C : Chart I V H)
variable {x y u v : ℝ}

theorem preserve (i : I) (w : V) (hx : small H x) (hy : small H y) :
    if C.res i w < 0 then det (C.left i x) (C.right i y) (C.witness w) < 0
    else 0 < det (C.left i x) (C.right i y) (C.witness w) := by
  have eq : det (C.left i x) (C.right i y) (C.witness w) =
      T H*(2*S H*C.res i w+x+y) + (y-x-2*J H i)*(C.w w).1 := by
    simp only [left,right,witness,res,det,join,Form.val];ring
  obtain ⟨a,b,c,d,_⟩ := C.powers
  obtain ⟨xl,xr⟩ := hx
  obtain ⟨yl,yr⟩ := hy
  have m : |y-x-2*J H i| ≤ 66*(H:ℝ)^3 := by
    rw [abs_le]
    have z := abs_le.mp (C.jitter i)
    constructor <;> linarith
  have smallerr : |(y-x-2*J H i)*(C.w w).1| < T H := by
    rw [abs_mul]
    apply lt_of_le_of_lt (mul_le_mul m (C.bw w).1 (abs_nonneg _) (by positivity))
    unfold T;linarith
  rw [eq]
  obtain ⟨lo,hi⟩ := abs_lt.mp smallerr
  split
  · rename_i e
    have g := (C.integral_res i w).gap e.ne
    rw [abs_of_neg e] at g
    have h : 2*S H*C.res i w+x+y ≤ -1 := by
      unfold S
      linarith only [a,xr,yr,mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α:=ℝ) H)]
    linarith only [hi,mul_le_mul_of_nonneg_left h C.ht.le]
  · rename_i e
    have h : 1 ≤ 2*S H*C.res i w+x+y := by
      have nn : 0 ≤ C.res i w := le_of_not_gt e
      unfold S
      linarith only [xl,yl,mul_nonneg (Nat.cast_nonneg (α:=ℝ) H) nn]
    linarith only [lo,mul_le_mul_of_nonneg_left h C.ht.le]

theorem far {i j : I} (ne : i ≠ j) :
    20*(H:ℝ)^2 < |T H*(S H*C.a j-S H*C.a i)+(J H j-J H i)| := by
  obtain ⟨a,b,c,d,_⟩ := C.powers
  rw [← mul_sub]
  by_cases e : C.a j = C.a i
  · have z : 1 ≤ |(tag j:ℝ)-tag i| :=
      ((zn _).sub (zn _)).gap (sub_ne_zero.mpr (fun h => ne (tags (Nat.cast_injective h).symm)))
    rw [e,sub_self,mul_zero,mul_zero,zero_add,J,J,← mul_sub,abs_mul,
        abs_of_nonneg (show (0:ℝ) ≤ 32*(H:ℝ)^2 by positivity)]
    linarith only [mul_le_mul_of_nonneg_left z (sq_nonneg (H:ℝ)),a,b]
  · have gap := ((C.za j).sub (C.za i)).gap (sub_ne_zero.mpr e)
    have q : 1 ≤ |S H*(C.a j-C.a i)| := by
      rw [abs_mul,S,abs_of_nonneg (by positivity : (0:ℝ) ≤ 8*H)]
      linarith only [a,mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg (α:=ℝ) H)]
    have r : T H ≤ |T H*(S H*(C.a j-C.a i))| := by
      rw [abs_mul,abs_of_pos C.ht];exact le_mul_of_one_le_right C.ht.le q
    have t := abs_sub (J H j) (J H i)
    have w := abs_sub (T H*(S H*(C.a j-C.a i))+(J H j-J H i)) (J H j-J H i)
    rw [add_sub_cancel_right] at w
    have y : 20*(H:ℝ)^2 + 64*(H:ℝ)^3 < T H := by unfold T;linarith
    linarith only [y,w,t,C.jitter i,C.jitter j,r]

theorem cross {i j : I} (ne : i ≠ j)
    (hx : small H x) (hy : small H y) (hu : small H u) (hv : small H v) :
    Cross (C.left i x) (C.right i y) (C.left j u) (C.right j v) := by
  apply (cross_iff C.ht (by constructor <;> rfl) (by constructor <;> rfl)).mpr
  simp only [left,right]
  have b : |S H*C.b j-S H*C.b i| ≤ 16*(H:ℝ)^2 := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (by unfold S;positivity : 0 ≤ S H)]
    have z := (abs_sub _ _).trans (add_le_add (C.bb j) (C.bb i))
    unfold S
    linarith only [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) H)]
  obtain ⟨p,q,_⟩ := C.powers
  have f := C.far ne
  rw [lt_abs] at f
  rw [abs_le] at b
  rcases f with f|f
  · exact mul_neg_of_neg_of_pos (by linarith only [f,b,hx.2,hu.1,p,q])
      (by linarith only [f,b,hy.1,hv.2,p,q])
  · exact mul_neg_of_pos_of_neg (by linarith only [f,b,hx.1,hu.2,p,q])
      (by linarith only [f,b,hy.2,hv.1,p,q])
end MRCN.Expansion.Chart
