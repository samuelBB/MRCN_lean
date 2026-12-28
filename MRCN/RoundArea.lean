import MRCN.Alternating
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace MRCN.Sample
variable {H D a b : ℝ}

theorem coord_size (d : 0 ≤ D) (u : |a| ≤ H) : |rounded D a| ≤ 1+D*H := by
  have s := abs_add_le (rounded D a-D*a) (D*a)
  rw [sub_add_cancel,abs_mul D,abs_of_nonneg d] at s
  exact s.trans (add_le_add (err D a) (mul_le_mul_of_nonneg_left u d))

theorem product_err (d : 0 ≤ D) (u : |a| ≤ H) (v : |b| ≤ H) :
    |rounded D a * rounded D b - D^2*(a*b)| ≤ 1+2*D*H := by
  have f : |(rounded D a-D*a)*rounded D b| ≤ 1+D*H := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (err D a) (abs_nonneg _)).trans
      (by simpa using coord_size d v)
  have g : |D*a*(rounded D b-D*b)| ≤ D*H := by
    rw [abs_mul,abs_mul D,abs_of_nonneg d]
    simpa using mul_le_mul (mul_le_mul_of_nonneg_left u d) (err D b) (abs_nonneg _)
      (mul_nonneg d ((abs_nonneg _).trans u))
  rw [abs_le] at f g ⊢
  constructor <;> linarith only [f,g]

variable {V : Type} {z : Vars V → ℝ}
theorem round_area (h : 1 ≤ H) (d : D = 64*H) (box : ∀ u, |z u| ≤ H)
    (i j k : V) (a : 1/2 ≤ det (point z i) (point z j) (point z k)) :
    0 < det (point (rounded D ∘ z) i) (point (rounded D ∘ z) j) (point (rounded D ∘ z) k) := by
  have dp : 0 ≤ D := by linarith
  have u (x y) : D^2*wedge z x y - (2+4*D*H) ≤ wedge (rounded D ∘ z) x y := by
    have f := (abs_le.mp (product_err dp (box (.inl x)) (box (.inr y)))).1
    have g := (abs_le.mp (product_err dp (box (.inr x)) (box (.inl y)))).2
    simp only [wedge,Function.comp_apply]
    linarith only [f,g]
  have gap : 3*(2+4*D*H) < D^2*(1/2) := by
    rw [d];linarith [one_le_pow₀ (n:=2) h]
  rw [area] at a ⊢
  linarith only [u i j,u j k,u k i,gap,mul_le_mul_of_nonneg_left a (sq_nonneg D)]
end MRCN.Sample
