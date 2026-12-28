import MRCN.Base
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace MRCN.Sample
variable {U E : Type}

/-- A strict signed comparison in four scalar slots. Slots may be shared. -/
structure Test (U : Type) where
  y : U
  a : U
  x : U
  c : U
  pos : Bool

def Test.s (p : Test U) : ℝ := if p.pos then 1 else -1
def Test.eval (p : Test U) (z : U → ℝ) := p.s*(z p.y-z p.a*z p.x-z p.c)

def rounded (D x : ℝ) : ℝ := ⌊D*x⌋

theorem err (D x : ℝ) : |rounded D x-D*x| ≤ 1 := by
  unfold rounded
  rw [abs_le]
  constructor <;> linarith [Int.floor_le (D*x),Int.lt_floor_add_one (D*x)]

theorem round_size {H D x : ℝ} (h : 1 ≤ H) (e : D = 16*H) (b : |x| ≤ H) :
    |rounded D x| ≤ 512*H^3 ∧ |rounded (D^2) x| ≤ 512*H^3 := by
  have pos : 0 ≤ D := by linarith
  have r (t : ℝ) (ht : 0 ≤ t) : |rounded t x| ≤ 1+t*H := by
    have a := abs_add_le (rounded t x-t*x) (t*x)
    rw [sub_add_cancel,abs_mul t,abs_of_nonneg ht] at a
    exact a.trans (add_le_add (err t x) (mul_le_mul_of_nonneg_left b ht))
  have g : 1 ≤ H^3 := one_le_pow₀ h
  have l : H^2 ≤ H^3 := pow_le_pow_right₀ h (by decide)
  subst D
  constructor
  · exact (r _ pos).trans (by linarith)
  · exact (r _ (sq_nonneg _)).trans (by linarith)

theorem round_gap {H D a x c y s : ℝ} (h : 1 ≤ H) (e : D = 16*H)
    (ba : |a| ≤ H) (bx : |x| ≤ H) (hs : |s| = 1) (gap : 1/2 ≤ s*(y-a*x-c)) :
    0 < s*(rounded (D^2) y-rounded D a*rounded D x-rounded (D^2) c) := by
  have d : 0 ≤ D := by linarith
  have m : |rounded D x| ≤ 1+D*H := by
    have u := abs_add_le (rounded D x-D*x) (D*x)
    rw [sub_add_cancel,abs_mul D,abs_of_nonneg d] at u
    exact u.trans (add_le_add (err D x) (mul_le_mul_of_nonneg_left bx d))
  have j : |s*((rounded D a-D*a)*rounded D x)| ≤ 1+D*H := by
    rw [abs_mul,hs,one_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_right (err D a) (abs_nonneg _)).trans (by simpa using m)
  have k : |s*((D*a)*(rounded D x-D*x))| ≤ D*H := by
    rw [abs_mul,hs,one_mul,abs_mul,abs_mul D,abs_of_nonneg d]
    simpa using mul_le_mul (mul_le_mul_of_nonneg_left ba d) (err D x)
      (abs_nonneg _) (mul_nonneg d (zero_le_one.trans h))
  have r (w) : |s*(rounded (D^2) w-D^2*w)| ≤ 1 := by rw [abs_mul,hs,one_mul];exact err _ _
  have u : 3+2*(D*H) < D^2*(1/2) := by rw [e];linarith [one_le_pow₀ h (n:=2)]
  linarith only [u,mul_le_mul_of_nonneg_left gap (sq_nonneg D),
    (abs_le.mp j).2,(abs_le.mp k).2,(abs_le.mp (r y)).1,(abs_le.mp (r c)).2]
end MRCN.Sample
