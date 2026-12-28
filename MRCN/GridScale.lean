import MRCN.Generic
set_option autoImplicit false
noncomputable section
namespace MRCN.Lattice

def Integral (p : Pt) := ∃ a b : ℤ, p = ((a:ℝ),(b:ℝ))
def Box (H : ℝ) (p : Pt) := |p.1| ≤ H ∧ |p.2| ≤ H
def bump (t : ℝ) (a p : Pt) : Pt := (t*a.1+p.1,t*a.2+p.2)
def wedge (a b : Pt) := a.1*b.2-a.2*b.1

variable {H S t : ℝ} {a b c p q r : Pt}

theorem gap (ia : Integral a) (ib : Integral b) (ic : Integral c) (ne : det a b c ≠ 0) :
    1 ≤ |det a b c| := by
  obtain ⟨x,y,rfl⟩ := ia
  obtain ⟨u,v,rfl⟩ := ib
  obtain ⟨s,w,rfl⟩ := ic
  let z : ℤ := (y-v)*s+(u-x)*w+(x*v-y*u)
  have eq : det (x,y) (u,v) (s,w) = (z:ℝ) := by simp [det,join,Form.val,z]
  rw [eq] at ne ⊢
  exact Height.one (Int.cast_ne_zero.mp ne)

theorem wedge_bound (ha : Box H a) (hp : Box S p) : |wedge a p| ≤ 2*H*S := by
  have h := (abs_nonneg _).trans ha.1
  unfold wedge
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,two_mul,add_mul]
  exact add_le_add (mul_le_mul ha.1 hp.2 (abs_nonneg _) h)
    (mul_le_mul ha.2 hp.1 (abs_nonneg _) h)

theorem error (ht : 0 ≤ t) (large : S ≤ t*H) (ha : Box H a) (hb : Box H b)
    (hp : Box S p) (hq : Box S q) :
    |wedge (bump t a p) (bump t b q) - t^2*wedge a b| ≤ 6*t*H*S := by
  have e : wedge (bump t a p) (bump t b q) - t^2*wedge a b =
      t*wedge a q - t*wedge b p + wedge p q := by
    simp only [wedge,bump];ring
  have nn := (abs_nonneg _).trans hp.1
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) (wedge_bound hp hq)).trans ?_)
  rw [abs_mul,abs_mul,abs_of_nonneg ht]
  linarith only [mul_le_mul_of_nonneg_left (wedge_bound ha hq) ht,
    mul_le_mul_of_nonneg_left (wedge_bound hb hp) ht,mul_le_mul_of_nonneg_right large nn]

theorem cycle (a b c : Pt) : det a b c = wedge a b + wedge b c + wedge c a := by
  simp only [wedge,det,join,Form.val];ring

theorem sign (ht : 0 < t) (large : S ≤ t*H) (scale : 18*H*S < t)
    (ia : Integral a) (ib : Integral b) (ic : Integral c)
    (ha : Box H a) (hb : Box H b) (hc : Box H c)
    (hp : Box S p) (hq : Box S q) (hr : Box S r) :
    Graph.Same (det a b c) (det (bump t a p) (bump t b q) (bump t c r)) := by
  have w := abs_le.mp (error ht.le large ha hb hp hq)
  have y := abs_le.mp (error ht.le large hb hc hq hr)
  have z := abs_le.mp (error ht.le large hc ha hr hp)
  have bnd := mul_lt_mul_of_pos_left scale ht
  constructor
  · intro e
    have u := gap ia ib ic e.ne'
    rw [abs_of_pos e] at u
    have v := mul_le_mul_of_nonneg_left u (sq_nonneg t)
    rw [cycle] at v ⊢
    linarith only [w.1,y.1,z.1,bnd,v]
  · intro e
    have u := gap ia ib ic e.ne
    rw [abs_of_neg e] at u
    have v := mul_le_mul_of_nonneg_left u (sq_nonneg t)
    rw [cycle] at v ⊢
    linarith only [w.2,y.2,z.2,bnd,v]
end MRCN.Lattice
