import MRCN.Corners
set_option autoImplicit false
noncomputable section
namespace MRCN.Cells
open Gate
variable {f u : Form} {c d e : Pt}

theorem gradient (fc : f.val c = 0) (uc : u.val c = 0) (k : Form) (p : Pt) :
    wedge f u * (k.val p - k.val c) = wedge k u * f.val p + wedge f k * u.val p := by
  simp only [Form.val,wedge] at *
  linear_combination -(k.a*u.b-k.b*u.a)*fc - (f.a*k.b-f.b*k.a)*uc

/-- In the cone at c the two coordinates relative to the incident edges
are nonnegative. Thus no affine form larger at c than at both neighbours
can take a larger value anywhere in this cone. -/
theorem cone (fc : f.val c = 0) (uc : u.val c = 0)
    (fd : f.val d < 0) (ud : u.val d = 0) (fe : f.val e = 0) (ue : u.val e < 0)
    (k : Form) (kd : k.val d ≤ k.val c) (ke : k.val e ≤ k.val c)
    (p : Pt) (fp : f.val p ≤ 0) (up : u.val p ≤ 0) : k.val p ≤ k.val c := by
  have ne : wedge f u ≠ 0 := by
    intro eq
    have h := atCorner fc uc d e
    rw [eq,zero_mul,fe,zero_mul,sub_zero] at h
    exact (mul_pos_of_neg_of_neg fd ue).ne h
  have h := gradient fc uc k p
  have hd := gradient fc uc k d
  have he := gradient fc uc k e
  rw [ud,mul_zero,add_zero] at hd
  rw [fe,mul_zero,zero_add] at he
  have eq : k.val p - k.val c =
      (f.val p/f.val d)*(k.val d-k.val c) + (u.val p/u.val e)*(k.val e-k.val c) := by
    apply mul_left_cancel₀ ne
    rw [h,mul_add,mul_left_comm (wedge f u) (_ / _),hd,
        mul_left_comm (wedge f u) (_ / _),he]
    have a := fd.ne
    have b := ue.ne
    field_simp
  apply sub_nonpos.mp
  rw [eq]
  exact add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (div_nonneg_of_nonpos fp fd.le) (sub_nonpos.mpr kd))
    (mul_nonpos_of_nonneg_of_nonpos (div_nonneg_of_nonpos up ue.le) (sub_nonpos.mpr ke))

variable (B : Block)
theorem ceiling (k : Form) :
    ∃ i j, ∀ p, Closed B p → k.val p ≤ k.val (corner B i j) := by
  obtain ⟨⟨i,j⟩,_,m⟩ := Finset.exists_max_image Finset.univ
    (fun a : Bool × Bool => k.val (corner B a.1 a.2)) Finset.univ_nonempty
  have c := corners B i j
  have d := corners B (!i) j
  have e := corners B i (!j)
  simp only [Bool.not_not] at d e
  refine ⟨i,j,fun p hp => cone c.1 c.2.2.1 d.2.1 d.2.2.1 e.1 e.2.2.2 k
    (m (!i,j) (Finset.mem_univ _)) (m (i,!j) (Finset.mem_univ _)) p (hp.1 i) (hp.2 j)⟩

theorem contain {k : Form} (h : OnNine B k) {p : Pt} (hp : Closed B p) : k.val p < 0 := by
  obtain ⟨i,j,le⟩ := ceiling B k
  exact (le p hp).trans_lt (corner_neg B i j h)

def scale (s : ℝ) (k : Form) : Form := ⟨s*k.a,s*k.b,s*k.c⟩
theorem scaled (s : ℝ) (k : Form) (p : Pt) : (scale s k).val p = s*k.val p := by
  simp [scale,Form.val]; ring

def Above (k : Form) := ∀ i j, 0 < k.val (B.q i j)
theorem contain_pos {k : Form} (h : Above B k) {p : Pt} (hp : Closed B p) :
    0 < k.val p := by
  have e : OnNine B (scale (-1) k) := fun i j => by simpa [scaled] using h i j
  simpa [scaled] using contain B e hp

/-- This is the only property of containment used by a consumer gate. -/
def Port (f g u v : Form) := ∃ s : ℝ, ∀ i j,
    s*f.val (B.q i j) < 0 ∧ s*g.val (B.q i j) < 0 ∧
    s*u.val (B.q i j) < 0 ∧ 0 < s*v.val (B.q i j)

theorem transfer {f g u v : Form} (h : Port B f g u v) {p : Pt} (hp : Closed B p) :
    Column f g u v p := by
  obtain ⟨s,h⟩ := h
  have neg (k : Form) (a : ∀ i j, s*k.val (B.q i j) < 0) : s*k.val p < 0 := by
    rw [← scaled]
    exact contain B (fun i j => by rw [scaled];exact a i j) hp
  refine ⟨s,neg f (fun i j => (h i j).1),neg g (fun i j => (h i j).2.1),
    neg u (fun i j => (h i j).2.2.1),?_⟩
  rw [← scaled]
  exact contain_pos B (fun i j => by rw [scaled];exact (h i j).2.2.2) hp

end MRCN.Cells
