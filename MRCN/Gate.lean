import MRCN.Geometry
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace MRCN.Gate

/-- A quadrilateral is supplied by its four actual corners. No chart,
    parallelism or orientation assumptions on the predecessor joins. -/
def Corner (f g u v : Form) (x : Pt) :=
  f.val x = 0 ∧ g.val x < 0 ∧ u.val x = 0 ∧ v.val x < 0
def Inside (f g u v : Form) (x : Pt) :=
  f.val x < 0 ∧ g.val x < 0 ∧ u.val x < 0 ∧ v.val x < 0

/-- Column of the four-cell table; the scalar permits either overall sign. -/
def Column (f g u v : Form) (a : Pt) :=
  ∃ s : ℝ, s*f.val a < 0 ∧ s*g.val a < 0 ∧ s*u.val a < 0 ∧ 0 < s*v.val a

def mix (p q : Pt) (t : ℝ) : Pt :=
  ((1-t)*p.1+t*q.1,(1-t)*p.2+t*q.2)
theorem affine (l : Form) (p q : Pt) (t : ℝ) :
    l.val (mix p q t) = (1-t)*l.val p + t*l.val q := by
  simp [mix,Form.val]; ring

theorem zeroMix {l : Form} {p q : Pt} (h : l.val p*l.val q < 0) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ l.val (mix p q t) = 0 := by
  refine ⟨l.val p/(l.val p-l.val q),?_⟩
  rw [affine]
  rcases diffSide h with g|g
  · have h₁ : 0 < l.val p-l.val q := by linarith
    refine ⟨div_pos g.1 h₁,(div_lt_one h₁).mpr (by linarith),?_⟩
    field_simp; ring
  · have h₁ : l.val p-l.val q < 0 := by linarith
    refine ⟨div_pos_of_neg_of_neg g.1 h₁,(div_lt_one_of_neg h₁).mpr (by linarith),?_⟩
    field_simp [ne_of_lt h₁]; ring

theorem weakMix {t x y : ℝ} (ha : 0 < t) (hb : t < 1) (hx : x ≤ 0) (hy : y ≤ 0)
    (hn : x < 0 ∨ y < 0) : (1-t)*x+t*y < 0 := by
  rcases hn with h|h
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (by linarith) h)
      (mul_nonpos_of_nonneg_of_nonpos ha.le hy)
  · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (by linarith) hx)
      (mul_neg_of_pos_of_neg ha h)

def wedge (f u : Form) := f.a*u.b-f.b*u.a

theorem atCorner {f u : Form} {p : Pt} (hf : f.val p = 0) (hu : u.val p = 0)
    (a b : Pt) : wedge f u * (join a b).val p = f.val a*u.val b - f.val b*u.val a := by
  simp only [Form.val,wedge,join] at *
  linear_combination (u.a*(a.1-b.1)+u.b*(a.2-b.2))*hf +
    (f.a*(b.1-a.1)+f.b*(b.2-a.2))*hu

theorem oppositeWedges {f g u : Form} {p q : Pt}
    (hf : f.val p = 0) (hg : g.val q = 0) (hu : u.val p = 0) (hv : u.val q = 0) :
    f.val q*wedge g u + g.val p*wedge f u = 0 := by
  simp only [Form.val,wedge] at *
  linear_combination (g.a*u.b-g.b*u.a)*hf + (f.a*u.b-f.b*u.a)*hg +
    (f.a*g.b-f.b*g.a)*(hu-hv)

theorem endpoint {f u : Form} {p a b : Pt} {s t : ℝ}
    (hf : f.val p = 0) (hu : u.val p = 0)
    (fa : s*f.val a < 0) (fb : t*f.val b < 0)
    (ua : s*u.val a < 0) (ub : 0 < t*u.val b) :
    wedge f u * (s*t*(join a b).val p) < 0 := by
  have eq := atCorner hf hu a b
  have h₁ := mul_neg_of_neg_of_pos fa ub
  have h₂ := mul_pos_of_neg_of_neg fb ua
  linear_combination s*t*eq + h₁ + h₂

theorem sides {f g u v : Form} {a b p q : Pt}
    (ca : Column f g u v a) (cb : Column f g v u b)
    (cp : Corner f g u v p) (cq : Corner g f u v q) :
    (join a b).val p * (join a b).val q < 0 := by
  obtain ⟨s,fa,ga,ua,_⟩ := ca
  obtain ⟨t,fb,gb,_,ub⟩ := cb
  have he := oppositeWedges cp.1 cq.1 cp.2.2.1 cq.2.2.1
  have hp := endpoint cp.1 cp.2.2.1 fa fb ua ub
  have hq := endpoint cq.1 cq.2.2.1 ga gb ua ub
  have hw : wedge f u * wedge g u < 0 := by
    have hn := nonzero_end hp
    have eg := mul_pos_of_neg_of_neg cq.2.1 cp.2.1
    have ht : f.val q*wedge g u = -(g.val p*wedge f u) := by linarith
    have hne := mul_ne_zero cp.2.1.ne hn
    apply neg_of_mul_neg_right _ eg.le
    have heq : (f.val q * g.val p) * (wedge f u * wedge g u) =
        (f.val q*wedge g u) * (g.val p*wedge f u) := by ring
    rw [heq,ht,neg_mul,← pow_two]
    exact neg_neg_of_pos (sq_pos_of_ne_zero hne)
  have hst : s*t ≠ 0 := (mul_ne_zero (nonzero_end fa) (nonzero_end fb))
  have g := mul_pos_of_neg_of_neg hp hq
  have hneg := mul_neg_of_neg_of_pos hw (sq_pos_of_ne_zero hst)
  by_contra! bad
  have imp := mul_nonpos_of_nonpos_of_nonneg hneg.le bad
  linarith only [imp,g]

/-- The join has constant, nonzero sign at the two corners of one side. -/
theorem stays {f g u v : Form} {a b p q : Pt}
    (ca : Column f g u v a) (cb : Column f g v u b)
    (cp : Corner f g u v p) (cq : Corner f g v u q) :
    0 < (join a b).val p * (join a b).val q := by
  obtain ⟨s,fa,_,ua,va⟩ := ca
  obtain ⟨t,fb,_,vb,ub⟩ := cb
  have he := oppositeWedges cp.2.2.1 cq.2.2.1 cp.1 cq.1
  have hp := endpoint cp.1 cp.2.2.1 fa fb ua ub
  have hq := endpoint cq.1 cq.2.2.1 fb fa vb va
  have h₁ : wedge u f * (s*t*(join a b).val p) > 0 := by
    rw [show wedge u f = -wedge f u by unfold wedge;ring,neg_mul]
    exact neg_pos.mpr hp
  have h₂ : wedge v f * (s*t*(join a b).val q) < 0 := by
    rw [show wedge v f = -wedge f v by unfold wedge;ring,neg_mul]
    change wedge f v * (t*s*det b a q) < 0 at hq
    rw [det_swap b a q,mul_neg,mul_neg,mul_comm t s] at hq
    exact hq
  have hw : wedge u f * wedge v f < 0 := by
    have hn : wedge u f ≠ 0 := left_ne_zero_of_mul (ne_of_gt h₁)
    have eg := mul_pos_of_neg_of_neg cq.2.2.2 cp.2.2.2
    have ht : u.val q*wedge v f = -(v.val p*wedge u f) := by linarith
    have hne := mul_ne_zero cp.2.2.2.ne hn
    apply neg_of_mul_neg_right _ eg.le
    rw [show (u.val q * v.val p) * (wedge u f * wedge v f) =
        (u.val q*wedge v f) * (v.val p*wedge u f) by ring,ht,neg_mul,← pow_two]
    exact neg_neg_of_pos (sq_pos_of_ne_zero hne)
  have hh := mul_neg_of_pos_of_neg h₁ h₂
  have hn := mul_neg_of_neg_of_pos hw (sq_pos_of_ne_zero
    (mul_ne_zero (nonzero_end fa) (nonzero_end fb)))
  by_contra! bad
  linarith only [mul_nonneg_of_nonpos_of_nonpos hn.le bad,hh]

theorem swapC {f g u v : Form} {p : Pt} (h : Corner f g u v p) : Corner u v f g p :=
  ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩
theorem swapF {f g u v : Form} {p : Pt} (h : Column f g u v p) : Column g f u v p := by
  obtain ⟨s,e,a,b,c⟩ := h
  exact ⟨s,a,e,b,c⟩

theorem boundary {f g u v : Form} {a b p q : Pt}
    (ca : Column f g u v a) (cb : Column f g v u b)
    (cp : Corner f g u v p) (cq : Corner g f u v q) (K : Form)
    (hk : 0 < K.val p*K.val q) :
    ∃ x : Pt, (join a b).val x = 0 ∧ f.val x < 0 ∧ g.val x < 0 ∧
      u.val x = 0 ∧ v.val x < 0 ∧ 0 < K.val p*K.val x := by
  obtain ⟨t,ht,ht',e⟩ := zeroMix (sides ca cb cp cq)
  refine ⟨mix p q t,e,?_,?_,?_,?_,?_⟩
  · rw [affine,cp.1,mul_zero,zero_add]; exact mul_neg_of_pos_of_neg ht cq.2.1
  · rw [affine,cq.1,mul_zero,add_zero]
    exact mul_neg_of_pos_of_neg (by linarith) cp.2.1
  · simp [affine,cp.2.2.1,cq.2.2.1]
  · rw [affine]; exact weakMix ht ht' cp.2.2.2.le cq.2.2.2.le (Or.inl cp.2.2.2)
  · rw [affine]
    linarith only [mul_pos ht hk,mul_nonneg (sub_nonneg.mpr ht'.le) (sq_nonneg (K.val p))]

theorem unique {a b x y z : Pt} {F K : Form} (hz : F.val z ≠ 0)
    (ha : F.val a = 0) (hb : F.val b = 0) (h : K.val a * K.val b < 0)
    (hx : F.val x = 0) (hy : F.val y = 0)
    (gx : K.val x = 0) (gy : K.val y = 0) : x = y := by
  have hw : wedge F K ≠ 0 := by
    intro eq
    have ne : K.val a - K.val b ≠ 0 := by rcases diffSide h with h|h <;> linarith
    have he : F.a * (K.val a-K.val b) = 0 := by
      simp only [Form.val,wedge] at *
      linear_combination K.a*(ha-hb)+(a.2-b.2)*eq
    have he' : F.b * (K.val a-K.val b) = 0 := by
      simp only [Form.val,wedge] at *
      linear_combination K.b*(ha-hb)-(a.1-b.1)*eq
    have ga := (mul_eq_zero.mp he).resolve_right ne
    have gb := (mul_eq_zero.mp he').resolve_right ne
    apply hz
    simpa [Form.val,ga,gb] using ha
  have aux (F G : Form) (hh : wedge F G ≠ 0) (u : F.val x = 0)
      (v : F.val y = 0) (p : G.val x = 0) (q : G.val y = 0) : x = y := by
    simp only [Form.val] at u v p q
    apply Prod.ext
    · apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show wedge F G * (x.1-y.1) = 0 by
        unfold wedge; linear_combination G.b*(u-v) - F.b*(p-q))).resolve_left hh
    · apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show wedge F G * (x.2-y.2) = 0 by
        unfold wedge; linear_combination F.a*(p-q) - G.a*(u-v))).resolve_left hh
  exact aux _ _ hw hx hy gx gy

/-- Lemma A.1, using the four actual corner incidences (we do not
need a separate boundedness hypothesis). The affine segments need
not meet: the conclusion concerns the full joins. -/
theorem four_cell {f g u v : Form} {a b c d r s t w : Pt}
    (hr : Corner f g u v r) (hs : Corner g f u v s)
    (ht : Corner f g v u t) (hw : Corner g f v u w)
    (ha : Column f g u v a) (hb : Column f g v u b)
    (hc : Column u v f g c) (hd : Column u v g f d) :
    ∃ x : Pt, det a b x = 0 ∧ det c d x = 0 ∧ Inside f g u v x ∧
      ∀ y : Pt, det a b y = 0 → det c d y = 0 → x = y := by
  have kr := stays hc hd (swapC hr) (swapC hs)
  have kt := stays (swapF hc) (swapF hd) (swapC ht) (swapC hw)
  have krt := sides hc hd (swapC hr) (swapC ht)
  obtain ⟨P,lp,fp,gp,up,vp,kp⟩ := boundary ha hb hr hs _ kr
  obtain ⟨Q,lq,fq,gq,vq,uq,kq⟩ := boundary hb ha ht hw _ kt
  have lq' : (join a b).val Q = 0 := by
    change det b a Q = 0 at lq
    change det a b Q = 0
    rw [det_swap,lq,neg_zero]
  have pq : (join c d).val P * (join c d).val Q < 0 := by
    by_contra! h
    linarith only [mul_nonpos_of_nonpos_of_nonneg krt.le h,mul_pos kp kq]
  obtain ⟨i,hi,hj,ki⟩ := zeroMix pq
  have li : (join a b).val (mix P Q i) = 0 := by simp [affine,lp,lq']
  refine ⟨mix P Q i,li,ki,?_,fun y h g =>
    unique (nonzero_end (sides ha hb hr hs)) lp lq' pq li h ki g⟩
  unfold Inside
  simp only [affine]
  exact ⟨weakMix hi hj fp.le fq.le (Or.inl fp), weakMix hi hj gp.le gq.le (Or.inl gp),
    weakMix hi hj up.le uq.le (Or.inr uq), weakMix hi hj vp.le vq.le (Or.inl vp)⟩

end MRCN.Gate
