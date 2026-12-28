import MRCN.Precision
set_option autoImplicit false
noncomputable section
namespace MRCN.Height
structure Z3 where
  x : ℤ
  y : ℤ
  z : ℤ

def cross (a b : Z3) : Z3 :=
  ⟨a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x⟩

def coord (a : Z3) : Pt := ((a.x:ℝ)/a.z, (a.y:ℝ)/a.z)
def form (a : Z3) : Form := ⟨a.x,a.y,a.z⟩
def box (H : ℝ) (a : Z3) : Prop :=
  |(a.x:ℝ)| ≤ H ∧ |(a.y:ℝ)| ≤ H ∧ |(a.z:ℝ)| ≤ H
def small (H : ℝ) (x : ℝ) := ∃ a b : ℤ, b ≠ 0 ∧ |(a:ℝ)| ≤ H ∧ |(b:ℝ)| ≤ H ∧ x = a/(b:ℝ)
def vertex (H : ℝ) (a : Z3) := ∃ u v s t : ℤ, v ≠ 0 ∧ t ≠ 0 ∧
  |(u:ℝ)| ≤ H ∧ |(v:ℝ)| ≤ H ∧ |(s:ℝ)| ≤ H ∧ |(t:ℝ)| ≤ H ∧
  a = ⟨u*t,s*v,v*t⟩

/-- The same homogeneous cross product forms a join or takes a meet. -/
theorem incidence (a b : Z3) (h : (cross a b).z ≠ 0) :
    (form a).val (coord (cross a b)) = 0 ∧ (form b).val (coord (cross a b)) = 0 := by
  have hz : ((cross a b).z:ℝ) ≠ 0 := Int.cast_ne_zero.mpr h
  constructor <;> unfold Form.val coord form <;> dsimp only <;> field_simp <;>
    simp only [cross,Int.cast_sub,Int.cast_mul] <;> ring

theorem support (a b : Z3) (ha : a.z ≠ 0) (hb : b.z ≠ 0) (p : Pt) :
    (form (cross a b)).val p = (a.z:ℝ)*b.z*det (coord a) (coord b) p := by
  have hz : (a.z:ℝ) ≠ 0 := by exact_mod_cast ha
  have hw : (b.z:ℝ) ≠ 0 := by exact_mod_cast hb
  simp [form,cross,Form.val,det,join,coord]
  field_simp

variable {H : ℝ} {a b : Z3}
theorem times {u v : ℤ} (hu : |(u:ℝ)| ≤ H) (hv : |(v:ℝ)| ≤ H) :
    |((u*v:ℤ):ℝ)| ≤ H^2 := by
  rw [Int.cast_mul,abs_mul,pow_two]
  exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)

theorem vertex_box (h : vertex H a) : box (H^2) a ∧ a.z ≠ 0 := by
  obtain ⟨u,v,s,t,hv,ht,h₁,h₂,h₃,h₄,rfl⟩ := h
  exact ⟨⟨times h₁ h₄,times h₃ h₂,times h₂ h₄⟩,mul_ne_zero hv ht⟩

theorem cross_box (ha : box H a) (hb : box H b) : box (2*H^2) (cross a b) := by
  have aux {u v s t : ℤ} (h₁ : |(u:ℝ)| ≤ H) (h₂ : |(v:ℝ)| ≤ H)
      (h₃ : |(s:ℝ)| ≤ H) (h₄ : |(t:ℝ)| ≤ H) : |((u*v-s*t:ℤ):ℝ)| ≤ 2*H^2 := by
    rw [Int.cast_sub,two_mul]
    exact (abs_sub _ _).trans (add_le_add (times h₁ h₂) (times h₃ h₄))
  exact ⟨aux ha.2.1 hb.2.2 ha.2.2 hb.2.1,aux ha.2.2 hb.1 ha.1 hb.2.2,
    aux ha.1 hb.2.1 ha.2.1 hb.1⟩

/-- All finite meets of joins of four bounded rational vertices. -/
def meet (H : ℝ) (p : Pt) := ∃ a b c d, vertex H a ∧ vertex H b ∧ vertex H c ∧ vertex H d ∧
  (cross (cross a b) (cross c d)).z ≠ 0 ∧ p = coord (cross (cross a b) (cross c d))

theorem meet_box {p : Pt} (hp : meet H p) : small (8*H^8) p.1 ∧ small (8*H^8) p.2 := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hz,rfl⟩ := hp
  have g := cross_box (cross_box (vertex_box ha).1 (vertex_box hb).1)
    (cross_box (vertex_box hc).1 (vertex_box hd).1)
  rw [show 2*(2*(H^2)^2)^2 = 8*H^8 by ring] at g
  exact ⟨⟨_,_,hz,g.1,g.2.2,rfl⟩,⟨_,_,hz,g.2.1,g.2.2,rfl⟩⟩

theorem one {u : ℤ} (h : u ≠ 0) : (1:ℝ) ≤ |(u:ℝ)| := by
  exact_mod_cast Int.one_le_abs h

theorem mag {x : ℝ} (h : small H x) : |x| ≤ H := by
  obtain ⟨u,v,hv,hu,_,rfl⟩ := h
  rw [abs_div]
  exact (div_le_self (abs_nonneg _) (one hv)).trans hu

theorem apart {x y : ℝ} (hx : small H x) (hy : small H y) (hne : x ≠ y) :
    1 ≤ |x-y| *H^2 := by
  obtain ⟨u,v,hv,_,hv',rfl⟩ := hx
  obtain ⟨s,t,ht,_,ht',rfl⟩ := hy
  have hv0 : (v:ℝ) ≠ 0 := by exact_mod_cast hv
  have ht0 : (t:ℝ) ≠ 0 := by exact_mod_cast ht
  have ne : u*t-s*v ≠ 0 := by
    intro eq
    apply hne
    rw [div_eq_div_iff hv0 ht0]
    exact_mod_cast sub_eq_zero.mp eq
  refine (one ne).trans ?_
  have d : ((u*t-s*v:ℤ):ℝ) = ((u:ℝ)/v-(s:ℝ)/t)*((v*t:ℤ):ℝ) := by
    push_cast; field_simp
  rw [d,abs_mul]
  exact mul_le_mul_of_nonneg_left (times hv' ht') (abs_nonneg _)

def len (p r : Pt) := Real.sqrt ((p.1-r.1)^2 + (p.2-r.2)^2)

theorem upper {p r : Pt} (hp : meet H p) (hr : meet H r) :
    len p r ≤ 3*(8*H^8) := by
  let K := 8*H^8
  have hk : 0 ≤ K := by unfold K; positivity
  have ax : |p.1-r.1| ≤ 2*K := (abs_sub _ _).trans
    (by rw [two_mul];exact add_le_add (mag (meet_box hp).1) (mag (meet_box hr).1))
  have ay : |p.2-r.2| ≤ 2*K := (abs_sub _ _).trans
    (by rw [two_mul];exact add_le_add (mag (meet_box hp).2) (mag (meet_box hr).2))
  change len p r ≤ 3*K
  rw [len,Real.sqrt_le_iff]
  have ex := pow_le_pow_left₀ (abs_nonneg _) ax 2
  have ey := pow_le_pow_left₀ (abs_nonneg _) ay 2
  rw [sq_abs] at ex ey
  exact ⟨by positivity,by nlinarith only [ex,ey,sq_nonneg K]⟩

theorem lower {p r : Pt} (hp : meet H p) (hr : meet H r) (ne : p ≠ r) :
    1 ≤ len p r * (8*H^8)^2 := by
  have h₁ : |p.1-r.1| ≤ len p r := by
    rw [len,← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have h₂ : |p.2-r.2| ≤ len p r := by
    rw [len,← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  by_cases e : p.1 = r.1
  · exact (apart (meet_box hp).2 (meet_box hr).2 (fun t => ne (Prod.ext e t))).trans
      (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))
  · exact (apart (meet_box hp).1 (meet_box hr).1 e).trans
      (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _))

theorem span_ratio {p r u v : Pt} (hp : meet H p) (hr : meet H r) (hu : meet H u)
    (hv : meet H v) (ne : u ≠ v) : len p r / len u v < 2^11 * H^24 := by
  have lo := lower hu hv ne
  have pos := pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one lo) (sq_nonneg _)
  have hn : 0 < 8*H^8 := by
    by_contra! he
    have ez := le_antisymm he (by positivity)
    rw [ez] at lo; norm_num at lo
  rw [div_lt_iff₀ pos]
  calc
    _ ≤ 3*(8*H^8) := upper hp hr
    _ ≤ 3*(8*H^8) * (len u v * (8*H^8)^2) :=
      le_mul_of_one_le_right (by positivity) lo
    _ < 4*(8*H^8) * (len u v * (8*H^8)^2) := by gcongr; norm_num
    _ = _ := by ring
end MRCN.Height
