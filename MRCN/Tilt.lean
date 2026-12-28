import MRCN.Register
set_option autoImplicit false
noncomputable section
namespace MRCN.Tilt
open Gate Cells Strip

def slope (a b : ℝ) := (1/a+1/b)/2
def bias (s x : ℝ) := s*x-1

/-- The reciprocal midpoint works for either an interior or exterior meet. -/
theorem opposite {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (e : a ≠ b) :
    (a*bias (slope a b) a)*(b*bias (slope a b) b) < 0 := by
  rw [show (a*bias (slope a b) a)*(b*bias (slope a b) b) = -(a-b)^2/4 by
    unfold bias slope;field_simp;ring]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr e))) (by norm_num)

def pm (i : Bool) : ℝ := if i then -1 else 1
def wall (Y X : Form) (s t : ℝ) (k : Bool) : Form :=
  ⟨pm k*t*Y.a+s*X.a,pm k*t*Y.b+s*X.b,pm k*t*Y.c+s*X.c-1⟩
theorem value (Y X : Form) (s t : ℝ) (k : Bool) (p : Pt) :
    (wall Y X s t k).val p = pm k*t*Y.val p + bias s (X.val p) := by
  simp [wall,Form.val,bias];ring

def Pair (a b : Pt) (f u : Bool → Form) :=
  (Column (f false) (f true) (u false) (u true) a ∧
   Column (f false) (f true) (u true) (u false) b) ∨
  (Column (f false) (f true) (u false) (u true) b ∧
   Column (f false) (f true) (u true) (u false) a)

theorem column {X Y : Form} {a : Pt} {s : ℝ} (r : ℝ) (y : Y.val a = 0)
    (k : Bool) (e : 0 < pm k * X.val a * bias s (X.val a)) :
    Large fun t => Column (wall Y X s t false) (wall Y X s t true)
      (wall X Y r t k) (wall X Y r t (!k)) a := by
  let z := bias s (X.val a)
  have u : 0 < pm k * X.val a * z := e
  obtain ⟨K,g⟩ := dominate u |z|
  refine ⟨K,fun t ht => ⟨-z,?_⟩⟩
  have w := g t ht
  have zz := sq_pos_of_ne_zero (show z ≠ 0 by intro h;unfold z at h;rw [h,mul_zero] at e;exact lt_irrefl _ e)
  have comp : pm (!k) = -pm k := by cases k <;> norm_num [pm]
  simp only [value,y,mul_zero,zero_add,comp,show bias r 0 = -1 by simp [bias]]
  change -z*z < 0 ∧ -z*z < 0 ∧ _ ∧ _
  constructor
  · nlinarith only [zz]
  constructor
  · nlinarith only [zz]
  constructor <;> linarith only [w,le_abs_self z,neg_le_abs z]

theorem pairing {X Y : Form} {a b : Pt} (s r : ℝ) (ya : Y.val a = 0) (yb : Y.val b = 0)
    (e : (X.val a*bias s (X.val a))*(X.val b*bias s (X.val b)) < 0) :
    Large fun t => Pair a b (wall Y X s t) (wall X Y r t) := by
  have go (a b : Pt) (ga : Y.val a = 0) (gb : Y.val b = 0)
      (na : X.val a*bias s (X.val a) < 0) (pb : 0 < X.val b*bias s (X.val b)) :=
    both (column (X:=X) (s:=s) r ga true (by simpa [pm] using na))
      (column (X:=X) (s:=s) r gb false (by simpa [pm] using pb))
  rcases diffSide e with i|i
  · obtain ⟨K,g⟩ := go b a yb ya i.2 i.1
    exact ⟨K,fun t h => .inl (And.symm (g t h))⟩
  · obtain ⟨K,g⟩ := go a b ya yb i.1 i.2
    exact ⟨K,fun t h => .inr (And.symm (g t h))⟩

/-- Directional sample at displacement d/t. -/
def step (p d : Pt) (t : ℝ) : Pt := (p.1+d.1/t,p.2+d.2/t)
def lin (f : Form) (d : Pt) := f.a*d.1+f.b*d.2
theorem eval (p d : Pt) (f : Form) {t : ℝ} (ht : 0 < t) :
    t*f.val (step p d t) = t*f.val p + lin f d := by
  simp only [step,Form.val,lin];field_simp;ring

def Preserves (p q : Pt) (f : Form) := ∀ s : ℝ, s*f.val p < 0 → s*f.val q < 0

theorem preserve (p d : Pt) (f : Form) : Large fun t => Preserves p (step p d t) f := by
  by_cases hz : f.val p = 0
  · exact ⟨0,fun t _ s e => by simp [hz] at e⟩
  obtain ⟨k,g⟩ := dominate (sq_pos_of_ne_zero hz) (-(f.val p * lin f d))
  refine ⟨max 0 k,fun t ht s e => ?_⟩
  obtain ⟨pt,lt⟩ := max_lt_iff.mp ht
  have z : 0 < f.val p*f.val (step p d t) := by
    apply pos_of_mul_pos_right _ pt.le
    rw [mul_left_comm,eval p d f pt]
    linarith only [g t lt]
  rcases diffSide e with e|e <;> rcases mul_pos_iff.mp z with z|z
  · linarith
  · exact mul_neg_of_pos_of_neg e.1 z.2
  · exact mul_neg_of_neg_of_pos e.1 z.2
  · linarith
end MRCN.Tilt
