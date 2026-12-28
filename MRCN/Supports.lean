import MRCN.Envelopes
import MRCN.Containment
set_option autoImplicit false
noncomputable section
namespace MRCN.Cells
open Gate Height

/-- Scaling and orientation of a decoded support do not matter. -/
def Backed (H : ℝ) (F : Form) :=
  ∃ a b, vertex H a ∧ vertex H b ∧ ∀ p : Pt, (form (cross a b)).val p = 0 ↔ F.val p = 0

def Small (H : ℝ) (p : Pt) := ∃ a, vertex H a ∧ p = coord a

variable {H : ℝ} {F K : Form} {p q w : Pt}

theorem backing {a b : Pt} (ha : Small H a) (hb : Small H b)
    (hf : ∀ p, det a b p = 0 ↔ F.val p = 0) : Backed H F := by
  obtain ⟨x,hx,rfl⟩ := ha
  obtain ⟨y,hy,rfl⟩ := hb
  have tx := (vertex_box hx).2
  have ty := (vertex_box hy).2
  refine ⟨x,y,hx,hy,fun p => ?_⟩
  rw [support x y tx ty,← hf p,mul_eq_zero]
  exact or_iff_right (mul_ne_zero (Int.cast_ne_zero.mpr tx) (Int.cast_ne_zero.mpr ty))

theorem at_meet {L M : Z3}
    (hp : (form L).val p = 0) (kp : (form M).val p = 0)
    (hq : (form L).val q = 0) (kq : (form M).val q ≠ 0) (hw : (form L).val w ≠ 0) :
    (cross L M).z ≠ 0 ∧ p = coord (cross L M) := by
  have ne : wedge (form L) (form M) ≠ 0 := by
    intro e
    have eq := atCorner hp kp q w
    rw [e,zero_mul,hq,zero_mul,zero_sub] at eq
    exact (mul_ne_zero hw kq) (neg_eq_zero.mp eq.symm)
  have hz : (cross L M).z ≠ 0 := by
    have h : ((cross L M).z:ℝ) = wedge (form L) (form M) := by
      simp [wedge,form,cross]
    exact Int.cast_ne_zero.mp (h.trans_ne ne)
  obtain ⟨hl,hm⟩ := incidence L M hz
  refine ⟨hz,Prod.ext ?_ ?_⟩
  · apply sub_eq_zero.mp
    refine (mul_eq_zero.mp (show wedge (form L) (form M) * (p.1-(coord (cross L M)).1) = 0 from ?_)).resolve_left ne
    simp only [wedge,Form.val] at *
    linear_combination (form M).b*(hp-hl)-(form L).b*(kp-hm)
  · apply sub_eq_zero.mp
    refine (mul_eq_zero.mp (show wedge (form L) (form M) * (p.2-(coord (cross L M)).2) = 0 from ?_)).resolve_left ne
    simp only [wedge,Form.val] at *
    linear_combination (form L).a*(kp-hm)-(form M).a*(hp-hl)

theorem backed_meet (f : Backed H F) (k : Backed H K)
    (hp : F.val p = 0) (kp : K.val p = 0) (hq : F.val q = 0)
    (kq : K.val q ≠ 0) (hw : F.val w ≠ 0) : meet H p := by
  obtain ⟨a,b,ha,hb,fl⟩ := f
  obtain ⟨c,d,hc,hd,kl⟩ := k
  exact ⟨a,b,c,d,ha,hb,hc,hd,at_meet ((fl p).mpr hp) ((kl p).mpr kp) ((fl q).mpr hq)
    (mt (kl q).mp kq) (mt (fl w).mp hw)⟩

abbrev Side := Bool ⊕ Bool
def side (B : Block) : Side → Form := Sum.elim B.f B.u
def Supported (H : ℝ) (B : Block) := ∀ j, Backed H (side B j)

theorem closed_iff {B : Block} : Closed B p ↔ ∀ j, (side B j).val p ≤ 0 := by
  constructor
  · rintro h (i|j)
    · exact h.1 i
    · exact h.2 j
  · exact fun h => ⟨fun i => h (.inl i),fun j => h (.inr j)⟩

theorem interior {B : Block} (e : OpenCell B p) (j : Side) : (side B j).val p < 0 := by
  cases j with
  | inl i => exact e.1 i
  | inr i => exact e.2 i

/-- The basis points themselves may be auxiliary or irrational. -/
structure Axis (H : ℝ) where
  a : Pt
  b : Pt
  line : Form
  support : Backed H line
  off : ∃ w, line.val w ≠ 0
  left : line.val a = 0
  right : line.val b = 0
  distinct : a ≠ b

def point (A : Axis H) (t : ℝ) := mix A.a A.b t
theorem on_axis (A : Axis H) (t : ℝ) : A.line.val (point A t) = 0 := by
  simp [point,affine,A.left,A.right]
theorem length_pos (A : Axis H) : 0 < len A.b A.a := by
  rw [len,Real.sqrt_pos]
  by_cases e : A.b.1 = A.a.1
  · have g := sub_ne_zero.mpr (show A.b.2 ≠ A.a.2 from fun r => A.distinct (Prod.ext e r).symm)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero g)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr e)) (sq_nonneg _)

end MRCN.Cells
