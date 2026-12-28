import MRCN.Chart
import MRCN.Slice
set_option autoImplicit false
noncomputable section
namespace MRCN.Cells
open Gate Projective
variable {O I Q A : Pt} {p t : ℝ}

/-- Convert the linear homogeneous relation into the original affine
cross ratio. The only nonzero factors are W(O), p and 1-t. -/
theorem read_axis (K : Chart O I Q A) (one : K.X.val (mix O I p) = K.W.val (mix O I p))
    (hp : 0 < p) (ht : t < 1) (k : ℝ) :
    K.X.val (mix O I t) = k*K.W.val (mix O I t) ↔ k = axis 0 p 1 t := by
  rw [affine,affine,K.xo,K.wi] at one ⊢
  have a := hp.ne'
  have b := (sub_pos.mpr ht).ne'
  have w := K.wo
  simp only [axis,sub_zero]
  constructor
  · intro h
    field_simp
    apply mul_right_cancel₀ w
    linear_combination t*one - p*h
  · rintro rfl
    field_simp
    linear_combination t*(1-t)*one

def Pierced (B : Block) (l : Form) :=
  ∃ a b, OpenCell B a ∧ OpenCell B b ∧ l.val a < 0 ∧ 0 < l.val b

theorem pierce {B : Block} {l : Form} (h : Pierced B l) :
    ∃ x, OpenCell B x ∧ l.val x = 0 := by
  obtain ⟨a,b,ha,hb,u,v⟩ := h
  obtain ⟨t,ht,lt,z⟩ := zeroMix (mul_neg_of_neg_of_pos u v)
  exact ⟨_,⟨fun i => mix_neg ht lt (ha.1 i) (hb.1 i),
    fun i => mix_neg ht lt (ha.2 i) (hb.2 i)⟩,z⟩

variable {H : ℝ}
theorem axis_param (L : Axis H) {x : Pt} (h : L.line.val x = 0) :
    ∃ t, x = point L t := by
  obtain ⟨w,hw⟩ := L.off
  apply along L.distinct
  apply (mul_eq_zero.mp (show L.line.val w * det L.a L.b x = 0 from ?_)).resolve_left hw
  have ha := L.left
  have hb := L.right
  linear_combination (norm := (simp only [det,join,Form.val]; ring)) det w L.b x * ha + det L.a w x * hb + det L.a L.b w * h

/-- A directed cut used by the frame or an arc comparator. -/
def Directed (L : Axis H) (k : Form) := k.val L.a < 0 ∧ 0 < k.val L.b

theorem cut_order {L : Axis H} {k : Form} {u v : ℝ} (d : Directed L k)
    (hu : k.val (point L u) < 0) (hv : 0 < k.val (point L v)) : u < v := by
  have s := sub_pos.mpr (d.1.trans d.2)
  simp only [point,affine] at hu hv
  exact sub_pos.mp (pos_of_mul_pos_left (b:=k.val L.b-k.val L.a)
    (by linarith only [hu,hv]) s.le)

@[simp] theorem at_zero (L : Axis H) : point L 0 = L.a := by simp [point,mix]
@[simp] theorem at_one (L : Axis H) : point L 1 = L.b := by simp [point,mix]

end MRCN.Cells
