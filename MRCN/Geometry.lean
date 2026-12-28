import MRCN.Base
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace MRCN

def mark (p : Prop) : ℝ := if p then 1 else 0
def cr (a b c d : Pt) := mark (Cross a b c d)

theorem mark_le (p : Prop) : mark p ≤ 1 := by unfold mark; split <;> norm_num
theorem mark_nn (p : Prop) : 0 ≤ mark p := by unfold mark; split <;> norm_num
theorem cr_swap (a b c d : Pt) : cr a b c d = cr c d a b := by
  simp [cr,Cross,and_comm]
@[simp] theorem det_self (a b : Pt) : det a b a = 0 := by
  simp [det,join,Form.val]; ring
@[simp] theorem det_self' (a b : Pt) : det a b b = 0 := by
  simp [det,join,Form.val]; ring
@[simp] theorem cr_adj (a b c : Pt) : cr a b c a = 0 := by simp [cr,mark,Cross]
@[simp] theorem cr_adj' (a b c : Pt) : cr a b c b = 0 := by simp [cr,mark,Cross]

theorem four (a b c d : Pt) :
    det a b c - det a b d + det c d a - det c d b = 0 := by
  simp [det,join,Form.val]; ring

theorem crossing_sign {a b c d : Pt} (h : Cross a b c d) :
    det a b c * det c d a < 0 := by
  have eq := four a b c d
  rcases diffSide h.1 with h₁|h₁ <;> rcases diffSide h.2 with h₂|h₂
  · linarith
  · exact mul_neg_of_pos_of_neg h₁.1 h₂.1
  · exact mul_neg_of_neg_of_pos h₁.1 h₂.1
  · linarith

theorem noDouble {a b c d : Pt} (h : Cross a b c d) : ¬Cross a d c b := by
  intro he
  have eq₁ : det a d c = -det c d a := by simp [det,join,Form.val]; ring
  have eq₂ : det a d b = -det a b d := by simp [det,join,Form.val]; ring
  have h₁ := crossing_sign h
  have h₂ := he.1
  rw [eq₁,eq₂,neg_mul_neg] at h₂
  rcases diffSide h.1 with p|p <;> rcases diffSide h₁ with q|q <;>
    rcases diffSide h₂ with r|r <;> linarith

theorem squareBound (a b c d : Pt) : cr a b c d + cr a d c b ≤ 1 := by
  by_cases h : Cross a b c d
  · simp [cr,mark,h,noDouble h]
  · simpa [cr,mark,h] using mark_le (Cross a d c b)

/-- The cap condition omitted by the old argument is used in the last equality. -/
theorem capCross {a b p z : Pt} (sep : det a b p * det a b z < 0)
    (same₁ : 0 < det p a z * det p a b) (same₂ : 0 < det p b z * det p b a) :
    Cross a b p z := by
  refine ⟨sep,?_⟩
  have sw (u v : Pt) : det p u v = -det p v u := by simp [det,join,Form.val]; ring
  rw [sw z a,sw z b,neg_mul_neg]
  rw [sw b a] at same₂
  rcases mul_pos_iff.mp same₁ with h|h <;> rcases mul_pos_iff.mp same₂ with g|g
  · linarith
  · exact mul_neg_of_pos_of_neg h.1 g.1
  · exact mul_neg_of_neg_of_pos h.1 g.1
  · linarith

/-- Polynomial selector semantics on a finite set of edge pairs. -/
theorem selectors {ι : Type} (s : Finset ι) (g h w : ι → ℝ) (K : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    K ≤ ∑ i ∈ s, w i * mark (g i < 0 ∧ h i < 0) ↔
    ∃ z : ι → ℝ, (∀ i ∈ s, z i*(z i-1) = 0 ∧ (z i = 1 → g i < 0 ∧ h i < 0)) ∧
      K ≤ ∑ i ∈ s, w i*z i := by
  constructor
  · intro ge
    refine ⟨fun i => mark (g i < 0 ∧ h i < 0), ?_, ge⟩
    intro i _
    by_cases h0 : g i < 0 ∧ h i < 0 <;> simp [mark,h0]
  · rintro ⟨z,hs,hK⟩
    refine le_trans hK (sum_le_sum ?_)
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (hw i hi)
    rcases mul_eq_zero.mp (hs i hi).1 with hh|hh
    · rw [hh]; exact mark_nn _
    · have eh := sub_eq_zero.mp hh
      simp [mark,eh,(hs i hi).2 eh]

/-- Sub-sum bound over unordered data: a single nonnegative summand is paid for. -/
theorem summand {ι : Type} {s : Finset ι} (f : ι → ℝ) (hf : ∀ a, 0 ≤ f a)
    {a : ι} (ha : a ∈ s) : f a ≤ ∑ i ∈ s, f i := single_le_sum (fun i _ => hf i) ha

theorem strict_same {a b c : ℝ} (h : a*b < 0) (g : a*c < 0) : 0 < b*c := by
  rcases diffSide h with h|h <;> rcases diffSide g with g|g
  · exact mul_pos_of_neg_of_neg h.2 g.2
  · linarith
  · linarith
  · exact mul_pos h.2 g.2

/-- Scales the support so that P is positive. -/
def oriented (a b P : Pt) : Form :=
  let f := join a b
  let d := det a b P
  ⟨d*f.a,d*f.b,d*f.c⟩

theorem oriented_value (a b P z : Pt) :
    (oriented a b P).val z = det a b P * det a b z := by
  simp [oriented, det, Form.val]; ring

theorem reader_pos {a b P z t : Pt} (hp : Cross a b P t) (hz : Cross a b z t) :
    0 < (oriented a b P).val z := by
  rw [oriented_value]
  exact strict_same ((mul_comm _ _).trans_lt hp.1) ((mul_comm _ _).trans_lt hz.1)

theorem reader_neg {a b P M z t : Pt} (hp : Cross a b P M) (hm : Cross a b M t)
    (hz : Cross a b z t) : (oriented a b P).val z < 0 := by
  rw [oriented_value]
  have hh := strict_same ((mul_comm _ _).trans_lt hm.1) ((mul_comm _ _).trans_lt hz.1)
  rcases diffSide hp.1 with h|h <;> rcases mul_pos_iff.mp hh with g|g
  · linarith
  · exact mul_neg_of_pos_of_neg h.1 g.2
  · exact mul_neg_of_neg_of_pos h.1 g.2
  · linarith
end MRCN
