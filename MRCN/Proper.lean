import MRCN.Reduction
import MRCN.Gate
set_option autoImplicit false
noncomputable section
namespace MRCN.Graph
open Gate

/-- Two open segments meet and their direction vectors are independent. -/
def Proper (a b c d : Pt) : Prop :=
  ∃ t s : ℝ, 0 < t ∧ t < 1 ∧ 0 < s ∧ s < 1 ∧ mix a b t = mix c d s ∧
    (b.1-a.1)*(d.2-c.2) - (b.2-a.2)*(d.1-c.1) ≠ 0

theorem on_line (a b : Pt) (t : ℝ) : (join a b).val (mix a b t) = 0 := by
  simp [mix,join,Form.val]; ring

theorem straddle {a b c d : Pt} {t : ℝ} (ht : 0 < t) (hs : t < 1)
    (e : (join a b).val (mix c d t) = 0) (ne : det a b d - det a b c ≠ 0) :
    det a b c * det a b d < 0 := by
  rw [affine] at e
  change (1-t)*det a b c + t*det a b d = 0 at e
  have w : det a b c * det a b d = -(t*(1-t)*(det a b d - det a b c)^2) := by
    linear_combination ((1-t)*det a b d+t*det a b c)*e
  rw [w]
  exact neg_neg_of_pos (mul_pos (mul_pos ht (sub_pos.mpr hs)) (sq_pos_of_ne_zero ne))

theorem proper_iff (a b c d : Pt) : Proper a b c d ↔ Cross a b c d := by
  have e : det a b d - det a b c = (b.1-a.1)*(d.2-c.2) - (b.2-a.2)*(d.1-c.1) := by
    simp [det,join,Form.val]; ring
  have e' : det c d b - det c d a = -(det a b d - det a b c) := by
    simp [det,join,Form.val]; ring
  unfold Proper
  rw [← e]
  constructor
  · rintro ⟨t,s,ha,hb,hc,hd,h,ne⟩
    exact ⟨straddle hc hd (by rw [← h];exact on_line a b t) ne,
           straddle ha hb (by rw [h];exact on_line c d s) (by rw [e']; exact neg_ne_zero.mpr ne)⟩
  · rintro ⟨h,g⟩
    obtain ⟨s,hc,hd,ls⟩ := zeroMix (l:=join a b) (p:=c) (q:=d) h
    obtain ⟨t,ha,hb,lt⟩ := zeroMix (l:=join c d) (p:=a) (q:=b) g
    have l : (join a b).val a = 0 := by simp [join,Form.val]; ring
    have r : (join a b).val b = 0 := by simp [join,Form.val]; ring
    refine ⟨t,s,ha,hb,hc,hd,?_,?_⟩
    · exact unique (F:=join a b) (K:=join c d) (z:=c) (nonzero_end h)
        l r g (on_line a b t) ls lt (on_line c d s)
    · rcases diffSide h with h|h <;> linarith

variable {I V : Type} [Fintype I] [Fintype V] (W : I → Row V) (p m : V)
def properCount (d : Vertex W → Pt) :=
  (∑ i, ∑ j, mark (Proper (d (ends W p m i).1) (d (ends W p m i).2)
                            (d (ends W p m j).1) (d (ends W p m j).2))) / 2

omit [Fintype V] in
theorem counted (d : Vertex W → Pt) : properCount W p m d = count W p m d := by
  simp only [properCount, proper_iff]
  rfl

/-- Geometric equivalence with a simple edge list and actual open segments.
The label set V already includes the two global poles. -/
theorem encoding [Nonempty I] (valid : ∀ i, Valid (W i) p m)
    (hq : ∀ i, ((W i).k:ℝ) = 2*readers W + 1) :
    Simple (ends W p m) ∧
    ((∃ z, Realizes W z) ↔ ∃ d : Vertex W → Pt, gp d ∧ target W ≤ properCount W p m d) := by
  simp only [counted]
  exact reduction W p m valid hq
end MRCN.Graph
