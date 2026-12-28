import MRCN.OrderAcyclic
import MRCN.Proper

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace MRCN.Split

def signBit (x : ℝ) := decide (0 < x)

theorem bit_neg {x : ℝ} (hx : x ≠ 0) : signBit (-x) = !signBit x := by
  rcases lt_or_gt_of_ne hx with l|l <;> simp [signBit,l,l.not_gt]

theorem bit_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (signBit x == signBit y) = signBit (x*y) := by
  rcases lt_or_gt_of_ne hx with l|l <;> rcases lt_or_gt_of_ne hy with m|m <;>
    simp [signBit,l,m,l.not_gt,m.not_gt,mul_pos_iff]

theorem bit_opp {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (signBit x != signBit y) = true ↔ x*y < 0 := by
  rcases lt_or_gt_of_ne hx with l|l <;> rcases lt_or_gt_of_ne hy with m|m <;>
    simp [signBit,l,m,l.not_gt,m.not_gt,mul_neg_iff]

private theorem bit_varied {x y z : ℝ} (hx : x ≠ 0) (h : x+y+z = 0) :
    varied (signBit x) (signBit y) (signBit z) := by
  by_contra! bad
  unfold varied signBit at bad
  push Not at bad
  simp only [decide_eq_decide] at bad
  rcases lt_or_gt_of_ne hx with l|l <;> grind

private theorem grassmann_det (p q a b c : Pt) :
    det a b p * det p q c + det b c p * det p q a + det c a p * det p q b = 0 := by
  simp only [det,join,Form.val]
  ring

namespace Turns
variable {X : Type} {d : X → Pt}

/-- The determinant signs of a general position realization on the same labels. -/
def Realizes (t : Turns X) (y : X → Pt) := Graph.gp y ∧
  ∀ a b c, [a,b,c].Nodup → t.side a b c = signBit (det (y a) (y b) (y c))

def euclidean (g : Graph.gp d) : Turns X where
  side a b c := signBit (det (d a) (d b) (d c))
  rev a b c nd := by
    simp at nd
    rw [det_swap (d b) (d a),bit_neg (g.2 a b c nd.1.1 nd.2 nd.1.2)]
  cyc a b c _ := by rw [← det_rotate]
  gp p q a b c nd := by
    simp at nd
    have n (i j k : X) (h : [i,j,k].Nodup) : det (d i) (d j) (d k) ≠ 0 := by
      simp at h
      exact g.2 i j k h.1.1 h.2 h.1.2
    rw [bit_mul (n a b p (by simp; grind)) (n p q c (by simp; grind)),
        bit_mul (n b c p (by simp; grind)) (n p q a (by simp; grind)),
        bit_mul (n c a p (by simp; grind)) (n p q b (by simp; grind))]
    exact bit_varied (mul_ne_zero (n a b p (by simp; grind)) (n p q c (by simp; grind)))
      (grassmann_det _ _ _ _ _)

theorem euclidean_acyclic (g : Graph.gp d) : (euclidean g).Acyclic := by
  intro a b c e nd h
  simp at nd
  have nz := g.2 a b c (by grind) (by grind) (by grind)
  have z : det (d a) (d b) (d c) - det (d a) (d b) (d e) +
      det (d a) (d c) (d e) - det (d b) (d c) (d e) = 0 := by
    simp only [det,join,Form.val]; ring
  simp only [euclidean,signBit] at h
  have nz' := g.2 a b e (by grind) (by grind) (by grind)
  by_cases k : 0 < det (d a) (d b) (d c) <;> simp [k] at h <;> linarith

theorem of_gp (g : Graph.gp d) : (euclidean g).Realizes d := ⟨g,fun _ _ _ _ => rfl⟩

theorem Realizes.cross_iff {t : Turns X} (h : t.Realizes d) (a b c e : X) :
    t.cross (a,b) (c,e) ↔ Cross (d a) (d b) (d c) (d e) := by
  by_cases nd : [a,b,c,e].Nodup
  · have n := nd
    simp at nd
    change [a,b,c,e].Nodup ∧ t.hit a b c e = true ↔ _
    rw [and_iff_right n,hit,discord,Bool.and_eq_true,
      h.2 c e a (by simp; grind),h.2 c e b (by simp; grind),
      h.2 a b c (by simp; grind),h.2 a b e (by simp; grind),
      bit_opp (h.1.2 c e a (by grind) (by grind) (by grind))
        (h.1.2 c e b (by grind) (by grind) (by grind)),
      bit_opp (h.1.2 a b c (by grind) (by grind) (by grind))
        (h.1.2 a b e (by grind) (by grind) (by grind))]
    exact and_comm
  · change [a,b,c,e].Nodup ∧ _ ↔ _
    constructor
    · exact fun h' => (nd h'.1).elim
    · intro cr
      exfalso
      apply nd
      simp
      exact ⟨⟨by rintro rfl; exact (mul_self_nonneg _).not_gt cr.2, by rintro rfl; simp [Cross] at cr,
        by rintro rfl; simp [Cross] at cr⟩,
        ⟨by rintro rfl; simp [Cross] at cr, by rintro rfl; simp [Cross] at cr⟩,
        by rintro rfl; exact (mul_self_nonneg _).not_gt cr.1⟩
end Turns
end MRCN.Split
