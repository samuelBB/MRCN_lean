import MRCN.CapExpansion
import MRCN.SeparationScore

set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace MRCN.Example.Witness
open Split

@[simp] theorem block_cap (i a u) : block (cap i a u) = port i a := rfl
@[simp] theorem block_apex (z) : block (apex z) = reader z := rfl
@[simp] theorem separated (i a z) : port i a ≠ reader z := by
  have := port_lt i a
  intro h
  rw [h] at this
  simp [reader] at this

theorem convex (i a u) : orders.turns.extreme (cap i a u) := by
  apply orders.hull
  intro x
  exact if_pos (port_lt i a)

theorem shared : CapSigns orders.turns where
  hull := convex
  readers i u v z hz := by
    change side _ _ _ = _
    rw [away (by simp) (by simp) (by simp)]
    simp only [block_cap,block_apex,diameter,Table.extends_rows z i hz]
  left i u v x ne := by
    have nd : [cap i true x, cap i true u, cap i false v].Nodup := by
      simp [Ne.symm ne]
    rw [orders.turns.cyc _ _ _ nd]
    change side _ _ _ = _
    rw [first (by simp) (by simp [Ne.symm ne]) (by simp)]
    change decide (71 - siteRank x < 71 - siteRank u) = _
    have := site_bound x
    have := site_bound u
    exact decide_eq_decide.mpr (by omega)
  right i u v y _ := by
    change side _ _ _ = _
    rw [twin (by simp) (by simp)]
    rfl
  across i j ne u v := by
    refine ⟨decide (j < i),?_⟩
    intro a x
    change side _ _ _ = _
    rw [away (by simp) (by simp [ne]) (by simp [ne])]
    exact alternate i j ne a
  supports i a z _ := by
    change side _ _ _ = _
    rw [first (by simp) (by simp) (by simp)]
    cases a <;> rfl

theorem score_lower : 807660041 ≤ Split.score (Graph.ends fixed 0 1) orders.turns.cross :=
  shared.lower

theorem gap (d : Node → Pt) : Graph.properCount fixed 0 1 d + 104 ≤
    (Split.score (Graph.ends fixed 0 1) orders.turns.cross : ℝ) :=
  shared.gap d

end MRCN.Example.Witness
