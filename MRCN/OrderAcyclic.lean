import MRCN.RadialOrder
import MRCN.ExtremeChord

set_option autoImplicit false
set_option maxHeartbeats 800000
namespace MRCN.Split
namespace Turns
variable {X : Type} (t : Turns X)

/-- Alternating signed minors of a four-element support cannot all have
the same sign. As with Turns, repeated arguments are outside the sign domain. -/
def Acyclic : Prop := ∀ a b c d, [a,b,c,d].Nodup →
  ¬ (t.side a b c = !t.side a b d ∧ t.side a b c = t.side a c d ∧
      t.side a b c = !t.side b c d)

theorem all_inside {a b c d : X} (nd : [a,b,c,d].Nodup)
    (bad : t.side a b c = !t.side a b d ∧ t.side a b c = t.side a c d ∧
      t.side a b c = !t.side b c d) :
    t.inside a b c d = true ∧ t.inside b c d a = true ∧
      t.inside c d a b = true ∧ t.inside d a b c = true := by
  simp at nd
  unfold inside
  rw [t.cyc a b c (by simp; grind), t.cyc a c d (by simp; grind),
    t.cyc a d b (by simp; grind), t.last_rev a b d (by simp; grind),
    t.cyc b c d (by simp; grind), t.cyc b d a (by simp; grind),
    t.cyc a b d (by simp; grind), t.last_rev a b c (by simp; grind),
    t.cyc c d a (by simp; grind), t.cyc a c d (by simp; grind),
    t.last_rev b c d (by simp; grind), t.rev a c d (by simp; grind)]
  unfold three
  grind

end Turns

namespace Radial
variable {X : Type} (r : Radial X) {p : X} (h : ∀ x, r.dir p x = true)
include h

private theorem higher {a b c d : X} (nd : [p,a,b,c,d].Nodup)
    (inside : r.turns.inside a b c d = true) :
    r.key p a < r.key p b ∨ r.key p a < r.key p c ∨ r.key p a < r.key p d := by
  by_contra! bad
  simp at nd
  have turn (x : X) (ne : p ≠ x) (ax : a ≠ x) (le : r.key p x ≤ r.key p a) :
      r.turns.side a p x = true := by
    rw [r.turns.rev p a x (by simp; grind),r.positive h]
    simp [not_lt.mpr le]
  have g := r.turns.gp a p b c d (by simp; grind)
  rw [turn b (by grind) (by grind) bad.1, turn c (by grind) (by grind) bad.2.1,
    turn d (by grind) (by grind) bad.2.2] at g
  simp only [Turns.inside,three,Bool.and_eq_true,beq_iff_eq] at inside
  simp [varied,inside.1,inside.2] at g

theorem acyclic : r.turns.Acyclic := by
  intro a b c d nd bad
  obtain ⟨ha,hb,hc,hd⟩ := r.turns.all_inside nd bad
  simp at nd
  have outside {x y z w : X} (n : [x,y,z,w].Nodup) (i : r.turns.inside x y z w = true) :
      p ≠ x := by
    rintro rfl
    rw [r.hull h y z w n] at i
    contradiction
  have pa := outside (by simp; grind) ha
  have pb := outside (by simp; grind) hb
  have pc := outside (by simp; grind) hc
  have pd := outside (by simp; grind) hd
  have aa := r.higher h (by simp; grind) ha
  have bb := r.higher h (by simp; grind) hb
  have cc := r.higher h (by simp; grind) hc
  have dd := r.higher h (by simp; grind) hd
  omega

end Radial
end MRCN.Split
