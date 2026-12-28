import MRCN.OrderAcyclic

/-! # Fan paths in a uniform acyclic order type (Theorem 3.7, part i) -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Planar.TurnFan
open Split
variable {X : Type} (t : Turns X) (ac : t.Acyclic)

theorem sides {a b c d : X} (h : t.cross (a,b) (c,d)) :
    t.side a b c ≠ t.side a b d ∧ t.side c d a ≠ t.side c d b := by
  have h' : t.hit a b c d = true := h.2
  simp only [Turns.hit,discord,Bool.and_eq_true,bne_iff_ne] at h'
  exact h'.symm

include ac in
/-- Acyclicity excludes the other alternating four-point circuit. -/
theorem signs {a b c d : X} (h : t.cross (a,b) (c,d)) :
    t.side c d b = t.side a b c ∧ t.side a b d ≠ t.side a b c ∧
    t.side c d a ≠ t.side a b c := by
  have nd : [a,b,c,d].Nodup := h.1
  have bad := ac a b c d nd
  simp at nd
  rw [← t.cyc a c d (by simp; grind),← t.cyc b c d (by simp; grind)] at bad
  have ⟨u,v⟩ := sides t h
  have bits : ∀ p q r s : Bool, ¬ (p = !q ∧ p = r ∧ p = !s) →
      p ≠ q → r ≠ s → s = p ∧ q ≠ p ∧ r ≠ p := by decide
  exact bits _ _ _ _ bad u v

theorem flip {a b c d : X} (h : t.cross (a,b) (c,d)) : t.cross (b,a) (c,d) := by
  have nd : [a,b,c,d].Nodup := h.1
  refine ⟨?_, (t.reverse a b c d nd).trans h.2⟩
  change [b,a,c,d].Nodup
  simp at nd ⊢
  grind

def count (z d v e w : X) :=
  tick (t.cross (v,d) (z,e)) + tick (t.cross (w,e) (z,d)) +
  tick (t.cross (v,d) (w,e))

include ac in
theorem incompatible {z d v e w : X} (same : t.side v d z = t.side w e z)
    (l : t.cross (v,d) (z,e)) (r : t.cross (w,e) (z,d)) : False := by
  have nd : [v,d,z,e].Nodup := l.1
  simp at nd
  have rev := t.last_rev z d e (by simp; grind)
  have eq := (signs t ac l).1.trans (same.trans (signs t ac r).1.symm)
  grind

include ac in
theorem pair_le (z d v e w : X) :
    count t z d v e w ≤ 2 + (t.side v d z != t.side w e z).toNat := by
  have a := unit (t.cross (v,d) (z,e))
  have b := unit (t.cross (w,e) (z,d))
  have c := unit (t.cross (v,d) (w,e))
  unfold count
  by_cases h : t.side v d z = t.side w e z
  · by_cases l : t.cross (v,d) (z,e)
    · rw [no (incompatible t ac h l)]
      omega
    · rw [no l]; omega
  · rw [bne_iff_ne.mpr h,Bool.toNat_true]
    omega

include ac in
theorem within_le (z d v e : X) : count t z d v e v ≤ 1 := by
  have none : ¬ t.cross (v,d) (v,e) := fun h => (t.law.disjoint _ _ h).1 rfl
  rw [count,no none,add_zero]
  by_cases l : t.cross (v,d) (z,e)
  · have nd : [v,d,z,e].Nodup := l.1
    simp at nd
    have s := (signs t ac l).2.2
    rw [t.cyc v z e (by simp; grind),t.last_rev v e z (by simp; grind)] at s
    have same : t.side v d z = t.side v e z := by grind
    rw [no (incompatible t ac same l),add_zero]
    exact unit _
  · rw [no l,zero_add]
    exact unit _

include ac in
theorem tight {z d v e w : X} (same : t.side v d z = t.side w e z)
    (h : count t z d v e w = 2) :
    t.cross (v,d) (w,e) ∧ (t.cross (v,d) (z,e) ∨ t.cross (w,e) (z,d)) := by
  have excl := incompatible t ac same
  unfold count tick at h
  split_ifs at h <;> first | contradiction | grind

end MRCN.Planar.TurnFan
