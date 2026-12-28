import MRCN.PathParity
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace MRCN.Split.Turns
variable {X : Type} (t : Turns X)

theorem last_rev (a b c : X) (h : [a,b,c].Nodup) :
    t.side a c b = !t.side a b c := by
  simp at h
  rw [t.cyc b a c (by simp; grind),t.rev _ _ _ (by simp; grind)]

/-- At an extreme point the other points lie in one linear radial order. -/
theorem radial {a b c p : X} (ex : t.extreme p) (nd : [p,a,b,c].Nodup)
    (same : t.side p a b = t.side p b c) : t.side p a c = t.side p a b := by
  have h := ex _ _ _ nd
  simp at nd
  unfold inside at h
  rw [t.cyc p a b (by simp; grind),t.cyc p b c (by simp; grind),
      t.cyc p c a (by simp; grind),t.last_rev p a c (by simp; grind)] at h
  unfold three at h
  grind

/-- A chord between extreme points spans its entire cut on disjoint edges. -/
theorem chord {a b c d : X} (ea : t.extreme a) (eb : t.extreme b)
    (nd : [a,b,c,d].Nodup) (opp : t.side a b c ≠ t.side a b d) :
    t.cross (a,b) (c,d) := by
  refine ⟨nd,?_⟩
  have u := ea b c d nd
  simp at nd
  have v := eb a c d (by simp; grind)
  unfold inside at u v
  rw [t.cyc a b c (by simp; grind), t.cyc a d b (by simp; grind),
    t.last_rev a b d (by simp; grind)] at u
  rw [t.last_rev a b c (by simp; grind),
    t.cyc b d a (by simp; grind),t.cyc a b d (by simp; grind)] at v
  change t.hit a b c d = true
  simp only [hit,discord]
  have bits : ∀ x y r s : Bool, x ≠ y → three x r (!y) = false →
      three (!x) s y = false → discord r s x y = true := by decide
  exact bits _ _ _ _ opp u v

/-- z and w are opposite readers, assigned respectively to p and q.
A point b on the far cap is a common radial separator at both ports. -/
theorem adjacent_ports {p q z w b : X} (ep : t.extreme p) (eq : t.extreme q)
    (nd : [p,q,z,w,b].Nodup)
    (same : t.side p q z = t.side p q w)
    (nearZ : t.side p b z ≠ t.side p q z) (nearW : t.side p b w = t.side p q z)
    (farZ : t.side q b z ≠ t.side p q z) (farW : t.side q b w = t.side p q z) :
    t.cross (z,p) (w,q) := by
  simp at nd
  have h1 := t.radial (a := z) (b := b) (c := w) ep (by simp; grind)
    (by rw [t.last_rev p b z (by simp; grind)]; grind)
  have h2 := t.radial (a := z) (b := b) (c := w) eq (by simp; grind)
    (by rw [t.last_rev q b z (by simp; grind)]; grind)
  rw [t.last_rev p b z (by simp; grind)] at h1
  rw [t.last_rev q b z (by simp; grind)] at h2
  refine ⟨by change [z,p,w,q].Nodup; simp; grind,?_⟩
  change discord (t.side w q z) (t.side w q p) (t.side z p w) (t.side z p q) = true
  rw [t.cyc z w q (by simp; grind),t.cyc q z w (by simp; grind),
    t.cyc p w q (by simp; grind), t.last_rev p q w (by simp; grind),
    t.rev p z w (by simp; grind),t.cyc q z p (by simp; grind),
    t.cyc p q z (by simp; grind)]
  unfold discord
  grind

end MRCN.Split.Turns
