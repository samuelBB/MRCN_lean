import MRCN.PlanarTransversal

/-! # Source edges in a saturated pair of abstract fans (Theorem 3.9) -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Planar.TurnFan
open Split
variable {X : Type} (t : Turns X) (ac : t.Acyclic)

private theorem bool_eq {a b c : Bool} (h : a = c ↔ b = c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

include ac in
/-- All terminals of the opposite fan are on a fixed side of every
oriented terminal leg. The reference edge can be a dummy center leg. -/
theorem opposite_side {z d v u e b f : X}
    (zd : t.cross (z,d) (u,e)) (vd : t.cross (v,d) (u,e))
    (uf : t.cross (v,d) (u,f)) (bf : t.cross (v,d) (b,f)) :
    t.side v d b = !t.side u e z := by
  have a := (signs t ac zd).2.2
  have same := (signs t ac zd).1.symm.trans (signs t ac vd).1
  have g := (signs t ac uf).2.1
  have h := (signs t ac bf).2.1
  cases c : t.side u e z <;> grind

variable {n : ℕ} {I : Type}

include ac in
/-- Mixed hits at leg i can only come from a later source terminal j.
The order works simultaneously for every possible opposite terminal. -/
theorem mixed_order {z u e : X} {d v : Fin n → X} {b f : I → X} {c : Bool}
    (same : ∀ i, t.side (v i) (d i) z = c)
    (sat : ∀ i j, i ≠ j → count t z (d i) (v i) (d j) (v j) = 2)
    (centers : ∀ i, t.cross (z,d i) (u,e))
    (terminals : ∀ i, t.cross (v i,d i) (u,e))
    (opp : ∀ i k, t.cross (v i,d i) (u,f k) ∧ t.cross (v i,d i) (b k,f k)) :
    ∃ π : Equiv.Perm (Fin n), ∀ i j k,
      t.cross (v i,d i) (v j,b k) → (π i).val < (π j).val := by
  have tt (i j) (ne : i ≠ j) :=
    (tight t ac ((same i).trans (same j).symm) (sat i j ne)).1
  have inj : Function.Injective d := by
    intro i j h
    by_contra ne
    exact (t.law.disjoint _ _ (tt i j ne)).2.2.2 h
  obtain ⟨π,ord⟩ := transversal t ac inj centers (!t.side u e z)
  refine ⟨π,fun i j k hit => ?_⟩
  have ne : i ≠ j := fun h => (t.law.disjoint _ _ hit).1 (congrArg v h)
  have h := bool_eq (terminal_side t ac (same i) (same j) (sat i j ne))
  have nd : [z,d i,u,e].Nodup := (centers i).1
  have nd' : [z,d j,u,e].Nodup := (centers j).1
  have diff := inj.ne ne
  simp at nd nd'
  have rev := t.last_rev z (d i) (d j) (by simp; grind)
  have side := opposite_side t ac (centers i) (terminals i) (opp i k).1 (opp i k).2
  have sep := (sides t hit).1
  apply (ord i j ne).mpr
  rw [h,side,rev] at sep
  cases s : t.side u e z <;> grind

include ac in
/-- If the two terminal legs at the endpoints of a source cross,
their interiors lie on the same side of that source. -/
theorem interiors_same {a b d e : X} (h : t.cross (a,d) (b,e)) :
    t.side a b d = t.side a b e := by
  have nd : [a,d,b,e].Nodup := h.1
  simp at nd
  have sep := (signs t ac h).2.2
  rw [t.cyc a b e (by simp; grind),t.last_rev a b d (by simp; grind)] at sep
  grind

/-- Two legs crossing the same source and sharing an endpoint propagate
the sign to their other endpoints. -/
theorem propagate {a b z d e : X} (l : t.cross (a,b) (z,d)) (r : t.cross (a,b) (z,e)) :
    t.side a b d = t.side a b e := by
  have h := (sides t l).1
  have k := (sides t r).1
  cases s : t.side a b z <;> grind

include ac in
/-- In the inversion case the source (a,b) hits the two terminal legs
at (p,q). Only the four indicated center hits are needed. -/
theorem exclude_inversion {a b p q z u d e f g : X}
    (term : t.cross (a,d) (b,e))
    (zd : t.cross (a,b) (z,d)) (zf : t.cross (a,b) (z,f))
    (ue : t.cross (a,b) (u,e)) (ug : t.cross (a,b) (u,g))
    (pf : t.cross (a,b) (p,f)) (qg : t.cross (a,b) (q,g)) :
    ¬ t.cross (a,b) (p,q) := by
  have eq := (propagate t zd zf).symm.trans ((interiors_same t ac term).trans (propagate t ue ug))
  have left := (sides t pf).1
  have right := (sides t qg).1
  intro h
  have sep := (sides t h).1
  cases s : t.side a b f <;> grind

end MRCN.Planar.TurnFan
