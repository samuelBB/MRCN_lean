import MRCN.ClosedIncidence

/-! # Deleting one specified projective line
The parallel through p with direction d is the projective join of p and d.
Its unique point at infinity is d. Different directions force the meet
to stay in the original affine complement.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk
variable {Q L : Type} [TopologicalSpace Q] [TopologicalSpace L] {H : Set Q}

structure Horizon (H : Set Q) (L : Type) [TopologicalSpace L] where
  P : ClosedPlane Q L
  index : L
  marked : P.line index = H

namespace Horizon
variable (A : Horizon H L)

def through (d : ↥H) (p : ↥Hᶜ) : L :=
  A.P.join ⟨(d.val,p.val),fun e => p.property ((show d.val = p.val from e) ▸ d.property)⟩

theorem through_spec (d : ↥H) (p : ↥Hᶜ) :
    d.val ∈ A.P.line (A.through d p) ∧ p.val ∈ A.P.line (A.through d p) :=
  A.P.joined _

theorem only_ideal (d : ↥H) (p : ↥Hᶜ) {a : Q} (m : a ∈ A.P.line (A.through d p))
    (h : a ∈ H) : a = d.val := by
  have ne : A.through d p ≠ A.index := by
    intro e
    have hp := (A.through_spec d p).2
    rw [e,A.marked] at hp
    exact p.property hp
  exact (A.P.meet_unique _ _ ne).unique ⟨m,by rwa [A.marked]⟩
    ⟨(A.through_spec d p).1,by rw [A.marked]; exact d.property⟩

theorem through_eq (d : ↥H) (p : ↥Hᶜ) {l : L} (a : d.val ∈ A.P.line l)
    (b : p.val ∈ A.P.line l) : A.through d p = l :=
  (A.P.join_unique d.val p.val (fun e => p.property (e ▸ d.property))).unique
    (A.through_spec d p) ⟨a,b⟩

def fiber (d : ↥H) (p : ↥Hᶜ) : Set (↥Hᶜ) := {x | x.val ∈ A.P.line (A.through d p)}

theorem different {d e : ↥H} (ne : d ≠ e) (p q : ↥Hᶜ) :
    A.through d p ≠ A.through e q := by
  intro eq
  apply ne
  exact Subtype.ext (A.only_ideal e q (by rw [← eq]; exact (A.through_spec d p).1) d.property)

/-- Puncturing the join at d and restricting it to the affine complement
give homeomorphic subspaces, by the identity on the underlying points. -/
def axis (d : ↥H) (p : ↥Hᶜ) : ℝ ≃ₜ (A.fiber d p) :=
  (A.P.chart _ _ (A.through_spec d p).1).trans {
    toFun := fun a => ⟨⟨a.val,fun h => a.property.2
      (A.only_ideal d p a.property.1 h)⟩,a.property.1⟩
    invFun := fun a => ⟨a.val.val,a.property,fun h => a.val.property
      ((show a.val.val = d.val from h).symm ▸ d.property)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

def pair {d e : ↥H} (ne : d ≠ e) (x : ↥Hᶜ × ↥Hᶜ) : Distinct L :=
  ⟨(A.through d x.1,A.through e x.2),A.different ne _ _⟩

def intersection {d e : ↥H} (ne : d ≠ e) (x : ↥Hᶜ × ↥Hᶜ) : ↥Hᶜ :=
  ⟨A.P.meet (A.pair ne x),by
    intro h
    obtain ⟨l,r⟩ := A.P.met (A.pair ne x)
    exact ne (Subtype.ext ((A.only_ideal d x.1 l h).symm.trans (A.only_ideal e x.2 r h)))⟩

variable [CompactSpace Q] [CompactSpace L]

omit [CompactSpace Q] in
theorem continuous_through (d : ↥H) : Continuous (A.through d) :=
  A.P.continuous_join.comp (by fun_prop)

theorem continuous_intersection {d e : ↥H} (ne : d ≠ e) : Continuous (A.intersection ne) := by
  have c : Continuous (A.pair ne) :=
    (((A.continuous_through d).comp continuous_fst).prodMk ((A.continuous_through e).comp continuous_snd)).subtype_mk _
  exact (A.P.continuous_meet.comp c).subtype_mk _

def delete (o : ↥Hᶜ) : ParallelPlane (↥Hᶜ) (↥H) where
  origin := o
  fiber := A.fiber
  self d p := (A.through_spec d p).2
  same d p q m := by
    unfold fiber
    rw [A.through_eq d p (A.through_spec d q).1 m]
  axis d := A.axis d o
  meet _ _ ne := ⟨_,A.continuous_intersection ne⟩
  left _ _ ne p q := (A.P.met (A.pair ne (p,q))).1
  right _ _ ne p q := (A.P.met (A.pair ne (p,q))).2
  unique _ _ ne p q := by
    intro a ha b hb
    exact Subtype.ext ((A.P.meet_unique _ _ (A.different ne p q)).unique ha hb)

end Horizon
end MRCN.Split.Pseudolinear.Disk
