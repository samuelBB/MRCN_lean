import MRCN.MarkedOptimum

/-! # Continuous join and meet from compactness and closed incidence

On pairs of distinct objects, project the closed incidence constraints
along a compact space of candidates. Uniqueness identifies this closed
projection with the inverse image of any prescribed closed set.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk

abbrev Distinct (A : Type) := {p : A × A // p.1 ≠ p.2}

namespace Distinct
variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
  (r : A → B → Prop) (one : ∀ a b, a ≠ b → ∃! y, r a y ∧ r b y)

def select (x : Distinct A) : B := (one x.val.1 x.val.2 x.property).choose

omit [TopologicalSpace A] [TopologicalSpace B] in
theorem spec (x : Distinct A) :
    r x.val.1 (select r one x) ∧ r x.val.2 (select r one x) :=
  (one _ _ x.property).choose_spec.1

theorem continuous_select [CompactSpace B] (closed : IsClosed {p : A × B | r p.1 p.2}) :
    Continuous (select r one) := by
  rw [continuous_iff_isClosed]
  intro s hs
  let t := {p : Distinct A × B | r p.1.val.1 p.2 ∧ r p.1.val.2 p.2 ∧ p.2 ∈ s}
  have ht : IsClosed t :=
    (closed.preimage (show Continuous (fun p : Distinct A × B => (p.1.val.1,p.2))
      by fun_prop)).inter ((closed.preimage
        (show Continuous (fun p : Distinct A × B => (p.1.val.2,p.2)) by fun_prop)).inter
          (hs.preimage continuous_snd))
  have eq : select r one ⁻¹' s = Prod.fst '' t := by
    ext x
    constructor
    · intro h
      have w := spec r one x
      exact ⟨(x,select r one x),⟨w.1,w.2,h⟩,rfl⟩
    · rintro ⟨⟨a,b⟩,⟨l,u,m⟩,rfl⟩
      have e : b = select r one a := (one _ _ a.property).unique ⟨l,u⟩ (spec r one a)
      exact e ▸ m
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ ht

end Distinct

/-- Projective incidence data. No affine operations or continuous
selection functions are fields. Lines punctured at a point have real charts. -/
structure ClosedPlane (Q L : Type) [TopologicalSpace Q] [TopologicalSpace L] where
  line : L → Set Q
  closed : IsClosed {p : Q × L | p.1 ∈ line p.2}
  join_unique : ∀ a b : Q, a ≠ b → ∃! l, a ∈ line l ∧ b ∈ line l
  meet_unique : ∀ l m : L, l ≠ m → ∃! a, a ∈ line l ∧ a ∈ line m
  chart : ∀ l p, p ∈ line l → ℝ ≃ₜ (line l \ {p} : Set Q)

namespace ClosedPlane
variable {Q L : Type} [TopologicalSpace Q] [TopologicalSpace L] (P : ClosedPlane Q L)

def join : Distinct Q → L := Distinct.select (fun x l => x ∈ P.line l) P.join_unique

def meet : Distinct L → Q := Distinct.select (fun l x => x ∈ P.line l) P.meet_unique

theorem joined (x : Distinct Q) : x.val.1 ∈ P.line (P.join x) ∧ x.val.2 ∈ P.line (P.join x) :=
  Distinct.spec _ P.join_unique x

theorem met (x : Distinct L) : P.meet x ∈ P.line x.val.1 ∧ P.meet x ∈ P.line x.val.2 :=
  Distinct.spec _ P.meet_unique x

theorem continuous_join [CompactSpace L] : Continuous P.join :=
  Distinct.continuous_select _ P.join_unique P.closed

theorem continuous_meet [CompactSpace Q] : Continuous P.meet :=
  Distinct.continuous_select _ P.meet_unique (P.closed.preimage continuous_swap)

end ClosedPlane
end MRCN.Split.Pseudolinear.Disk
