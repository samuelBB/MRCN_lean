import MRCN.ProjectiveExtension

/-! # The published pseudoline extension theorem as a named hypothesis

Goodman, Pollack, Wenger and Zamfirescu (1994), restated by Basu, Goodman,
Holmsen and Pollack (2005, pp. 79–81) and by Felsner and Goodman (Handbook of
Discrete and Computational Geometry, 3rd ed., Ch. 5, Thm 5.5.4 via Goodman,
Pollack and Wenger 1996): every finite arrangement of pseudolines in the
projective plane, not a pencil, extends to a topological projective plane.
There a pseudoline lies through every pair of points, varying continuously.

`ExtensionTheorem Q` states this on a space `Q` as a proposition; nothing here assumes it. Lines
are `SimpleLoop`s (simple closed curves with connected complement). Crossing
at the unique meeting is `Switch` in either order. Continuity is taken in its
weakest form: the incidence of a point with the line through two distinct
points is closed. Every usual reading of "varying continuously" implies it.
This file proves that every regular non-pencil marked drawing with finitely
many edges, together with the seam, satisfies the hypotheses. The transfer
to `MarkedArcs.Completable` is in `ProjectiveTransfer`.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk
open Antipodal

/-- Hypotheses of the extension theorem for a family of curves in `Q`. -/
structure LoopArrangement {Q : Type} [TopologicalSpace Q] {J : Type} (A : J → Set Q) : Prop where
  finite : Finite J
  loop : ∀ j, SimpleLoop (A j)
  meet : ∀ j k, j ≠ k → ∃! p, p ∈ A j ∩ A k
  cross : ∀ j k, j ≠ k → Switch (A j) (A k) ∨ Switch (A k) (A j)
  nonpencil : ¬∃ p, ∀ j, p ∈ A j

/-- A topological projective plane in the weakest reading: simple closed
lines, unique joins and meets, and closed incidence with joins. -/
structure LoopPlane (Q : Type) [TopologicalSpace Q] where
  lines : Set (Set Q)
  loop : ∀ l ∈ lines, SimpleLoop l
  join : ∀ a b : Q, a ≠ b → ∃! l, l ∈ lines ∧ a ∈ l ∧ b ∈ l
  meet : ∀ l ∈ lines, ∀ m ∈ lines, l ≠ m → ∃! p, p ∈ l ∧ p ∈ m
  closedJoin : IsClosed {x : Distinct Q × Q |
    ∀ l ∈ lines, x.1.val.1 ∈ l → x.1.val.2 ∈ l → x.2 ∈ l}

/-- The extension theorem on `Q`, as a proposition to be supplied as a hypothesis. -/
def ExtensionTheorem (Q : Type) [TopologicalSpace Q] : Prop :=
  ∀ (J : Type) (A : J → Set Q), LoopArrangement A → ∃ P : LoopPlane Q, ∀ j, A j ∈ P.lines

/-- The seam is a simple closed curve with connected complement. -/
theorem seam_loop {R : ℝ} (p : 0 < R) : SimpleLoop (infinity R) := by
  let l : Set.Icc (-Real.sqrt R) (Real.sqrt R) :=
    ⟨-Real.sqrt R,le_rfl,neg_le_self (Real.sqrt_nonneg R)⟩
  let r : Set.Icc (-Real.sqrt R) (Real.sqrt R) :=
    ⟨Real.sqrt R,neg_le_self (Real.sqrt_nonneg R),le_rfl⟩
  have rel : (fun x y => x = l ∧ y = r) = ends (R := R) := by
    funext x y
    simp only [ends,l,r,Subtype.ext_iff]
  refine ⟨affine_connected p,Real.sqrt R,Real.sqrt_pos.mpr p,l,r,rfl,rfl,?_⟩
  rw [rel]
  exact ⟨equator p,embedded_horizon p⟩

namespace MarkedArcs
variable {I X : Type} {G : I → Pair X} {R : ℝ} {a : I → unitInterval → Plane R}
  (M : MarkedArcs (infinity R) G a)

/-- The seam followed by the supports. -/
def withSeam : Option I → Set (Plane R)
  | none => infinity R
  | some i => M.support i

/-- A regular non-pencil marked drawing with finitely many edges, together
with its seam, satisfies the hypotheses of the extension theorem. -/
theorem arrangement [Finite I] (p : 0 < R) (reg : M.Regular) (ne : ¬M.Pencil) :
    LoopArrangement M.withSeam := by
  refine ⟨inferInstance,?_,?_,?_,?_⟩
  · rintro (_|i)
    · exact seam_loop p
    · exact reg.loop i
  · rintro (_|i) (_|j) h
    · exact absurd rfl h
    · simpa only [withSeam,Set.inter_comm] using M.horizon j
    · simpa only [withSeam] using M.horizon i
    · exact M.meet i j (fun e => h (congrArg some e))
  · rintro (_|i) (_|j) h
    · exact absurd rfl h
    · exact Or.inl (reg.horizon j)
    · exact Or.inr (reg.horizon i)
    · exact Or.inl (reg.pairs i j (fun e => h (congrArg some e)))
  · rintro ⟨q,hq⟩
    exact ne ⟨q,hq none,fun i => hq (some i)⟩

end MarkedArcs

/-- Under the extension theorem every regular non-pencil marked drawing with
finitely many edges lies in a topological projective plane in the weakest
reading, with the seam and every support among its lines. -/
theorem ExtensionTheorem.loopPlane {I X : Type} {G : I → Pair X} [Finite I] {R : ℝ}
    (p : 0 < R) (h : ExtensionTheorem (Plane R)) {a : I → unitInterval → Plane R}
    (M : MarkedArcs (infinity R) G a) (reg : M.Regular) (ne : ¬M.Pencil) :
    ∃ P : LoopPlane (Plane R), infinity R ∈ P.lines ∧ ∀ i, M.support i ∈ P.lines := by
  obtain ⟨P,hP⟩ := h _ _ (M.arrangement p reg ne)
  exact ⟨P,hP none,fun i => hP (some i)⟩

end MRCN.Split.Pseudolinear.Disk
