import MRCN.TurnSchedule
import MRCN.WireSigns

/-! # Realizing arbitrary finite acyclic turns
Symmetrize the times on increasing pairs. The existing sweep then
constructs a uniform configuration with the prescribed side tests.
-/
set_option autoImplicit false
set_option Elab.async false
namespace MRCN.Split.Turns
open Pseudolinear
variable {X : Type} [Fintype X] (t : Turns X)

theorem time_certificate (ac : t.Acyclic) :
    ∃ T : Wire.Times X (Fintype.card X), T.Correct t := by
  have order : ∃ x : X ≃ Fin (Fintype.card X), t.Consistent x := by
    rcases subsingleton_or_nontrivial X with small|large
    · refine ⟨Fintype.equivFin X,?_⟩
      intro a b c d ab
      exact (ab.ne (congrArg _ (small.elim a b))).elim
    exact t.consistent_order ac
  obtain ⟨x,h⟩ := order
  obtain ⟨f,w⟩ := Insert.schedule h _ le_rfl
  let τ (a b : X) := if x a < x b then f a b else f b a
  have symm (a b : X) : τ a b = τ b a := by
    rcases lt_trichotomy (x a) (x b) with l|e|r
    · simp [τ,l,l.not_gt]
    · rw [x.injective e]
    · simp [τ,r,r.not_gt]
  have unique (a b c d : X) (ab : x a < x b) (cd : x c < x d)
      (eq : τ a b = τ c d) : a = c ∧ b = d := by
    simp only [τ,if_pos ab,if_pos cd] at eq
    exact w.unique a b c d ab cd (x b).isLt (x d).isLt eq
  have chain (a b c : X) (ab : x a < x b) (bc : x b < x c) :
      Insert.Chain (t.side a b c) (τ a b) (τ a c) (τ b c) := by
    simp only [τ,if_pos ab,if_pos bc,if_pos (ab.trans bc)]
    exact w.triples a b c ab bc (x c).isLt
  have between (a b c : X) (ab : x a < x b) (bc : x b < x c) :
      (τ a b < τ a c ∧ τ a c < τ b c) ∨ (τ b c < τ a c ∧ τ a c < τ a b) :=
    (chain a b c ab bc).imp And.right And.right
  refine ⟨⟨x,τ,symm,unique,between⟩,?_⟩
  intro a b c ab bc
  change t.side a b c = decide (τ a b < τ b c)
  rcases chain a b c ab bc with ⟨e,l,r⟩|⟨e,l,r⟩
  · simp [e,l.trans r]
  · simp [e,(l.trans r).not_gt]

/-- The directed ray orientation agrees on every distinct triple.
This also fixes the polarity of each support in the chart. -/
theorem uniform_representation (ac : t.Acyclic) :
    ∃ M : XCross X, M.chart.Uniform ∧ M.chart.Compatible t ∧
      ∀ a b c, [a,b,c].Nodup → M.orientation a b c = t.side a b c := by
  rcases subsingleton_or_nontrivial X with small|large
  · let M : XCross X := {
      pt := fun _ => (0,0)
      x_inj := fun a b _ => small.elim a b
      fn := fun _ => ⟨fun _ => 0,continuous_const⟩
      swap := fun _ => rfl
      through := fun _ => rfl
      cross := fun _ _ ne => (ne rfl).elim }
    refine ⟨M,?_,?_,?_⟩
    · intro a b c nd
      simp [small.elim a b] at nd
    · intro a b
      refine ⟨true,fun c nd => ?_⟩
      simp [small.elim a b] at nd
    · intro a b c nd
      simp [small.elim a b] at nd
  obtain ⟨T,h⟩ := t.time_certificate ac
  let D := T.sweep
  have signs : D.Signs t := T.signs h
  obtain ⟨u,c⟩ := D.realizes signs
  refine ⟨D.model,u,c,?_⟩
  intro a b v nd
  have ab : a ≠ b := by simp at nd; exact nd.1.1
  have av : a ≠ v := by simp at nd; exact nd.1.2
  have dir : D.model.rayDir a b = decide (D.order a < D.order b) := by
    unfold XCross.rayDir
    apply decide_eq_decide.mpr
    change ((D.column a : ℝ) ≤ D.column b) ↔ _
    rw [Nat.cast_le,Wire.Sweep.column,Wire.Sweep.column,Nat.add_le_add_iff_right,
      ← Fin.le_def,le_iff_lt_or_eq]
    simp [ab]
  rw [D.model.orientation_side av (u a b v nd),dir]
  exact (D.read_sign signs a b v nd).2.symm

end MRCN.Split.Turns
