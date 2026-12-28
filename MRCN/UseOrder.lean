import MRCN.TreeAddress

/-! # A separate chain at each supplied input
A use with no predecessor takes the input. All others take the second
output of their predecessor. The first output goes to the test. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Branch
open scoped Classical
variable {U X : Type} [Fintype U] (f : U → X)

structure Order (f : U → X) where
  prev : U → X ⊕ U
  inj : Function.Injective prev
  level : U → ℕ
  bound : ∀ u, level u ≤ Fintype.card U
  first : ∀ u x, prev u = .inl x → f u = x
  next : ∀ u v, prev u = .inr v → f u = f v ∧ level u < level v

private def rank (u : U) :=
  (Fintype.equivFin {v : U // f v = f u} ⟨u,rfl⟩).val

private theorem unique_rank {a b : U} (eq : f a = f b) (same : rank f a = rank f b) :
    a = b := by
  have h (x : X) (u : U) (e : f u = x) :
      rank f u = (Fintype.equivFin {v : U // f v = x} ⟨u,e⟩).val := by subst x; rfl
  rw [h _ a eq,h _ b rfl] at same
  exact congrArg Subtype.val ((Fintype.equivFin _).injective (Fin.ext same))

private theorem rank_bound (u : U) : rank f u < Fintype.card U :=
  lt_of_lt_of_le (Fin.isLt _) (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)

private theorem prior (u : U) (ne : rank f u ≠ 0) :
    ∃ v, f v = f u ∧ rank f v + 1 = rank f u := by
  let e := Fintype.equivFin {v : U // f v = f u}
  let a := e ⟨u,rfl⟩
  have h : rank f u = a.val := rfl
  let b : Fin (Fintype.card {v : U // f v = f u}) := ⟨a.val-1,by omega⟩
  let v := e.symm b
  have r (x : X) (y : U) (eq : f y = x) :
      rank f y = (Fintype.equivFin {z : U // f z = x} ⟨y,eq⟩).val := by subst x; rfl
  refine ⟨v.val,v.property,?_⟩
  rw [r _ _ v.property]
  change (e (e.symm b)).val + 1 = _
  rw [Equiv.apply_symm_apply]
  simp only [b]
  omega

def chainOrder : Order f := by
  let p (u : U) : X ⊕ U :=
    if h : rank f u = 0 then .inl (f u) else .inr (prior f u h).choose
  have first (u : U) (x : X) (e : p u = .inl x) : f u = x ∧ rank f u = 0 := by
    unfold p at e
    split at e
    · exact ⟨Sum.inl.inj e,by assumption⟩
    · contradiction
  have next (u v : U) (e : p u = .inr v) : f u = f v ∧ rank f u = rank f v + 1 := by
    unfold p at e
    split at e
    · contradiction
    · rename_i ne
      obtain rfl := Sum.inr.inj e
      exact ⟨(prior f u ne).choose_spec.1.symm,(prior f u ne).choose_spec.2.symm⟩
  refine ⟨p,?_,fun u => Fintype.card U - rank f u,fun _ => Nat.sub_le _ _,
    fun u x e => (first u x e).1,?_⟩
  · intro a b eq
    cases e : p b with
    | inl x =>
      obtain ⟨i,j⟩ := first a x (eq.trans e)
      obtain ⟨k,l⟩ := first b x e
      exact unique_rank f (i.trans k.symm) (j.trans l.symm)
    | inr v =>
      obtain ⟨i,j⟩ := next a v (eq.trans e)
      obtain ⟨k,l⟩ := next b v e
      exact unique_rank f (i.trans k.symm) (j.trans l.symm)
  · intro a b e
    obtain ⟨eq,q⟩ := next a b e
    have := rank_bound f a
    exact ⟨eq,by dsimp; omega⟩
end MRCN.Branch
