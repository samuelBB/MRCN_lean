import MRCN.PlanarGraph

/-!
# Linear-ordering FAS equals acyclic-subgraph FAS (Theorem 3.9)

`Red.decision` reduces to the linear-ordering form of feedback arc set:
some vertex order has at most `k` backward arcs. `Red.fas_equiv` shows this
is the usual form: deleting at most `k` arcs (by position in the arc list,
so repeated arcs count separately) leaves an acyclic digraph. Arcs are
loopless, as in the reduction.

- (⇒) Delete the backward arcs. Every kept arc goes forward, so no cycle survives.
- (⇐) Order the vertices by the number of their proper predecessors in the
  kept digraph, breaking ties by index. Every kept arc then goes forward, so
  every backward arc was deleted.
-/

set_option autoImplicit false
noncomputable section
namespace MRCN.Planar
open Finset
open scoped Classical

/-- No vertex reaches itself by a nonempty path. -/
def Acyc {α : Type} (E : α → α → Prop) : Prop := ∀ v, ¬ Relation.TransGen E v v

theorem countP_eq_card {β : Type} (p : β → Bool) : ∀ l : List β,
    l.countP p = (univ.filter fun j : Fin l.length => p (l.get j) = true).card
  | [] => by simp
  | a :: l => by
    rw [List.countP_cons, countP_eq_card p l, card_filter, card_filter]
    show _ = ∑ i : Fin (l.length + 1), (if p ((a :: l).get i) = true then 1 else 0)
    rw [Fin.sum_univ_succ]
    simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ]
    omega

/-- An injective natural key on `Fin r` is strictly preserved by a permutation. -/
theorem perm_of_key {r : ℕ} (key : Fin r → ℕ) (hk : Function.Injective key) :
    ∃ σ : Equiv.Perm (Fin r), ∀ u v, key u < key v → σ u < σ v := by
  let S : Fin r → Finset (Fin r) := fun u => univ.filter fun w => key w < key u
  have lt : ∀ u v, key u < key v → (S u).card < (S v).card := by
    intro u v h
    apply card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨u, by simp [S, h], by simp [S]⟩
    · intro w hw
      simp only [S, mem_filter, mem_univ, true_and] at hw ⊢
      omega
  have bound : ∀ u, (S u).card < r := by
    intro u
    have : S u ⊂ univ := by
      rw [Finset.ssubset_iff_of_subset (subset_univ _)]
      exact ⟨u, mem_univ _, by simp [S]⟩
    simpa using card_lt_card this
  let f : Fin r → Fin r := fun u => ⟨(S u).card, bound u⟩
  have mono : ∀ u v, key u < key v → f u < f v := fun u v h => by
    show (S u).card < (S v).card
    exact lt u v h
  have inj : Function.Injective f := by
    intro u v h
    by_contra hne
    have hk' : key u ≠ key v := fun e => hne (hk e)
    rcases Nat.lt_or_gt_of_ne hk' with h' | h'
    · exact absurd h (ne_of_lt (mono u v h'))
    · exact absurd h (ne_of_gt (mono v u h'))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), mono⟩

namespace Red
variable {r : ℕ} (arcs : List (Fin r × Fin r))

/-- The arcs kept after deleting the positions in `F`. -/
def keep (F : Finset (Fin arcs.length)) (u v : Fin r) : Prop :=
  ∃ j : Fin arcs.length, j ∉ F ∧ arcs.get j = (u, v)

theorem back_eq (σ : Equiv.Perm (Fin r)) : back arcs σ =
    (univ.filter fun j : Fin arcs.length =>
      decide ((σ (arcs.get j).2).val < (σ (arcs.get j).1).val) = true).card :=
  countP_eq_card _ arcs

/-- **Linear-ordering FAS equals acyclic-subgraph FAS.** -/
theorem fas_equiv (loop : ∀ a ∈ arcs, a.1 ≠ a.2) (k : ℕ) :
    (∃ σ : Equiv.Perm (Fin r), back arcs σ ≤ k) ↔
      ∃ F : Finset (Fin arcs.length), F.card ≤ k ∧ Acyc (keep arcs F) := by
  constructor
  · rintro ⟨σ, hσ⟩
    let F0 : Finset (Fin arcs.length) := univ.filter fun j : Fin arcs.length =>
      decide ((σ (arcs.get j).2).val < (σ (arcs.get j).1).val) = true
    refine ⟨F0, by rw [← back_eq]; exact hσ, ?_⟩
    have fwd : ∀ u v, keep arcs F0 u v → (σ u).val < (σ v).val := by
      rintro u v ⟨j, hj, he⟩
      simp only [F0, mem_filter, mem_univ, true_and, he, decide_eq_true_eq, not_lt] at hj
      have hne : u ≠ v := by
        have := loop _ (List.get_mem arcs j)
        rw [he] at this
        exact this
      have : σ u ≠ σ v := fun h => hne (σ.injective h)
      have : (σ u).val ≠ (σ v).val := fun h => this (Fin.ext h)
      omega
    intro v hc
    have : ∀ a b, Relation.TransGen (keep arcs F0) a b → (σ a).val < (σ b).val := by
      intro a b h
      induction h with
      | single h => exact fwd _ _ h
      | tail _ h ih => exact ih.trans (fwd _ _ h)
    exact lt_irrefl _ (this v v hc)
  · rintro ⟨F, hF, hac⟩
    let E := keep arcs F
    let π : Fin r → ℕ := fun u => (univ.filter fun w => Relation.TransGen E w u).card
    have hπ : ∀ u v, E u v → π u < π v := by
      intro u v h
      apply card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨u, by simp [Relation.TransGen.single h], by simpa using hac u⟩
      · intro w hw
        simp only [mem_filter, mem_univ, true_and] at hw ⊢
        exact hw.tail h
    let key : Fin r → ℕ := fun u => u.val + π u * (r + 1)
    have hkey : Function.Injective key := by
      intro u v h
      have := congrArg (· % (r + 1)) h
      simp only [key, Nat.add_mul_mod_self_right] at this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      exact Fin.ext this
    have kmono : ∀ u v, E u v → key u < key v := by
      intro u v h
      have h1 := hπ u v h
      have h2 := Nat.mul_le_mul_right (r + 1) (show π u + 1 ≤ π v from h1)
      rw [Nat.add_mul, one_mul] at h2
      simp only [key]
      omega
    obtain ⟨σ, hσ⟩ := perm_of_key key hkey
    refine ⟨σ, ?_⟩
    rw [back_eq]
    refine le_trans (card_le_card ?_) hF
    intro j hj
    simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq] at hj
    by_contra hjF
    have := hσ _ _ (kmono _ _ ⟨j, hjF, rfl⟩)
    exact absurd hj (not_lt.mpr this.le)

end Red
end MRCN.Planar
