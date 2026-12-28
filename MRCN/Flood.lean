import MRCN.ChainInvariant
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace MRCN.Split.Chain
open Finset
variable {V I : Type} [DecidableEq V] [Fintype I] (G : I → Pair V)

def expand (S : Finset V) : Finset V := S ∪ univ.biUnion (fun i =>
  if (G i).1 ∈ S ∨ (G i).2 ∈ S then {(G i).1,(G i).2} else ∅)

theorem inflation (S : Finset V) : S ⊆ expand G S := subset_union_left

theorem pair_in {S : Finset V} (i : I) (h : (G i).1 ∈ S ∨ (G i).2 ∈ S) :
    (G i).1 ∈ expand G S ∧ (G i).2 ∈ expand G S := by
  constructor <;> apply mem_union_right <;>
    exact mem_biUnion.mpr ⟨i,mem_univ _,by simp [h]⟩

theorem fixed_closed {S : Finset V} (e : expand G S = S) :
    Closed G (fun v => v ∈ S) := by
  intro i
  exact ⟨fun h => e ▸ (pair_in G i (S:=S) (.inl h)).2,
    fun h => e ▸ (pair_in G i (S:=S) (.inr h)).1⟩

variable (p : V)
def flood : ℕ → Finset V
  | 0 => {p}
  | n+1 => expand G (flood n)

theorem retains (n : ℕ) : p ∈ flood G p n := by
  induction n with
  | zero => simp [flood]
  | succ _ ih => exact inflation G _ ih

theorem sound (n : ℕ) (x : V) (e : x ∈ flood G p n) : Same G p x := by
  induction n generalizing x with
  | zero =>
    simp [flood] at e
    subst x;exact same_refl G p
  | succ n ih =>
    rcases mem_union.mp e with h|h
    · exact ih _ h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    split at hi
    · rename_i t
      have a : Same G p (G i).1 := t.elim (ih _) (fun u => (same_closed G p i).mpr (ih _ u))
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact a
      · exact (same_closed G p i).mp a
    · simp at hi

theorem stabilizes (n : ℕ) :
    expand G (flood G p n) = flood G p n ∨ n < (flood G p n).card := by
  induction n with
  | zero => right;simp [flood]
  | succ n ih =>
    rw [flood]
    rcases ih with e|h
    · left;rw [e,e]
    by_cases e : expand G (flood G p n) = flood G p n
    · left;rw [e,e]
    have t := card_lt_card (ssubset_of_subset_of_ne (inflation G (flood G p n)) (Ne.symm e))
    right;omega

variable [Fintype V]
theorem reachable (x : V) :
    x ∈ flood G p (Fintype.card V) ↔ Same G p x := by
  refine ⟨sound G p _ x,fun h => ?_⟩
  have eq := (stabilizes G p (Fintype.card V)).resolve_right
    (not_lt_of_ge (card_le_univ _))
  exact (h _ (fixed_closed G eq)).mp (retains G p _)

def search (order : List I) : Option I :=
  let S := flood G p (Fintype.card V)
  order.find? (fun i => decide ((G i).1 ∉ S))

theorem found {order : List I} {i : I} (h : search G p order = some i) :
    ¬Same G p (G i).1 := by
  unfold search at h
  dsimp only at h
  have e := List.find?_some h
  simpa [reachable] using e

theorem exhausted {order : List I} (covers : ∀ i, i ∈ order)
    (h : search G p order = none) : ∀ i, Same G p (G i).1 := by
  intro i
  unfold search at h
  dsimp only at h
  simpa [reachable] using (List.find?_eq_none.mp h i (covers i))
end MRCN.Split.Chain
