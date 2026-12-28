import MRCN.WiringOnce
import MRCN.CellSweep
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Rank snapshots from a raw wiring diagram

A raw diagram is an initial rank map and a word of `n choose 2` adjacent
exchanges whose run reverses every pair of wires. There are exactly
`n choose 2` pairs (`card_pairs`), so each pair is exchanged exactly once.
Splitting the word at event `e` shows that the pair exchanged there was never
touched before (`Diagram.avoids`). The snapshots before and after each event
then satisfy every field of `Sweep.Wiring` (`Diagram.wiring`), so the cell-sign
reduction `Sweep.maximum_iff` applies to the raw diagram directly.
-/

set_option autoImplicit false
namespace MRCN.Arrangement.Sweep.Raw
open Finset

variable {n : ℕ}

theorem card_pairs : (pairs n).card = n.choose 2 := by
  have inner : ∀ y : Fin n, (∑ x : Fin n, if x < y then 1 else 0) = y.val := by
    intro y
    have e : ∀ x : Fin n,
        (if x < y then 1 else 0) = (fun m : ℕ => if m < y.val then 1 else 0) x.val := by
      intro x
      simp only [Fin.lt_def]
    rw [Fintype.sum_congr _ _ e, Fin.sum_univ_eq_sum_range (fun m => if m < y.val then 1 else 0) n,
      ← card_filter]
    have r : (range n).filter (· < y.val) = range y.val := by
      ext m
      simp only [mem_filter, mem_range]
      omega
    rw [r, card_range]
  rw [pairs, card_filter, Fintype.sum_prod_type]
  dsimp only
  rw [sum_comm]
  simp only [inner]
  rw [Fin.sum_univ_eq_sum_range (fun m => m) n, sum_range_id, Nat.choose_two_right]

theorem touches_append (z : Fin n × Fin n) : ∀ (σ : Fin n ≃ Fin n) (l₁ l₂ : List (Pos n)),
    touches z σ (l₁ ++ l₂) = touches z σ l₁ + touches z (run σ l₁) l₂
  | σ, [], l₂ => by rw [List.nil_append, touches_nil, run_nil, zero_add]
  | σ, k :: l₁, l₂ => by
    rw [List.cons_append, touches_cons, touches_cons, run_cons,
      touches_append z (step σ k) l₁ l₂, add_assoc]

theorem avoids_append {i j : Fin n} : ∀ {σ : Fin n ≃ Fin n} {l₁ l₂ : List (Pos n)},
    Avoids i j σ (l₁ ++ l₂) → Avoids i j σ l₁
  | _, [], _, _ => trivial
  | _, _ :: _, _, ⟨h₁, h₂, h⟩ => ⟨h₁, h₂, avoids_append h⟩

/-- A pair never touched is never hit, in either orientation. -/
theorem avoids_of_touches {i j : Fin n} : ∀ (σ : Fin n ≃ Fin n) (ks : List (Pos n)),
    touches (min i j, max i j) σ ks = 0 → Avoids i j σ ks
  | _, [], _ => trivial
  | σ, k :: ks, h => by
    rw [touches_cons] at h
    have hne : pair σ k ≠ (min i j, max i j) := by
      intro e
      rw [if_pos e] at h
      omega
    rw [if_neg hne, zero_add] at h
    refine ⟨fun hit => hne ?_, fun hit => hne ?_, avoids_of_touches (step σ k) ks h⟩
    · obtain ⟨a, b⟩ := hits_iff.1 hit
      rw [pair, a, b]
    · obtain ⟨a, b⟩ := hits_iff.1 hit
      rw [pair, a, b, min_comm, max_comm]

/-- A raw wiring diagram: initial ranks and a word of `n choose 2` adjacent
exchanges reversing every pair of wires. -/
structure Diagram (n : ℕ) where
  initial : Fin n ≃ Fin n
  word : List (Pos n)
  length : word.length = n.choose 2
  reverses : ∀ i j, i ≠ j → (run initial word i < run initial word j ↔ initial j < initial i)

namespace Diagram
variable (D : Diagram n)

theorem idx_lt (e : Event n) : e.val < D.word.length := by
  rw [D.length]
  exact e.isLt

/-- The exchange performed at event `e`. -/
def letter (e : Event n) : Pos n := D.word[e.val]'(D.idx_lt e)

/-- Ranks before and after event `e`. -/
def before (e : Event n) : Fin n ≃ Fin n := run D.initial (D.word.take e.val)
def after (e : Event n) : Fin n ≃ Fin n := run D.initial (D.word.take (e.val + 1))

/-- The wires exchanged at event `e`, lower one first. -/
def lo (e : Event n) : Fin n := (D.before e).symm (D.letter e).lo
def hi (e : Event n) : Fin n := (D.before e).symm (D.letter e).hi

theorem after_eq (e : Event n) : D.after e = step (D.before e) (D.letter e) := by
  show run D.initial (D.word.take (e.val + 1)) =
    step (run D.initial (D.word.take e.val)) (D.word[e.val]'(D.idx_lt e))
  rw [List.take_succ_eq_append_getElem (D.idx_lt e), run_append, run_cons, run_nil]

theorem hit (e : Event n) : Hits (D.before e) (D.letter e) (D.lo e) (D.hi e) := by
  unfold Hits lo hi
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ⟨rfl, rfl⟩

/-- The pair exchanged at event `e` is untouched by the earlier events. -/
theorem untouched (e : Event n) :
    touches (pair (D.before e) (D.letter e)) D.initial (D.word.take e.val) = 0 := by
  have mem : pair (D.before e) (D.letter e) ∈ pairs n := by
    simp only [pairs, mem_filter, mem_univ, true_and]
    exact pair_lt _ _
  have one := once D.reverses (D.length.trans card_pairs.symm).le _ mem
  have split : D.word = D.word.take e.val ++ D.word.drop e.val :=
    (List.take_append_drop _ _).symm
  rw [List.drop_eq_getElem_cons (D.idx_lt e)] at split
  rw [split, touches_append, touches_cons] at one
  split_ifs at one with c
  · omega
  · exact absurd rfl c

theorem avoids (e : Event n) : Avoids (D.lo e) (D.hi e) D.initial (D.word.take e.val) :=
  avoids_of_touches _ _ (D.untouched e)

theorem start (e : Event n) : D.initial (D.lo e) < D.initial (D.hi e) := by
  have k := run_keep (D.avoids e)
  change D.before e (D.lo e) < D.before e (D.hi e) ↔ _ at k
  refine k.1 ?_
  have h := D.hit e
  unfold Hits at h
  rw [Fin.lt_def]
  omega

theorem earlier {d e : Event n} (lt : d < e) : D.after d (D.lo e) < D.after d (D.hi e) := by
  have a := D.avoids e
  rw [← List.take_append_drop (d.val + 1) (D.word.take e.val), List.take_take,
    Nat.min_eq_left (by rw [Fin.lt_def] at lt; omega : d.val + 1 ≤ e.val)] at a
  exact (run_keep (avoids_append a)).2 (D.start e)

theorem swapped (e : Event n) : D.after e (D.hi e) < D.after e (D.lo e) := by
  rw [after_eq]
  exact (step_flip (D.hit e)).2

/-- The rank snapshots of a raw diagram, with any choice of marked sides. -/
def wiring (top : Fin n → Bool) : Wiring n where
  initial := D.initial
  after := D.after
  lo := D.lo
  hi := D.hi
  start := D.start
  earlier := fun _ _ lt => D.earlier lt
  swapped := D.swapped
  top := top

end Diagram
end MRCN.Arrangement.Sweep.Raw
