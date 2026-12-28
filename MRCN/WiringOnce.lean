import MRCN.WiringSwap
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Fintype.Prod

/-!
# Each pair of wires is exchanged exactly once

Each step of a raw wiring diagram exchanges one pair of distinct wires,
recorded as `(min, max)` by wire label (`pair`). The relative order of two wires after a run is their initial
order exactly when the run touched them an even number of times
(`run_parity`). The touch counts over all unordered pairs sum to the length of
the run (`sum_touches`). Hence a run no longer than the number of pairs that
reverses every pair touches each pair exactly once (`once`). Identifying that
number with `n choose 2` is left to the event enumeration.
-/

set_option autoImplicit false
namespace MRCN.Arrangement.Sweep.Raw
open Finset

variable {n : ℕ}

/-- The pair of wires exchanged by a step, smaller label first. -/
def pair (σ : Fin n ≃ Fin n) (k : Pos n) : Fin n × Fin n :=
  (min (σ.symm k.lo) (σ.symm k.hi), max (σ.symm k.lo) (σ.symm k.hi))

theorem hits_iff {σ : Fin n ≃ Fin n} {k : Pos n} {i j : Fin n} :
    Hits σ k i j ↔ σ.symm k.lo = i ∧ σ.symm k.hi = j := by
  unfold Hits
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq, Fin.ext_iff, Fin.ext_iff]
  constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a.symm, b.symm⟩

theorem minmax {a b i j : Fin n} (hij : i < j) :
    (min a b, max a b) = (i, j) ↔ (a = i ∧ b = j ∨ a = j ∧ b = i) := by
  rw [Fin.lt_def] at hij
  rcases le_total a b with h|h
  · rw [min_eq_left h, max_eq_right h, Prod.mk.injEq, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff,
      Fin.ext_iff]
    rw [Fin.le_def] at h
    constructor <;> intro <;> omega
  · rw [min_eq_right h, max_eq_left h, Prod.mk.injEq, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff,
      Fin.ext_iff]
    rw [Fin.le_def] at h
    constructor <;> intro <;> omega

theorem pair_eq {σ : Fin n ≃ Fin n} {k : Pos n} {i j : Fin n} (hij : i < j) :
    pair σ k = (i, j) ↔ Hits σ k i j ∨ Hits σ k j i := by
  rw [pair, minmax hij, hits_iff, hits_iff]

theorem pair_lt (σ : Fin n ≃ Fin n) (k : Pos n) : (pair σ k).1 < (pair σ k).2 := by
  refine min_lt_max.2 (σ.symm.injective.ne ?_)
  rw [Ne, Fin.ext_iff]
  show ¬k.1 = k.1 + 1
  omega

/-- A step reverses the pair it exchanges, in either orientation. -/
theorem step_cross {σ : Fin n ≃ Fin n} {k : Pos n} {i j : Fin n}
    (h : Hits σ k i j ∨ Hits σ k j i) : step σ k i < step σ k j ↔ ¬σ i < σ j := by
  rw [Fin.lt_def, Fin.lt_def]
  rcases h with h|h
  · have s := step_hit h
    unfold Hits at h
    constructor <;> intro <;> omega
  · have s := step_hit h
    unfold Hits at h
    constructor <;> intro <;> omega

/-- How many steps of a run exchange the unordered pair `z`. -/
def touches (z : Fin n × Fin n) : (Fin n ≃ Fin n) → List (Pos n) → ℕ
  | _, [] => 0
  | σ, k :: ks => (if pair σ k = z then 1 else 0) + touches z (step σ k) ks

theorem touches_nil (z : Fin n × Fin n) (σ : Fin n ≃ Fin n) : touches z σ [] = 0 := rfl

theorem touches_cons (z : Fin n × Fin n) (σ : Fin n ≃ Fin n) (k : Pos n) (ks : List (Pos n)) :
    touches z σ (k :: ks) = (if pair σ k = z then 1 else 0) + touches z (step σ k) ks := rfl

/-- Two wires end in their initial order exactly when touched an even number of times. -/
theorem run_parity {i j : Fin n} (hij : i < j) : ∀ (σ : Fin n ≃ Fin n) (ks : List (Pos n)),
    (run σ ks i < run σ ks j ↔ (σ i < σ j ↔ Even (touches (i, j) σ ks)))
  | σ, [] => by rw [run_nil, touches_nil]; simp
  | σ, k :: ks => by
    rw [run_cons, run_parity hij (step σ k) ks, touches_cons]
    by_cases h : pair σ k = (i, j)
    · rw [if_pos h, step_cross ((pair_eq hij).1 h), add_comm, Nat.even_add_one]
      tauto
    · rw [if_neg h, zero_add]
      have h' := mt (pair_eq hij).2 h
      rw [not_or] at h'
      rw [step_keep h'.1 h'.2]

/-- Pairs of distinct wires, smaller label first. -/
def pairs (n : ℕ) : Finset (Fin n × Fin n) := univ.filter fun z => z.1 < z.2

/-- Every step touches exactly one pair of distinct wires. -/
theorem sum_touches : ∀ (σ : Fin n ≃ Fin n) (ks : List (Pos n)),
    ∑ z ∈ pairs n, touches z σ ks = ks.length
  | σ, [] => by simp [touches_nil]
  | σ, k :: ks => by
    simp only [touches_cons, sum_add_distrib, sum_ite_eq, sum_touches (step σ k) ks,
      List.length_cons]
    have m : pair σ k ∈ pairs n := by simp only [pairs, mem_filter, mem_univ, true_and]; exact pair_lt σ k
    rw [if_pos m, add_comm]

/-- A run no longer than the number of pairs that reverses every pair of
wires exchanges each pair exactly once. -/
theorem once {σ : Fin n ≃ Fin n} {ks : List (Pos n)}
    (rev : ∀ i j, i ≠ j → (run σ ks i < run σ ks j ↔ σ j < σ i))
    (len : ks.length ≤ (pairs n).card) : ∀ z ∈ pairs n, touches z σ ks = 1 := by
  have pos : ∀ z ∈ pairs n, 1 ≤ touches z σ ks := by
    rintro ⟨i, j⟩ hz
    have hij : i < j := by simpa [pairs] using hz
    have ne : i ≠ j := hij.ne
    have p := run_parity hij σ ks
    rw [rev i j ne] at p
    by_contra! zero
    have e : Even (touches (i, j) σ ks) := by
      rw [Nat.lt_one_iff.mp zero]
      exact ⟨0, rfl⟩
    have q : σ j < σ i ↔ σ i < σ j := p.trans (iff_true_right e)
    rcases lt_or_gt_of_ne (σ.injective.ne ne) with a|a
    · exact lt_asymm a (q.2 a)
    · exact lt_asymm a (q.1 a)
  have sum1 : ∑ z ∈ pairs n, touches z σ ks = ∑ _z ∈ pairs n, 1 := by
    apply le_antisymm
    · rw [sum_touches, sum_const_nat (m := 1) (fun _ _ => rfl), mul_one]
      exact len
    · exact sum_le_sum pos
  intro z hz
  exact ((sum_eq_sum_iff_of_le pos).1 sum1.symm z hz).symm

end MRCN.Arrangement.Sweep.Raw
