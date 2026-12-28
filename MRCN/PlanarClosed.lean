import MRCN.PlanarCount
import MRCN.McGarvey

/-!
# The convex count of the planar reduction: closed forms (Theorem 3.9)

`pair_count`: among the ordered pairs of distinct ranks `m, m' < n`, count
those with `m < m' ↔ c ≤ m'`. There are `C(n,2) + c(n−c)` of them.

With the dummy bundle occupying ranks `< A₀` on the `y`-side (first), and
ranks `≥ nB − B_d` on the `x`-side (last), this evaluates `GA` and `GB`:

* `GA_eq : GA = C(nA,2) + A₀(nA − A₀)`
* `GB_eq : GB = C(nB,2) + B_d(nB − B_d)`

These are the paper's center–terminal counts. Each pair of paths contributes
one crossing, plus one more for each path paired with a dummy path. Still to
do: match `AG` with `McGarvey.agree`, and put `TTA`, `TTB`, `PA`, `PB` in
closed form for the paper's multipliers.
-/

set_option autoImplicit false
noncomputable section
namespace MRCN.Planar
open Finset
open scoped Classical

theorem range_count (n c : ℕ) :
    (∑ m ∈ range n, ∑ m' ∈ range n, if m ≠ m' ∧ (m < m' ↔ c ≤ m') then 1 else 0) =
      n.choose 2 + min c n * (n - min c n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have col : (∑ m ∈ range n, if m ≠ n ∧ (m < n ↔ c ≤ n) then 1 else 0) =
        if c ≤ n then n else 0 := by
      rw [sum_congr rfl fun m hm => if_congr (show m ≠ n ∧ (m < n ↔ c ≤ n) ↔ c ≤ n by
        rw [mem_range] at hm; constructor <;> intro h <;> [exact h.2.1 hm; exact ⟨by omega,
          ⟨fun _ => h, fun _ => hm⟩⟩]) rfl rfl]
      split_ifs <;> simp
    have row : (∑ m' ∈ range n, if n ≠ m' ∧ (n < m' ↔ c ≤ m') then 1 else 0) = min c n := by
      rw [sum_congr rfl fun m' hm => if_congr (show n ≠ m' ∧ (n < m' ↔ c ≤ m') ↔ m' < c by
        rw [mem_range] at hm; constructor
        · rintro ⟨-, h⟩; by_contra g; push_neg at g; exact absurd (h.2 g) (by omega)
        · intro h; exact ⟨by omega, ⟨fun g => by omega, fun g => by omega⟩⟩) rfl rfl]
      rw [← card_filter, show (range n).filter (· < c) = range (min c n) by
        ext k; simp only [mem_filter, mem_range]; omega, card_range]
    rw [sum_range_succ, sum_congr rfl fun m _ => sum_range_succ _ _, sum_add_distrib,
      sum_range_succ, ih, col, row, McGarvey.choose_two_succ]
    simp only [ne_eq, not_true_eq_false, false_and, if_false, add_zero]
    by_cases h : c ≤ n
    · rw [if_pos h, min_eq_left h, min_eq_left (by omega : c ≤ n + 1)]
      have : n + 1 - c = n - c + 1 := by omega
      rw [this]
      ring
    · rw [if_neg h, min_eq_right (by omega : n ≤ c)]
      by_cases h' : c = n + 1
      · subst h'
        simp
      · rw [min_eq_right (by omega : n + 1 ≤ c)]
        simp

/-- Ordered pairs of distinct ranks with `m < m' ↔ c ≤ m'`. -/
theorem pair_count (n c : ℕ) (hc : c ≤ n) :
    (∑ m : Fin n, ∑ m' : Fin n, if m.val ≠ m'.val ∧ (m.val < m'.val ↔ c ≤ m'.val) then 1 else 0) =
      n.choose 2 + c * (n - c) := by
  calc (∑ m : Fin n, ∑ m' : Fin n,
          if m.val ≠ m'.val ∧ (m.val < m'.val ↔ c ≤ m'.val) then 1 else 0)
      = ∑ m : Fin n, ∑ m' ∈ range n, if m.val ≠ m' ∧ (m.val < m' ↔ c ≤ m') then 1 else 0 :=
        sum_congr rfl fun m _ => Fin.sum_univ_eq_sum_range
          (fun m' => if m.val ≠ m' ∧ (m.val < m' ↔ c ≤ m') then 1 else 0) n
    _ = ∑ m ∈ range n, ∑ m' ∈ range n, if m ≠ m' ∧ (m < m' ↔ c ≤ m') then 1 else 0 :=
        Fin.sum_univ_eq_sum_range
          (fun m => ∑ m' ∈ range n, if m ≠ m' ∧ (m < m' ↔ c ≤ m') then 1 else 0) n
    _ = n.choose 2 + c * (n - c) := by rw [range_count, min_eq_left hc]

variable {nA nB : ℕ}

theorem GA_eq (blkA : Fin nA → ℕ) (A₀ : ℕ) (hA : A₀ ≤ nA) (h0 : ∀ m, blkA m = 0 ↔ m.val < A₀) :
    GA blkA = nA.choose 2 + A₀ * (nA - A₀) := by
  rw [← pair_count nA A₀ hA]
  refine sum_congr rfl fun m _ => sum_congr rfl fun m' _ => if_congr ?_ rfl rfl
  have := h0 m'
  constructor <;> rintro ⟨ne, h⟩ <;> refine ⟨ne, ?_⟩ <;> constructor <;> intro g
  · have := h.1 g; omega
  · exact h.2 (by omega)
  · have := h.1 g; omega
  · exact h.2 (by omega)

theorem GB_eq (r : ℕ) (blkB : Fin nB → ℕ) (Bd : ℕ) (hB : Bd ≤ nB)
    (hd : ∀ m, blkB m = r ↔ nB - Bd ≤ m.val) :
    GB r blkB = nB.choose 2 + Bd * (nB - Bd) := by
  rw [← pair_count nB Bd hB]
  unfold GB
  refine Fintype.sum_bijective Fin.rev Fin.rev_bijective _ _ fun m => ?_
  refine Fintype.sum_bijective Fin.rev Fin.rev_bijective _ _ fun m' => if_congr ?_ rfl rfl
  have := hd m'
  have hm := m.isLt
  have hm' := m'.isLt
  simp only [Fin.val_rev]
  omega

end MRCN.Planar
