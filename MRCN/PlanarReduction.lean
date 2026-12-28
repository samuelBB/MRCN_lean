import MRCN.PlanarWord
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The planar reduction: parameters, size and threshold (Theorem 3.7)

Input: a loopless digraph on `r` symbols with arc list `arcs`, so `h = |arcs|`,
and a multiplier `K`.
- McGarvey's word has length `Ln = 2hr`.
- The `y`-fan has bundles `0, 1, …, Ln` of sizes `K·t_i`, with `t_i = Ln + 1 − i`
  for `i ≥ 1` and `t_0 = S + 1`, where `S = Σ t_i`.
- The `x`-fan has `K` paths at each symbol block and `K(r+1)` at the dummy block `r`.

`bA` assigns ranks to bundles by counting the bundle starts `th j` at or below
the rank, so it is monotone by construction. `bB m = min (m / K) r`.

The lemmas:
- `card_edge` and `size_le`: the reduction is polynomial. It has
  `2·na + 2·nb + Ln` edges, with `na ≤ K(2Ln² + 1)` and `nb = K(2r+1)`.
- `transfer`: in the convex drawing in display order `σ`, the ordered crossing
  pairs satisfy `ordered + 2h ≤ Const + 4k ↔ forward(σ) ≤ k`. `Const` does not
  depend on `σ`.
- `decision`: some display order meets the budget `Const + 4k` iff some linear
  order of the symbols has at most `k` backward arcs. That is the
  linear-ordering form of feedback arc set ≤ `k`.

This file covers convex drawings in the displayed order only. That optimal
drawings can be taken of this form is proved in `PlanarOptimum` for convex drawings
and in `PlanarTurnGraph` for order types.
-/

set_option autoImplicit false
noncomputable section
namespace MRCN.Planar.Red
open Finset

variable {r : ℕ} (K : ℕ) (arcs : List (Fin r × Fin r))

def Ln : ℕ := 2 * arcs.length * r
/-- `S = Σ_{i=1}^{Ln} t_i` with `t_i = Ln + 1 − i`. -/
def S : ℕ := ∑ j ∈ range (Ln arcs), (Ln arcs - j)
/-- The first rank of bundle `j + 1`. -/
def th (j : ℕ) : ℕ := K * (S arcs + 1) + K * ∑ l ∈ range j, (Ln arcs - l)
def na : ℕ := K * (S arcs + 1) + K * S arcs
def nb (r K : ℕ) : ℕ := K * r + K * (r + 1)
def bA (m : Fin (na K arcs)) : ℕ := ((range (Ln arcs)).filter fun j => th K arcs j ≤ m.val).card
def bB (r K : ℕ) (m : Fin (nb r K)) : ℕ := min (m.val / K) r

theorem bA_mono : Monotone (bA K arcs) := fun m m' hle =>
  card_le_card fun j hj => by
    simp only [mem_filter] at hj ⊢
    exact ⟨hj.1, hj.2.trans (show m.val ≤ m'.val from hle)⟩

theorem bB_mono (r K : ℕ) : Monotone (bB r K) := fun _ _ hle =>
  min_le_min_right r (Nat.div_le_div_right (show _ ≤ _ from hle))

theorem bB_le (r K : ℕ) (m : Fin (nb r K)) : bB r K m ≤ r := min_le_right _ _

theorem th_mono : Monotone (th K arcs) := fun _ _ hj =>
  Nat.add_le_add_left (Nat.mul_le_mul_left K (sum_le_sum_of_subset (range_mono hj))) _

theorem th_zero : th K arcs 0 = K * (S arcs + 1) := by simp [th]

/-- The dummy bundle on the `y` side is the first `K(S+1)` ranks. -/
theorem bA_zero (m : Fin (na K arcs)) : bA K arcs m = 0 ↔ m.val < K * (S arcs + 1) := by
  unfold bA
  rw [card_eq_zero, filter_eq_empty_iff]
  constructor
  · intro H
    rcases Nat.eq_zero_or_pos (Ln arcs) with hL | hL
    · have hS : S arcs = 0 := by simp [S, hL]
      have := m.isLt
      simp only [na, hS, mul_zero, add_zero] at this
      rw [hS]
      exact this
    · have := H (mem_range.mpr hL)
      rw [th_zero] at this
      exact not_le.mp this
  · intro hm j _
    have := th_mono K arcs (Nat.zero_le j)
    rw [th_zero] at this
    exact not_le.mpr (lt_of_lt_of_le hm this)

/-- The dummy block on the `x` side is the last `K(r+1)` ranks. -/
theorem bB_dummy (r K : ℕ) (hK : 0 < K) (m : Fin (nb r K)) :
    bB r K m = r ↔ nb r K - K * (r + 1) ≤ m.val := by
  unfold nb bB
  rw [Nat.add_sub_cancel, min_eq_right_iff, Nat.le_div_iff_mul_le hK, mul_comm]

/-! ## Size -/

theorem card_edge :
    Fintype.card (Edge (na K arcs) (nb r K) (Ln arcs)) = 2 * na K arcs + 2 * nb r K + Ln arcs := by
  simp only [Edge, Fintype.card_sum, Fintype.card_fin]
  ring

theorem S_le : S arcs ≤ Ln arcs * Ln arcs := by
  unfold S
  calc ∑ j ∈ range (Ln arcs), (Ln arcs - j) ≤ ∑ _j ∈ range (Ln arcs), Ln arcs :=
        sum_le_sum fun j _ => Nat.sub_le _ _
    _ = Ln arcs * Ln arcs := by rw [sum_const, card_range, smul_eq_mul]

theorem size_le :
    na K arcs ≤ K * (2 * (Ln arcs * Ln arcs) + 1) ∧ nb r K = K * (2 * r + 1) := by
  have := S_le arcs
  constructor
  · unfold na
    nlinarith
  · unfold nb
    ring

/-! ## Threshold -/

/-- The word positions' blocks under display order `σ`. -/
def pos (σ : Equiv.Perm (Fin r)) (i : Fin (McGarvey.word r arcs).length) : ℕ :=
  (σ ((McGarvey.word r arcs).get i)).val

/-- Ordered crossing pairs of the convex drawing in display order `σ`. -/
def ordered (σ : Equiv.Perm (Fin r)) : ℕ :=
  ∑ e, ∑ f, cr r (bA K arcs) (bB r K) (pos arcs σ) e f

def fwd (σ : Equiv.Perm (Fin r)) : ℕ := arcs.countP fun a => (σ a.1).val < (σ a.2).val
def back (σ : Equiv.Perm (Fin r)) : ℕ := arcs.countP fun a => (σ a.2).val < (σ a.1).val

/-- The part of the count that does not depend on the display order. -/
def Const : ℕ :=
  2 * GA (bA K arcs) + TTA (bA K arcs) + 2 * GB r (bB r K) + TTB (bB r K) +
    8 * (na K arcs * nb r K) +
    2 * ((McGarvey.word r arcs).length * na K arcs) +
    2 * ((McGarvey.word r arcs).length * nb r K) +
    2 * PA (L := (McGarvey.word r arcs).length) (bA K arcs) +
    2 * (2 * arcs.length * ∑ p : Fin r, ∑ n, if p.val < bB r K n then 1 else 0) +
    2 * ((2 * arcs.length).choose 2 * r.choose 2 + arcs.length * r.choose 2)

theorem ordered_eq (loop : ∀ a ∈ arcs, a.1 ≠ a.2) (σ : Equiv.Perm (Fin r)) :
    ordered K arcs σ + 2 * arcs.length = Const K arcs + 4 * fwd arcs σ :=
  total_word σ arcs loop (bA_mono K arcs) (bB_mono r K) (bB_le r K)

/-- The budget `Const + 4k` is met exactly when at most `k` arcs go forward. -/
theorem transfer (loop : ∀ a ∈ arcs, a.1 ≠ a.2) (σ : Equiv.Perm (Fin r)) (k : ℕ) :
    ordered K arcs σ + 2 * arcs.length ≤ Const K arcs + 4 * k ↔ fwd arcs σ ≤ k := by
  rw [ordered_eq K arcs loop σ, Nat.add_le_add_iff_left]
  omega

theorem fwd_rev (σ : Equiv.Perm (Fin r)) : fwd arcs (σ.trans Fin.revPerm) = back arcs σ := by
  unfold fwd back
  apply List.countP_congr
  intro a _
  have := (σ a.1).isLt
  have := (σ a.2).isLt
  simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev, decide_eq_true_eq]
  omega

theorem back_rev (σ : Equiv.Perm (Fin r)) : back arcs (σ.trans Fin.revPerm) = fwd arcs σ := by
  unfold fwd back
  apply List.countP_congr
  intro a _
  have := (σ a.1).isLt
  have := (σ a.2).isLt
  simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev, decide_eq_true_eq]
  omega

/-- **Decision transfer over convex drawings in the displayed order.** -/
theorem decision (loop : ∀ a ∈ arcs, a.1 ≠ a.2) (k : ℕ) :
    (∃ σ, ordered K arcs σ + 2 * arcs.length ≤ Const K arcs + 4 * k) ↔
      ∃ σ : Equiv.Perm (Fin r), back arcs σ ≤ k := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ.trans Fin.revPerm, by rw [back_rev]; exact (transfer K arcs loop σ k).mp hσ⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨σ.trans Fin.revPerm, (transfer K arcs loop _ k).mpr (by rw [fwd_rev]; exact hσ)⟩

end MRCN.Planar.Red
