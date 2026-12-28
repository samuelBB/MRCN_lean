import MRCN.PlanarScale
import MRCN.PlanarGraph

/-! # Fan forcing on the actual reduction graph, including all sources (Theorem 3.7) -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Planar.Bundle
open Finset Red
variable {r K : ℕ} (arcs : List (Fin r × Fin r))

def positionWeight (i : Fin (Ln arcs + 1)) :=
  if i.val = 0 then S arcs + 1 else Ln arcs + 1 - i.val

def symbolWeight (j : Fin (r+1)) := if j.val = r then r + 1 else 1

abbrev groupA (K : ℕ) := index (bA K arcs) (bA_le_top K arcs)
abbrev groupB (r K : ℕ) := index (bB r K) (bB_le r K)
abbrev groups (K : ℕ) := Sum.map (groupA arcs K) (groupB r K)

theorem position_size (K : ℕ) (i : Fin (Ln arcs + 1)) :
    mass (groupA arcs K) i = K * positionWeight arcs i := by
  rw [groupA,mass_index,positionWeight]
  rcases i with ⟨_|i,hi⟩
  · exact szA_zero K arcs
  · simp only [Nat.succ_ne_zero,if_false,Nat.succ_sub_succ_eq_sub]
    exact szA_succ K arcs i (by omega)

theorem symbol_size (kp : 0 < K) (j : Fin (r+1)) :
    mass (groupB r K) j = K * symbolWeight j := by
  rw [groupB,mass_index,symbolWeight]
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ j.isLt) with h|h
  · rw [if_neg h.ne,szB_lt K kp _ h,mul_one]
  · rw [if_pos h,h,szB_top K kp]

theorem position_sum : (∑ i, positionWeight arcs i) = S arcs + 1 + S arcs := by
  have h := mass_sum (groupA arcs 1)
  rw [funext (position_size arcs 1),Fintype.card_fin,na] at h
  simpa only [one_mul] using h

theorem symbol_sum (r : ℕ) : (∑ j : Fin (r+1), symbolWeight j) = r + (r+1) := by
  have h := mass_sum (groupB r 1)
  simpa only [symbol_size (show 0 < 1 by decide),one_mul,Fintype.card_fin,nb] using h

theorem position_pos (i : Fin (Ln arcs + 1)) : 0 < positionWeight arcs i := by
  unfold positionWeight
  split <;> omega

theorem symbol_pos (j : Fin (r+1)) : 0 < symbolWeight j := by
  unfold symbolWeight
  split <;> omega

theorem position_heavy : (∑ i, positionWeight arcs i) < 2 * positionWeight arcs 0 := by
  rw [position_sum]
  simp only [positionWeight,Fin.val_zero,if_true]
  omega

theorem symbol_heavy (r : ℕ) :
    (∑ j : Fin (r+1), symbolWeight j) < 2 * symbolWeight (Fin.last r) := by
  rw [symbol_sum]
  simp only [symbolWeight,Fin.val_last,if_true]
  omega

/-- The first five terms of convex_total in ordered units. -/
def fanSubtotal (K : ℕ) :=
  2 * GA (bA K arcs) + TTA (bA K arcs) + 2 * GB r (bB r K) + TTB (bB r K) +
    8 * (na K arcs * nb r K)

theorem subtotal_eq (kp : 0 < K) :
    withinCap (groups arcs K) + K^2 *
      ceiling (positionWeight arcs) symbolWeight 0 (Fin.last r) = fanSubtotal arcs K := by
  rw [groups,scale_ceiling _ _ _ _ (position_size arcs K) (symbol_size kp),
    groupA,groupB,indexed_cap,indexed_cap,Fintype.card_fin,Fintype.card_fin,
    Fin.val_zero,Fin.val_last,szA_zero,szB_top K kp,fanSubtotal,
    GA_eq _ _ (Nat.le_add_right _ _) (bA_zero K arcs),
    GB_eq _ _ _ (Nat.le_add_left _ _) (bB_dummy r K kp)]
  unfold TTA TTB
  simp only [add_assoc]
  rfl

def graphScore (K : ℕ) (ρ : V → ℕ) := ∑ e, ∑ f, hit ρ (eds K arcs e) (eds K arcs f)

/-- Total multiplier of both fans including both dummies. -/
def totalWeight := S arcs + 1 + S arcs + (r + (r+1))

/-- E may be the entire excess of the ordered crossing count over the
displayed fan subtotal. Each chosen interior belongs to its actual bundle. -/
theorem graph_force (loop : ∀ a ∈ arcs, a.1 ≠ a.2)
    (large : 2 * Ln arcs * totalWeight arcs + (Ln arcs).choose 2 < K)
    (ρ : V → ℕ) (E : ℕ) (reaches : fanSubtotal arcs K + E ≤ graphScore arcs K ρ) :
    ∃ t : ∀ i, Fiber (groups arcs K) i, let D := fun i => interiors (t i).val
      Saturated ρ Fin.val Fin.val (positionWeight arcs) symbolWeight D 0 (Fin.last r) ∧
      E ≤ sourceScore ρ (sources (sym arcs)) K (Sum.elim (positionWeight arcs) symbolWeight)
        centers D (terminals Fin.val Fin.val) := by
  have kp : 0 < K := by omega
  have sizes (i) : mass (groups arcs K) i =
      K * Sum.elim (positionWeight arcs) symbolWeight i := by
    rw [groups,mass_map]
    cases i with
    | inl i => exact position_size arcs K i
    | inr j => exact symbol_size kp j
  apply force_joint ρ Fin.val Fin.val (position_pos arcs) symbol_pos (position_heavy arcs)
    (symbol_heavy r) (sources (sym arcs)) (groups arcs K) interiors sizes _ E
  · rw [subtotal_eq arcs kp,← edges_joint]
    exact reaches
  · rw [position_sum,symbol_sum,len_eq arcs loop]
    exact large

end MRCN.Planar.Bundle
