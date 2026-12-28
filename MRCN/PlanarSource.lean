import MRCN.PlanarFanEdges

/-! # Ordered source budget for a representative choice (Theorem 3.7) -/
set_option autoImplicit false
namespace MRCN.Planar.Bundle
open Finset
variable {L : ℕ} (ρ : V → ℕ) (src : Fin L → V × V)

private theorem unit_hit (e f : V × V) : hit ρ e f ≤ 1 := by
  unfold hit
  cases Split.crossRanks _ _ _ _ <;> decide

private theorem self_hit (e : V × V) : hit ρ e e = 0 := by
  have h (a b : ℕ) : Split.crossRanks a b a b = false := by
    simp [Split.crossRanks, Split.ccwRanks]; omega
  simp [hit,h]

theorem source_pairs_le :
    block ρ src src ≤ 2 * L.choose 2 := by
  have row (i : Fin L) (_ : i ∈ univ) :
      (∑ j, hit ρ (src i) (src j)) + 1 ≤ L := by
    rw [← sum_erase_add _ _ (mem_univ i), self_hit, add_zero]
    have h := sum_le_sum (s := univ.erase i) (fun j _ => unit_hit ρ (src i) (src j))
    simp only [sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h
    exact (Nat.add_le_add_right h 1).trans_eq (Nat.sub_add_cancel (Nat.zero_lt_of_lt i.isLt))
  have h := sum_le_sum row
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h
  have choose (n : ℕ) : 2 * n.choose 2 + n = n * n := by
    induction n with
    | zero => simp
    | succ n ih => rw [McGarvey.choose_two_succ]; nlinarith
  exact Nat.le_of_add_le_add_right (h.trans_eq (choose L).symm)

/-- Both directions against both legs of one path. -/
def againstSources (z d v : V) := ∑ j,
  (hit ρ (src j) (d,z) + hit ρ (d,z) (src j) +
   hit ρ (src j) (d,v) + hit ρ (d,v) (src j))

theorem against_le (z d v : V) : againstSources ρ src z d v ≤ 4 * L := by
  have h (j : Fin L) (_ : j ∈ univ) :
      hit ρ (src j) (d,z) + hit ρ (d,z) (src j) +
      hit ρ (src j) (d,v) + hit ρ (d,v) (src j) ≤ 4 := by
    have := unit_hit ρ (src j) (d,z)
    have := unit_hit ρ (d,z) (src j)
    have := unit_hit ρ (src j) (d,v)
    have := unit_hit ρ (d,v) (src j)
    omega
  simpa [againstSources, smul_eq_mul, mul_comm] using sum_le_sum h

variable {I : Type} [Fintype I] (K : ℕ) (w : I → ℕ) (z d v : I → V)

/-- I ranges over both fans together. The centers may vary by bundle. -/
def sourceScore := block ρ src src +
  ∑ i, K * w i * againstSources ρ src (z i) (d i) (v i)

theorem source_budget :
    sourceScore ρ src K w z d v ≤ 2 * (2 * K * L * (∑ i, w i) + L.choose 2) := by
  have h := sum_le_sum (s := univ) (fun i _ =>
    Nat.mul_le_mul_left (K * w i) (against_le ρ src (z i) (d i) (v i)))
  rw [← sum_mul, ← mul_sum] at h
  exact (Nat.add_le_add (source_pairs_le ρ src) h).trans_eq (by ring)

/-- A deficit of one unordered representative unit dominates all sources. -/
theorem source_strict (large : 2 * L * (∑ i, w i) + L.choose 2 < K) :
    sourceScore ρ src K w z d v < 2 * K^2 := by
  have kp : 1 ≤ K := by omega
  have room := Nat.mul_lt_mul_of_pos_left large kp
  have lift := Nat.mul_le_mul_right (L.choose 2) kp
  apply lt_of_le_of_lt (source_budget ρ src K w z d v)
  nlinarith only [room,lift]

end MRCN.Planar.Bundle
