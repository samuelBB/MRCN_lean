import MRCN.PlanarMixed

/-! # A displayed symbol permutation dominates all source terms (Theorem 3.9) -/
set_option autoImplicit false
namespace MRCN.Planar.Bundle
open Finset Split
variable {L r K : ℕ} (ρ : V → ℕ) (s : Fin L → Fin r)

theorem agree_bound (σ : Equiv.Perm (Fin r))
    (ag : ∀ i j, i.val < j.val → hit ρ (src s i) (src s j) = 1 →
      (σ (s i)).val < (σ (s j)).val) :
    block ρ (src s) (src s) ≤ 2 * AG (fun i => (σ (s i)).val) := by
  let f := fun i j => if i.val < j.val ∧ (σ (s i)).val < (σ (s j)).val then 1 else 0
  have pair (i j : Fin L) (ij : i.val < j.val) : hit ρ (src s i) (src s j) ≤ f i j := by
    have := hit_le ρ (src s i) (src s j)
    have h := ag i j ij
    unfold f
    split <;> omega
  have both (i : Fin L) (_ : i ∈ univ) (j : Fin L) (_ : j ∈ univ) :
      hit ρ (src s i) (src s j) ≤ f i j + f j i := by
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (pair i j h).trans (Nat.le_add_right _ _)
    · rw [Fin.ext h]
      have self (e : V × V) : hit ρ e e = 0 := by
        unfold hit
        have no : crossRanks (ρ e.1) (ρ e.2) (ρ e.1) (ρ e.2) = false := by
          by_contra! bad
          exact (cross_distinct (Bool.eq_true_of_not_eq_false bad)).1 rfl
        rw [no]; rfl
      rw [self]; exact Nat.zero_le _
    · have eq : hit ρ (src s i) (src s j) = hit ρ (src s j) (src s i) :=
        congrArg Bool.toNat (Bool.and_comm _ _)
      exact eq.le.trans ((pair j i h).trans (Nat.le_add_left _ _))
  apply (sum_le_sum fun i hi => sum_le_sum (both i hi)).trans_eq
  simp only [sum_add_distrib,two_mul]
  rw [sum_comm (f := fun i j => f j i)]
  rfl

def sourceCap (K : ℕ) (w : Fin (L+1) → ℕ) (σ : Equiv.Perm (Fin r)) :=
  2 * (L * (K * ∑ i, w i)) + 2 * (L * (K * ∑ j : Fin (r+1), symbolWeight j)) +
  2 * (K * (w 0 * L + triangular (Equiv.refl (Fin L)))) +
  2 * (K * symbolCap s σ) + 2 * AG (fun i => (σ (s i)).val)

theorem source_order (w : Fin (L+1) → ℕ) (weights : ∀ i : Fin L, w i.succ = L - i.val)
    (pw : ∀ i, 0 < w i) (hw : (∑ i, w i) < 2 * w 0)
    (large : L.choose 2 < K) (D : Fin (L+1) ⊕ Fin (r+1) → V)
    (sat : Saturated ρ Fin.val Fin.val w symbolWeight D 0 (Fin.last r)) :
    ∃ σ : Equiv.Perm (Fin r),
      sourceScore ρ (src s) K (Sum.elim w symbolWeight) centers D (terminals Fin.val Fin.val) ≤
        sourceCap s K w σ := by
  obtain ⟨c,π,τ,A,B⟩ := read_orders ρ Fin.val Fin.val D pw symbol_pos hw (symbol_heavy r)
    sat (f := Fin.succ) (g := Fin.castSucc) (Fin.succ_injective L) (Fin.castSucc_injective r)
  let σ := τ.trans Fin.revPerm
  have rev (i j) : (σ i).val < (σ j).val ↔ (τ j).val < (τ i).val := by
    have := (τ i).isLt
    have := (τ j).isLt
    simp only [σ,Equiv.trans_apply,Fin.revPerm_apply,Fin.val_rev]
    omega
  let d := fun i => D (.inl i)
  let e := fun j => D (.inr j)
  have toCross (x y : V × V) (h : hit ρ x y = 1) :
      crossRanks (ρ x.1) (ρ x.2) (ρ y.1) (ρ y.2) = true := by
    unfold hit at h
    cases he : crossRanks (ρ x.1) (ρ x.2) (ρ y.1) (ρ y.2) <;> simp [he] at h ⊢
  have ma := position_mixed ρ s π w weights d (by
    intro i j h
    apply A.1 i j (s j)
    have x := toCross _ _ h
    rw [cross_reverse] at x
    exact x)
  have mb := symbol_mixed ρ s σ e (by
    intro j i h
    rw [rev]
    apply B.1 j (s i) i
    have x := toCross _ _ h
    rw [cross_reverse,cross_exchange,cross_reverse,cross_exchange] at x
    exact x)
  have mixA := (mixed_le ρ s w d vA .y K).trans
    (Nat.mul_le_mul_left 2 (Nat.add_le_add_left (Nat.mul_le_mul_left K ma) _))
  have mixB := (mixed_le ρ s symbolWeight e vB .x K).trans
    (Nat.mul_le_mul_left 2 (Nat.add_le_add_left (Nat.mul_le_mul_left K mb) _))
  refine ⟨σ, ?_⟩
  rw [sourceScore,Fintype.sum_sum_type]
  apply (Nat.add_le_add_left (Nat.add_le_add mixA mixB) _).trans
  unfold sourceCap
  obtain ⟨le,ordered⟩ := triangular_le π
  rcases le.eq_or_lt with eq|lt
  · have pairs := agree_bound ρ s σ (by
      intro i j ij h
      rw [rev]
      exact (agreement A B i j (s i) (s j) (toCross _ _ h)).mp (ordered eq i j ij))
    rw [eq]
    linarith only [pairs]
  · have loss := Nat.mul_le_mul_left K (Nat.succ_le_of_lt lt)
    have pairs := source_pairs_le ρ (src s)
    have extra := Nat.zero_le (AG (fun i => (σ (s i)).val))
    linarith only [loss,pairs,extra,large]

end MRCN.Planar.Bundle
