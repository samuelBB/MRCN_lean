import MRCN.PlanarOrders

/-! # Weighted position and symbol comparisons for source crossings -/
set_option autoImplicit false
namespace MRCN.Planar.Bundle
open Finset Split

variable {L r : ℕ}

def triangular (π : Equiv.Perm (Fin L)) :=
  ∑ i, ∑ j, if (π i).val < (π j).val then L - i.val else 0

/-- For each pair the earlier word position has strictly larger weight. -/
theorem triangular_le (π : Equiv.Perm (Fin L)) :
    triangular π ≤ triangular (Equiv.refl (Fin L)) ∧
    (triangular π = triangular (Equiv.refl (Fin L)) →
      ∀ i j, i.val < j.val → (π i).val < (π j).val) := by
  let f := fun (σ : Equiv.Perm (Fin L)) (i j : Fin L) =>
    if (σ i).val < (σ j).val then L - i.val else 0
  let g := fun σ i j => f σ i j + f σ j i
  let idp := Equiv.refl (Fin L)
  have bound (i : Fin L) (_ : i ∈ univ) (j : Fin L) (_ : j ∈ univ) :
      g π i j ≤ g idp i j := by
    by_cases h : i = j
    · subst j; simp [g,f]
    have ne := Fin.val_injective.ne h
    simp only [g,f,idp,Equiv.refl_apply]
    split_ifs <;> omega
  have twice (σ : Equiv.Perm (Fin L)) : (∑ i, ∑ j, g σ i j) = 2 * triangular σ := by
    simp only [g,sum_add_distrib,two_mul]
    rw [sum_comm (f := fun i j => f σ j i)]
    rfl
  have rows (i) (hi : i ∈ univ) := sum_le_sum (bound i hi)
  have h := sum_le_sum rows
  rw [twice,twice] at h
  refine ⟨by unfold idp at h; omega, ?_⟩
  intro eq i j ij
  have same : (∑ i, ∑ j, g π i j) = ∑ i, ∑ j, g idp i j := by rw [twice,twice,eq]
  have row := (sum_eq_sum_iff_of_le rows).mp same i (mem_univ _)
  have term := (sum_eq_sum_iff_of_le (bound i (mem_univ _))).mp row j (mem_univ _)
  simp only [g,f,idp,Equiv.refl_apply] at term
  split_ifs at term <;> omega

variable (ρ : V → ℕ) (s : Fin L → Fin r)

def src := sources (fun i => (s i).val)

def terminalHits (d v : V) := ∑ j, hit ρ (d,v) (src s j)

theorem hit_le (a b : V × V) : hit ρ a b ≤ 1 := by
  unfold hit
  cases crossRanks _ _ _ _ <;> decide

theorem terminal_le (d v : V) : terminalHits ρ s d v ≤ L := by
  simpa using sum_le_sum (s := univ) (fun j _ => hit_le ρ (d,v) (src s j))

def mixed {I : Type} [Fintype I] (w : I → ℕ) (d v : I → V) :=
  ∑ i, w i * terminalHits ρ s (d i) (v i)

theorem mixed_le {I : Type} [Fintype I] (w : I → ℕ) (d v : I → V) (z : V) (K : ℕ) :
    (∑ i, K * w i * againstSources ρ (src s) z (d i) (v i)) ≤
      2 * (L * (K * ∑ i, w i) + K * mixed ρ s w d v) := by
  have symm (x y : V × V) : hit ρ x y = hit ρ y x := congrArg Bool.toNat (Bool.and_comm _ _)
  have each (i : I) (_ : i ∈ univ) :
      K * w i * againstSources ρ (src s) z (d i) (v i) ≤
        2 * (L * (K * w i) + K * (w i * terminalHits ρ s (d i) (v i))) := by
    have eq : againstSources ρ (src s) z (d i) (v i) =
        2 * (terminalHits ρ s (d i) z + terminalHits ρ s (d i) (v i)) := by
      simp only [againstSources,terminalHits,sum_add_distrib,two_mul,
        fun j => symm (src s j) (d i,z),fun j => symm (src s j) (d i,v i)]
      ac_rfl
    rw [eq]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2
      (Nat.add_le_add_right (terminal_le ρ s (d i) z) _))).trans_eq (by ring)
  simpa only [mixed,← mul_sum,sum_add_distrib] using sum_le_sum each

variable (π : Equiv.Perm (Fin L)) (σ : Equiv.Perm (Fin r))

def vA (i : Fin (L+1)) : V := .a i.val
def vB (j : Fin (r+1)) : V := .b j.val

theorem position_mixed (w : Fin (L+1) → ℕ) (weights : ∀ i : Fin L, w i.succ = L - i.val)
    (d : Fin (L+1) → V)
    (ord : ∀ i j, hit ρ (d i.succ,vA i.succ) (src s j) = 1 → (π i).val < (π j).val) :
    mixed ρ s w d vA ≤ w 0 * L + triangular π := by
  rw [mixed,Fin.sum_univ_succ]
  refine Nat.add_le_add (Nat.mul_le_mul_left _ (terminal_le _ _ _ _)) ?_
  refine sum_le_sum fun i _ => ?_
  rw [weights,terminalHits,mul_sum]
  refine sum_le_sum fun j _ => ?_
  have h := ord i j
  have := hit_le ρ (d i.succ,vA i.succ) (src s j)
  by_cases e : hit ρ (d i.succ,vA i.succ) (src s j) = 1
  · rw [if_pos (h e),e,mul_one]
  · rw [show hit ρ (d i.succ,vA i.succ) (src s j) = 0 by omega,mul_zero]
    exact Nat.zero_le _

def symbolCap := ∑ j : Fin (r+1), symbolWeight j *
  ∑ i, if (σ (s i)).val < j.val then 1 else 0

theorem symbol_mixed (d : Fin (r+1) → V)
    (ord : ∀ j i, hit ρ (d j.castSucc,vB j.castSucc) (src s i) = 1 →
      (σ (s i)).val < (σ j).val) :
    mixed ρ s symbolWeight d vB ≤ symbolCap s σ := by
  rw [mixed,symbolCap,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
  refine Nat.add_le_add ?_ ?_
  · let F := fun j : Fin r => symbolWeight j.castSucc *
      ∑ i, if (σ (s i)).val < j.val then 1 else 0
    change _ ≤ ∑ j, F j
    rw [← Equiv.sum_comp σ F]
    refine sum_le_sum fun j _ => ?_
    have wt (q : Fin r) : symbolWeight q.castSucc = 1 := if_neg q.isLt.ne
    simp only [F,wt,one_mul,terminalHits]
    refine sum_le_sum fun i _ => ?_
    have h := ord j i
    have := hit_le ρ (d j.castSucc,vB j.castSucc) (src s i)
    split <;> omega
  · refine Nat.mul_le_mul_left _ ?_
    simpa only [Fin.val_last,Fin.isLt,if_true,sum_const,card_univ,Fintype.card_fin,
      smul_eq_mul,mul_one] using terminal_le ρ s (d (Fin.last r)) (vB (Fin.last r))

end MRCN.Planar.Bundle
