import MRCN.PlanarSourceOrder

/-! # Every convex rank score is dominated by a displayed order (Theorem 3.7) -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Planar.Bundle
open Finset Red
variable {L M n m r K : ℕ}

theorem position_cap (g : Fin n → Fin (L+1)) (w : Fin (L+1) → ℕ)
    (sizes : ∀ i, mass g i = K * w i) (weights : ∀ i : Fin L, w i.succ = L - i.val) :
    PA (L := L) (Fin.val ∘ g) = K * (w 0 * L + triangular (Equiv.refl (Fin L))) := by
  simp only [PA,Function.comp_apply]
  rw [sum_comm,collapse g (fun i => ∑ j : Fin L, if i.val ≤ j.val then 1 else 0),
    Fin.sum_univ_succ,mul_add]
  congr 1
  · simp [sizes,smul_eq_mul,mul_assoc]
  · rw [triangular,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sizes,weights,mul_assoc,mul_sum]
    refine congrArg (K * ·) (sum_congr rfl fun j _ => ?_)
    simp only [Fin.val_succ,Equiv.refl_apply]
    split_ifs <;> simp <;> omega

theorem symbol_cap (h : Fin m → Fin (r+1)) (sizes : ∀ j, mass h j = K * symbolWeight j)
    (s : Fin L → Fin r) (σ : Equiv.Perm (Fin r)) :
    PB (Fin.val ∘ h) (fun i => (σ (s i)).val) = K * symbolCap s σ := by
  simp only [PB,Function.comp_apply]
  rw [sum_comm,collapse h (fun j => ∑ i, if (σ (s i)).val < j.val then 1 else 0),
    symbolCap,mul_sum]
  exact sum_congr rfl fun j _ => by rw [sizes,mul_assoc]

theorem sources_display (eq : L = M) (s : Fin L → Fin r)
    (g : Fin n → Fin (M+1)) (h : Fin m → Fin (r+1))
    (w : Fin (M+1) → ℕ) (weights : ∀ i : Fin M, w i.succ = M - i.val)
    (sa : ∀ i, mass g i = K * w i) (sb : ∀ j, mass h j = K * symbolWeight j)
    (pw : ∀ i, 0 < w i) (hw : (∑ i, w i) < 2 * w 0)
    (large : M.choose 2 < K) (ρ : V → ℕ) (D : Fin (M+1) ⊕ Fin (r+1) → V)
    (sat : Saturated ρ Fin.val Fin.val w symbolWeight D 0 (Fin.last r)) :
    ∃ σ : Equiv.Perm (Fin r), let t := fun i => (σ (s i)).val
      sourceScore ρ (src s) K (Sum.elim w symbolWeight) centers D (terminals Fin.val Fin.val) ≤
        2 * (L * n) + 2 * (L * m) + 2 * PA (L := L) (Fin.val ∘ g) +
          2 * PB (Fin.val ∘ h) t + 2 * AG t := by
  subst M
  obtain ⟨σ,le⟩ := source_order ρ s w weights pw hw large D sat
  have a := mass_sum g
  have b := mass_sum h
  rw [funext sa,← mul_sum,Fintype.card_fin] at a
  rw [funext sb,← mul_sum,Fintype.card_fin] at b
  refine ⟨σ, ?_⟩
  dsimp only
  rw [position_cap g w sa weights,symbol_cap h sb s σ]
  unfold sourceCap at le
  rw [a,b] at le
  exact le

variable (arcs : List (Fin r × Fin r))

theorem display_eq (K : ℕ) (σ : Equiv.Perm (Fin r)) :
    ordered K arcs σ = fanSubtotal arcs K +
      (2 * (len arcs * na K arcs) + 2 * (len arcs * nb r K) +
       2 * PA (L := len arcs) (bA K arcs) + 2 * PB (bB r K) (pos arcs σ) +
       2 * AG (pos arcs σ)) := by
  have hw (i) : pos arcs σ i < r := (σ _).isLt
  rw [ordered,convex_total r (bA_mono K arcs) (bB_mono r K) (bB_le r K) hw,fanSubtotal]
  simp only [add_assoc]

/-- The original unsorted graph uses sym arcs. Its ranks may be arbitrary.
The witness is a permutation of symbols in the displayed drawing. -/
theorem dominates (loop : ∀ a ∈ arcs, a.1 ≠ a.2)
    (large : 2 * Ln arcs * totalWeight arcs + (Ln arcs).choose 2 < K) (ρ : V → ℕ) :
    ∃ σ : Equiv.Perm (Fin r), graphScore arcs K ρ ≤ ordered K arcs σ := by
  have kp : 0 < K := by omega
  rcases le_total (graphScore arcs K ρ) (fanSubtotal arcs K) with low|high
  · refine ⟨Equiv.refl _,low.trans ?_⟩
    rw [display_eq]
    exact Nat.le_add_right _ _
  let E := graphScore arcs K ρ - fanSubtotal arcs K
  have eq : fanSubtotal arcs K + E = graphScore arcs K ρ := Nat.add_sub_of_le high
  obtain ⟨t,sat,le⟩ := graph_force arcs loop large ρ E eq.le
  have weights (i : Fin (Ln arcs)) : positionWeight arcs i.succ = Ln arcs - i.val := by
    simp [positionWeight]
  obtain ⟨σ,bound⟩ := sources_display (len_eq arcs loop) (McGarvey.word r arcs).get
    (groupA arcs K) (groupB r K) (positionWeight arcs) weights (position_size arcs K)
    (symbol_size kp) (position_pos arcs) (position_heavy arcs) (by omega)
    ρ (fun i => interiors (t i).val) sat
  refine ⟨σ, ?_⟩
  rw [display_eq,← eq]
  exact Nat.add_le_add_left (le.trans bound) _

end MRCN.Planar.Bundle
