import MRCN.PlanarDominance

/-! # Permuting whole symbol bundles on the original graph (Theorem 3.7) -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Planar.Bundle
open Red Finset

variable {r n : ℕ}

def extend (σ : Equiv.Perm (Fin r)) (k : ℕ) := if h : k < r then (σ ⟨k,h⟩).val else k

theorem extend_val (σ : Equiv.Perm (Fin r)) (i : Fin r) : extend σ i.val = (σ i).val := by
  simp [extend,i.isLt]

theorem extend_inv (σ : Equiv.Perm (Fin r)) (i : ℕ) : extend σ.symm (extend σ i) = i := by
  by_cases h : i < r
  · rw [extend_val σ ⟨i,h⟩,extend_val,Equiv.symm_apply_apply]
  · simp [extend,h]

theorem extend_le (σ : Equiv.Perm (Fin r)) (i : ℕ) (h : i ≤ r) : extend σ i ≤ r := by
  unfold extend
  split <;> omega

def fixLast (σ : Equiv.Perm (Fin r)) : Equiv.Perm (Fin (r+1)) where
  toFun i := ⟨extend σ i.val,Nat.lt_succ_of_le (extend_le σ _ (Nat.le_of_lt_succ i.isLt))⟩
  invFun i := ⟨extend σ.symm i.val,Nat.lt_succ_of_le (extend_le σ.symm _ (Nat.le_of_lt_succ i.isLt))⟩
  left_inv i := Fin.ext (extend_inv σ i.val)
  right_inv i := Fin.ext (extend_inv σ.symm i.val)

theorem lift_blocks {I : Type} [DecidableEq I] (g : Fin n → I) (σ : Equiv.Perm I)
    (sizes : ∀ i, mass g i = mass g (σ i)) :
    ∃ τ : Equiv.Perm (Fin n), ∀ j, g (τ j) = σ (g j) := by
  let f := fun i => Fintype.equivOfCardEq (α := Fiber g i) (β := Fiber g (σ i)) (sizes i)
  let e := Equiv.sigmaFiberEquiv g
  let p := Equiv.sigmaCongr (β₁ := Fiber g) (β₂ := Fiber g) σ f
  refine ⟨e.symm.trans (p.trans e),fun j => ?_⟩
  exact (f (g j) ⟨j,rfl⟩).property

theorem symbol_blocks {K : ℕ} (kp : 0 < K) (σ : Equiv.Perm (Fin r)) :
    ∃ τ : Equiv.Perm (Fin (nb r K)), ∀ j, bB r K (τ j) = extend σ (bB r K j) := by
  have sizes (i : Fin (r+1)) : mass (groupB r K) i = mass (groupB r K) (fixLast σ i) := by
    rw [symbol_size kp,symbol_size kp]
    have h : (fixLast σ i).val = r ↔ i.val = r := by
      change extend σ i.val = r ↔ _
      unfold extend
      split <;> omega
    simp only [symbolWeight,h]
  obtain ⟨τ,h⟩ := lift_blocks _ _ sizes
  exact ⟨τ,fun j => congrArg Fin.val (h j)⟩

variable (σ : Equiv.Perm (Fin r)) (τ : Equiv.Perm (Fin n))

def renameVertex : V → V
  | .b i => .b (extend σ i)
  | .E j => .E (extend τ j)
  | v => v

theorem rename_inj : Function.Injective (renameVertex σ τ) := by
  apply Function.LeftInverse.injective (g := renameVertex σ.symm τ.symm)
  intro v
  cases v <;> simp [renameVertex,extend_inv]

variable {K : ℕ} (arcs : List (Fin r × Fin r))

theorem rename_edges (τ : Equiv.Perm (Fin (nb r K)))
    (h : ∀ j, bB r K (τ j) = extend σ (bB r K j)) :
    ∃ p : Equiv.Perm (Edge (na K arcs) (nb r K) (len arcs)), ∀ e,
      Prod.map (renameVertex σ τ) (renameVertex σ τ) (eds K arcs e) =
        ends (bA K arcs) (bB r K) (pos arcs σ) (p e) := by
  refine ⟨Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _)
    (Equiv.sumCongr τ (Equiv.sumCongr τ (Equiv.refl _)))), ?_⟩
  rintro (i|i|j|j|k) <;>
    simp [eds,ends,renameVertex,extend_val,h,sym,pos]

end MRCN.Planar.Bundle
