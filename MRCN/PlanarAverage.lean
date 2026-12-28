import MRCN.PlanarFan

/-!
# Independent representatives in Theorem 3.7

X i indexes the paths in bundle i. Sum over the full dependent product
of choices, clearing the common denominator. The pair kernel is ordered
and only evaluated between distinct bundles. A source contribution may
depend on one representative. Terms independent of the choices (including
within-bundle and source–source crossings) pass through unchanged.
-/
set_option autoImplicit false
namespace MRCN.Planar.Bundle
open Finset Function
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)]

/-- Exchange the selected coordinate with an independent extra path. -/
private def exchange (X : I → Type) (i : I) : Equiv.Perm ((∀ j, X j) × X i) :=
  let f := fun p : (∀ j, X j) × X i => (update p.1 i p.2, p.1 i)
  have inv : Involutive f := by
    intro p
    simp [f]
  ⟨f,f,inv,inv⟩

private theorem resample (i : I) (f : (∀ j, X j) → ℕ) :
    (∑ r : ∀ j, X j, Fintype.card (X i) * f r) =
      ∑ r : ∀ j, X j, ∑ x, f (update r i x) := by
  have h := Equiv.sum_comp (exchange X i) (fun p => f p.1)
  simp only [Fintype.sum_prod_type, exchange, Equiv.coe_fn_mk, sum_const,
    card_univ, smul_eq_mul] at h
  exact h.symm

theorem single_average (i : I) (f : X i → ℕ) :
    (∑ r : ∀ j, X j, Fintype.card (X i) * f (r i)) =
      Fintype.card (∀ j, X j) * ∑ x, f x := by
  rw [resample (X := X) i (fun r => f (r i))]
  simp [smul_eq_mul]

theorem pair_average {i j : I} (ne : i ≠ j) (f : X i → X j → ℕ) :
    (∑ r : ∀ k, X k, Fintype.card (X i) * Fintype.card (X j) * f (r i) (r j)) =
      Fintype.card (∀ k, X k) * ∑ x, ∑ y, f x y := by
  simp only [mul_assoc]
  rw [resample (X := X) i (fun r => Fintype.card (X j) * f (r i) (r j))]
  simp only [update_self, update_of_ne ne.symm]
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun x _ => single_average (X := X) j (f x)

variable (a : ∀ i, X i → ℕ) (b : ∀ i j, X i → X j → ℕ)

/-- Use actual cardinalities, allowing the path types to be fibers of
a block map. The constant C can contain the within-bundle sum. -/
def full (C : ℕ) : ℕ := C + (∑ i, ∑ x, a i x) +
  ∑ i, ∑ j, if i = j then 0 else ∑ x, ∑ y, b i j x y

def sample (C : ℕ) (r : ∀ i, X i) : ℕ := C +
  (∑ i, Fintype.card (X i) * a i (r i)) +
  tally (fun i => Fintype.card (X i)) (fun i j => b i j (r i) (r j))

/-- Uniform independent sampling, as an exact integer identity. -/
theorem average (C : ℕ) :
    (∑ r, sample a b C r) = Fintype.card (∀ i, X i) * full a b C := by
  unfold sample full tally
  simp only [sum_add_distrib, mul_add, sum_const, card_univ, smul_eq_mul]
  congr 1
  · rw [sum_comm, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => single_average (X := X) i (a i)
  · rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · simp [h]
    · simp only [if_neg h]
      exact pair_average (X := X) h (b i j)

/-- Explicit factors K and K² for the two sorts of terms. -/
theorem scaled {K : ℕ} {w : I → ℕ} (sizes : ∀ i, Fintype.card (X i) = K * w i)
    (C : ℕ) (r : ∀ i, X i) :
    sample a b C r = C + K * (∑ i, w i * a i (r i)) +
      K^2 * tally w (fun i j => b i j (r i) (r j)) := by
  unfold sample tally
  simp only [sizes, mul_sum, mul_ite, mul_zero]
  congr 1
  · congr 1
    exact sum_congr rfl fun i _ => mul_assoc _ _ _
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split <;> ring

variable [∀ i, Nonempty (X i)]

/-- One choice dominates the actual total simultaneously across all terms. -/
theorem exists_sample (C : ℕ) : ∃ r, full a b C ≤ sample a b C r := by
  by_contra! bad
  have lt := sum_lt_sum_of_nonempty (univ_nonempty (α := ∀ i, X i)) (fun r _ => bad r)
  rw [average, sum_const, card_univ, smul_eq_mul] at lt
  exact lt_irrefl _ lt

/-- At a common upper bound, equality propagates to every choice. -/
theorem transfer {C B : ℕ} (ub : ∀ r, sample a b C r ≤ B) :
    full a b C ≤ B ∧ (full a b C = B ↔ ∀ r, sample a b C r = B) := by
  obtain ⟨r,hr⟩ := exists_sample a b C
  refine ⟨hr.trans (ub r), ?_⟩
  have iff := sum_eq_sum_iff_of_le (s := univ) (fun r _ => ub r)
  rw [average, sum_const, card_univ, smul_eq_mul,
    Nat.mul_right_inj (Fintype.card_pos (α := ∀ i, X i)).ne'] at iff
  simpa using iff

end MRCN.Planar.Bundle
