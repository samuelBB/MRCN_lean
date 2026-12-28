import MRCN.Example
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace MRCN
theorem target_uniform {U V : Type} [Fintype U] (T : U → Row V) (Q : ℝ)
    (hk : ∀ i, q (T i).k = Q) :
    let n : ℝ := Fintype.card U
    target T = n*((Q*(Q-1)/2)^2 + Q^2) + 2*readers T*Q*(Q-1) +
      (n*(n-1)*Q^4 + 2*(n-1)*readers T*Q^2)/2 := by
  intro n
  let R := fun i => ((T i).R.card:ℝ)
  have e (i j : U) :
      (if i=j then 0 else betweenMax (T i) (T j)) =
      Q^2*Q^2 + R i * Q^2 + R j * Q^2 -
        (if i=j then Q^2*Q^2 + 2*R i * Q^2 else 0) := by
    by_cases h : i=j
    · subst j; simp; ring
    · simp [h,betweenMax,R,hk]
  unfold target
  simp only [e,sum_sub_distrib,sum_add_distrib,withinMax,ownMax,hk,sum_ite_eq,mem_univ,
    if_true,sum_const,card_univ,nsmul_eq_mul,← sum_mul,← mul_sum,R,readers,n]
  ring

namespace Example
theorem target_value (d : Placement) : target (rows d) = 807658272 := by
  have hr : readers (rows d) = 62 := by
    change (∑ i, ((used i).card:ℝ)) = 62
    exact_mod_cast num_readers
  rw [target_uniform _ 72 (fun _ => show q 70 = 72 by norm_num [q]),hr]
  norm_num [I]

/-- An unconditional upper bound, quantified over all assignments of the
1,164 points, including degenerate assignments. No certificate hypotheses. -/
theorem straight_upper (d : Placement) : count d ≤ 807659937 := by
  have h : ¬ ∀ i, Good (rows d i) d.z 0 1 :=
    fun h => noRealization d (extract _ _ _ _ (valid d) h)
  obtain ⟨i,hi⟩ := not_forall.mp h
  have h₁ := bad_row _ _ _ _ (fits d) i hi
  rw [target_value d] at h₁
  change controlled (rows d) d.z 0 1 + ((70:ℕ):ℝ)^2 ≤ 807658272 at h₁
  unfold count
  norm_num at h₁
  linarith only [h₁, maxReader d]

theorem size : Fintype.card V + 2 * Fintype.card I * Fintype.card (Ix 70) = 1164 ∧
    Fintype.card I * Fintype.card (Ix 70) ^ 2 + 1 + 2 * (∑ i, (used i).card) = 41597 := by
  rw [num_readers]; norm_num [I,V,Ix]

/-- The lower bounds in this implication are deliberately *not* axioms. -/
theorem gap_of_lower {pl : ℝ} (h : 807658272 + 1525 + 244 ≤ pl) (d : Placement) :
    count d + 104 ≤ pl := by linarith only [straight_upper d,h]
end Example
end MRCN
