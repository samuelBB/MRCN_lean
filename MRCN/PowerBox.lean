import MRCN.Eliminant
set_option autoImplicit false
noncomputable section
namespace MRCN.Sample
open Finset
variable {U : Type} [Fintype U]
def deg (m : U → ℕ) := ∑ u, m u
def mon (z : U → ℝ) (m : U → ℕ) := ∏ u, z u ^ m u
theorem plus (m n : U → ℕ) : deg (m+n) = deg m+deg n := by simp [deg,sum_add_distrib]
theorem times (z : U → ℝ) (m n : U → ℕ) : mon z (m+n) = mon z m*mon z n := by
  simp [mon,pow_add,prod_mul_distrib]
variable [DecidableEq U]
def spike (i : U) (d : ℕ) : U → ℕ := fun j => if i = j then d else 0
@[simp] theorem one_deg (i : U) (d : ℕ) : deg (spike i d) = d := by simp [deg,spike]
@[simp] theorem one_mon (z : U → ℝ) (i : U) (d : ℕ) : mon z (spike i d) = z i ^ d := by
  have eq (j) : z j ^ spike i d j = if i = j then z j ^ d else 1 := by
    unfold spike; split <;> simp
  simp only [mon,eq,prod_ite_eq,mem_univ,if_true]
def cutoff (U : Type) [Fintype U] := 4*Fintype.card U + 1
def powers (U : Type) [Fintype U] [DecidableEq U] :=
  (Fintype.piFinset (fun _ : U => range (cutoff U+1))).filter (fun m => deg m ≤ cutoff U)
abbrev Basis (U : Type) [Fintype U] [DecidableEq U] := ↥(powers U)

theorem mem_powers (m : U → ℕ) : m ∈ powers U ↔ deg m ≤ cutoff U := by
  rw [powers,mem_filter]
  refine ⟨And.right,fun h => ⟨Fintype.mem_piFinset.mpr fun i => mem_range.mpr
    (Nat.lt_succ_of_le (le_trans ?_ h)),h⟩⟩
  exact single_le_sum (f:=m) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem half (n : ℕ) : (∑ j ∈ range n, ((2:ℝ)⁻¹)^j) + 2*((2:ℝ)⁻¹)^n = 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,pow_succ];linarith

theorem basis_bound : Fintype.card (Basis U) ≤ 2^(5*Fintype.card U+1) := by
  let d := cutoff U
  let r : ℝ := 2⁻¹
  have s : ∑ j ∈ range (d+1), r^j ≤ 2 := by
    unfold r
    linarith only [half (d+1),show (0:ℝ) ≤ (2⁻¹:ℝ)^(d+1) by positivity]
  have e : (Fintype.card (Basis U):ℝ)*r^d ≤ (2:ℝ)^(Fintype.card U) := by
    calc
      _ = ∑ _ ∈ powers U, r^d := by simp [Basis]
      _ ≤ ∑ m ∈ powers U, ∏ i, r^(m i) := by
        refine sum_le_sum fun m hm => ?_
        rw [prod_pow_eq_pow_sum]
        exact pow_le_pow_of_le_one (by unfold r;norm_num) (by unfold r;norm_num) ((mem_powers m).mp hm)
      _ ≤ ∑ m ∈ Fintype.piFinset (fun _ : U => range (d+1)), ∏ i, r^(m i) := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        exact fun _ _ _ => prod_nonneg (fun _ _ => by unfold r;positivity)
      _ = ∏ _ : U, ∑ j ∈ range (d+1), r^j :=
        (prod_univ_sum (fun _ : U => range (d+1)) (fun _ j => r^j)).symm
      _ ≤ _ := by
        rw [prod_const,card_univ]
        exact pow_le_pow_left₀ (sum_nonneg fun _ _ => by unfold r;positivity) s _
  unfold r at e
  rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),← pow_add] at e
  rw [show 5*Fintype.card U+1 = Fintype.card U + d by unfold d cutoff;omega]
  exact_mod_cast e
end MRCN.Sample
