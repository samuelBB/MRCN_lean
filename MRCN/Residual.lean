import MRCN.Dense
set_option autoImplicit false
noncomputable section
open Finset
namespace MRCN
variable {J : Type} [DecidableEq J] (A B : Finset J) (f : J → Pt) (z w : Pt)

def block := ∑ i ∈ A, ∑ j ∈ B, cr z (f i) w (f j)

/-- For two reader vertices subtract the common endpoints and one pair
for each 4-cycle. The factor 2 avoids truncated division. -/
theorem block_bound :
    2 * block A B f z w + ((A ∩ B).card:ℝ)^2 + (A ∩ B).card ≤
      2 * A.card * (B.card:ℝ) := by
  let C := A ∩ B
  let miss := fun i j => 1 - cr z (f i) w (f j)
  have hn (i j) : 0 ≤ miss i j := sub_nonneg.mpr (mark_le _)
  have hm : (∑ i ∈ C, ∑ j ∈ C, miss i j) ≤ ∑ i ∈ A, ∑ j ∈ B, miss i j := by
    refine le_trans (b:=∑ i ∈ C, ∑ j ∈ B, miss i j) ?_ ?_
    · exact sum_le_sum fun i _ =>
        sum_le_sum_of_subset_of_nonneg inter_subset_right fun j _ _ => hn i j
    · exact sum_le_sum_of_subset_of_nonneg inter_subset_left fun i _ _ =>
        sum_nonneg fun j _ => hn i j
  have ht (i j) : 1 + (if i=j then (1:ℝ) else 0) ≤ miss i j + miss j i := by
    by_cases h : i=j
    · subst i; simp [miss]
    · rw [if_neg h]
      unfold miss
      linarith [squareBound z (f i) w (f j)]
  have hh := sum_le_sum (s:=C) fun i _ => sum_le_sum (s:=C) fun j _ => ht i j
  simp only [sum_add_distrib,sum_const,sum_ite_eq,nsmul_eq_mul,mul_one] at hh
  have eq : (∑ i ∈ C, ∑ j ∈ C, miss j i) = (∑ i ∈ C, ∑ j ∈ C, miss i j) := sum_comm
  rw [eq] at hh
  have eq' : (∑ i ∈ C, if i ∈ C then (1:ℝ) else 0) = (C.card:ℝ) := by
    rw [sum_ite_mem,inter_self]; simp
  rw [eq'] at hh
  have hm' : (∑ i ∈ C, ∑ j ∈ C, miss i j) ≤ (A.card:ℝ)*(B.card:ℝ) - block A B f z w := by
    simpa only [miss,block,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] using hm
  change 2*block A B f z w + (C.card:ℝ)^2 + C.card ≤ _
  linarith only [hm',hh]

variable {U : Type} [Fintype U] [DecidableEq U] (N : U → Finset J)
    (Z : U → Pt) (P M : U)

def pmBlock := ∑ u, ∑ j ∈ N u, cr (Z P) (Z M) (Z u) (f j)
def residualGrouped := pmBlock f N Z P M +
  (∑ u, ∑ v, if u = v then 0 else block (N u) (N v) f (Z u) (Z v))/2

def gross : ℕ := ∑ u, ∑ v, if u = v then 0 else 2 * (N u).card * (N v).card
def excluded : ℕ := ∑ u, ∑ v, if u = v then 0 else ((N u ∩ N v).card)^2 + (N u ∩ N v).card
def pmCap : ℕ := ∑ u, if u=P ∨ u=M then 0 else (N u).card

theorem grouped_cap :
    4*residualGrouped f N Z P M + (excluded N:ℝ) ≤ (gross N:ℝ) + 4 * pmCap N P M := by
  have pm : pmBlock f N Z P M ≤ (pmCap N P M:ℝ) := by
    unfold pmBlock pmCap
    rw [Nat.cast_sum]
    apply sum_le_sum
    intro u _
    split
    · rename_i e
      rcases e with rfl|rfl <;> simp [cr,mark,Cross]
    · exact (sum_le_sum (s:=N u) fun i _ => mark_le (Cross (Z P) (Z M) (Z u) (f i))).trans_eq
        (by simp)
  have ab (u v : U) : 2*(if u=v then 0 else block (N u) (N v) f (Z u) (Z v)) +
      ((if u=v then 0 else (N u ∩ N v).card^2 + (N u ∩ N v).card : ℕ):ℝ)
      ≤ ((if u=v then 0 else 2*(N u).card*(N v).card : ℕ):ℝ) := by
    by_cases e : u=v
    · simp [e]
    · simpa [e,add_assoc] using block_bound (N u) (N v) f (Z u) (Z v)
  have g := sum_le_sum (s:=univ) fun u _ => sum_le_sum (s:=univ) fun v _ => ab u v
  simp only [sum_add_distrib,← mul_sum] at g
  unfold residualGrouped excluded gross
  simp only [Nat.cast_sum]
  linarith only [g,pm]
end MRCN
