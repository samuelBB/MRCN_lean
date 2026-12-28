import MRCN.Triangles
set_option autoImplicit false
noncomputable section
namespace MRCN.Weighted
open Finset
open scoped Classical
variable {I V : Type} [Fintype I] (W : I → Row V) (w : I → ℕ)
  (d : Node I V → Pt)
def a (i : I) := d (.inr (i,.inl false))
def b (i : I) := d (.inr (i,.inl true))
def p (i : I) (s : Bool) := d (.inr (i,.inr s))
def z (v : V) := d (.inl v)
def seen (i : I) := Pass (W i) (z d) (p d i) (a d i) (b d i)
def charge (i : I) : ℝ := if seen W d i then 0 else w i

def interaction (i j : I) := patrol (W j) (z d) (a d j) (p d j) (a d i) (b d i)
def allowance (i j : I) := if i = j then inner (W j) else outer (W j)
def reference := top w + ∑ i, (w i:ℝ)*∑ j, allowance W i j

omit [Fintype I] in
theorem row_account (i j : I) :
    (∑ t : Minor (W j), (rate W ⟨j,t⟩:ℝ) * hit (Graph.draw hubs d i)
      (Graph.draw (aux W) d ⟨j,t⟩)) = interaction W d i j := by
  simp only [Minor,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,
    Fintype.sum_unique,rate,Graph.draw,hubs,aux,hit,interaction,patrol,z,p,a,b,
    Nat.cast_one,one_mul,Nat.cast_add]
  rw [← Finset.sum_attach (s:=(W j).R),show (W j).R.attach = univ by ext; simp]
  simp only [sum_add_distrib]
  ring

theorem accounts :
    score (graph W) (weights W w) d =
      sumScore w (Graph.draw hubs d) + (∑ i, (w i:ℝ)*∑ j, interaction W d i j)
      + sumScore (rate W) (Graph.draw (aux W) d) := by
  have eq : Graph.draw (graph W) d = Sum.elim (Graph.draw hubs d) (Graph.draw (aux W) d) := by
    funext v; cases v <;> rfl
  rw [asSum,eq,weights,split_score]
  simp only [against,Light,Fintype.sum_sigma,row_account]

theorem row_budget (i : I) :
    (w i:ℝ)*(∑ j, interaction W d i j) + charge W w d i ≤
    (w i:ℝ)*∑ j, allowance W i j := by
  have entries (j : I) : interaction W d i j +
      (if i = j then (if seen W d i then (0:ℝ) else 1) else 0) ≤ allowance W i j := by
    by_cases e : i = j
    · subst j; rw [if_pos rfl,allowance,if_pos rfl]
      exact internal _ _ _ _ _
    · rw [if_neg e,add_zero,allowance,if_neg e]
      exact external _ _ _ _ _ _
  have s := sum_le_sum (s:=univ) fun j _ => entries j
  rw [sum_add_distrib] at s
  have k := mul_le_mul_of_nonneg_left s (Nat.cast_nonneg (α:=ℝ) (w i))
  simpa [mul_add,charge,mul_ite] using k

theorem deficit :
    score (graph W) (weights W w) d + (∑ i, charge W w d i) ≤
      reference W w + mass (rate W)^2 := by
  have u := sum_le_sum (s:=univ) fun i _ => row_budget W w d i
  rw [sum_add_distrib] at u
  rw [accounts,reference]
  linarith only [u,cores_le w (Graph.draw hubs d),(bounds (rate W) (Graph.draw (aux W) d)).2]

theorem reach (cc : ∀ i j, i ≠ j → Cross (a d i) (b d i) (a d j) (b d j))
    (eq : ∀ i j, interaction W d i j = allowance W i j) :
    reference W w ≤ score (graph W) (weights W w) d := by
  rw [accounts,reference,cores_eq w (Graph.draw hubs d) cc]
  simp only [eq]
  exact le_add_of_nonneg_right (bounds _ _).1
end MRCN.Weighted
