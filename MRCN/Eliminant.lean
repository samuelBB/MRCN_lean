import MRCN.Bivariate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fintype.Perm
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace MRCN.Sample
open Finset Matrix
variable {I : Type} [Fintype I] [DecidableEq I] {C : ℝ}

/-- Each entry is one signed integer times powers of t and x.
At t = 0, the off-diagonal entries strictly increase rank. -/
structure Pencil (I : Type) (C : ℝ) where
  c : I → I → ℤ
  p : I → I → ℕ
  q : I → I → ℕ
  rank : I → ℕ
  diag : ∀ i, c i i = 1 ∧ p i i = 0
  bound : ∀ i j, |(c i j : ℝ)| ≤ C
  degree : ∀ i j, q i j ≤ 1
  tri : ∀ i j, c i j ≠ 0 → p i j = 0 → i = j ∨ rank i < rank j

namespace Pencil
variable (A : Pencil I C)
def mat (t x : ℝ) : Matrix I I ℝ := Matrix.of fun i j =>
  (A.c i j:ℝ)*(t^A.p i j*x^A.q i j)

def coeff (σ : Equiv.Perm I) : ℤ := (Equiv.Perm.sign σ : ℤ) * ∏ i, A.c (σ i) i
def td (σ : Equiv.Perm I) := ∑ i, A.p (σ i) i
def xd (σ : Equiv.Perm I) := ∑ i, A.q (σ i) i

theorem unique (σ : Equiv.Perm I) (c : A.coeff σ ≠ 0) (e : A.td σ = 0) : σ = 1 := by
  have r (i : I) := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp e i (mem_univ _)
  have ne (i) : A.c (σ i) i ≠ 0 := by
    intro z
    apply c
    unfold coeff
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) z)
  have v (i) := A.tri _ _ (ne i) (r i)
  have gg : (∑ i, A.rank (σ i)) = ∑ i, A.rank i := Equiv.sum_comp σ _
  have eq := (sum_eq_sum_iff_of_le (s:=univ) (f:=fun i => A.rank (σ i)) (g:=A.rank)
    (fun i _ => (v i).elim (fun a => le_of_eq (congrArg _ a)) LT.lt.le)).mp gg
  ext i
  exact (v i).resolve_right (by rw [eq i (mem_univ _)];exact lt_irrefl _)

theorem expansion (t x : ℝ) :
    (A.mat t x).det = ∑ σ, (A.coeff σ:ℝ)*(t^A.td σ*x^A.xd σ) := by
  rw [det_apply']
  apply sum_congr rfl
  intro σ _
  simp only [mat,of_apply,coeff,td,xd,Int.cast_mul,Int.cast_prod,prod_mul_distrib,
    prod_pow_eq_pow_sum,mul_assoc]

theorem mass : ∑ σ, |(A.coeff σ:ℝ)| ≤ (Nat.factorial (Fintype.card I):ℝ)*C^(Fintype.card I) := by
  have h (σ) : |(A.coeff σ:ℝ)| ≤ C^(Fintype.card I) := by
    have s : |((Equiv.Perm.sign σ:ℤ):ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simp [e]
    rw [coeff,Int.cast_mul,abs_mul,s,one_mul,Int.cast_prod,abs_prod]
    simpa using (prod_le_prod (s:=univ) (f:=fun i => |(A.c (σ i) i:ℝ)|) (g:=fun _ => C)
      (fun i _ => abs_nonneg _) (fun i _ => A.bound _ _))
  simpa only [sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul] using
    (sum_le_sum (s:=univ) fun σ _ => h σ)

theorem force {x t B : ℝ} (v : I → ℝ) (nz : v ≠ 0) (kernel : (A.mat t x) *ᵥ v = 0)
    (bp : 1 < B) (high : (Nat.factorial (Fintype.card I):ℝ)*C^(Fintype.card I) < B)
    (big : B*|x|^(Fintype.card I) ≤ t) : |x| < B := by
  by_contra! h
  have det : (A.mat t x).det ≠ 0 := by
    rw [expansion]
    refine bivariate A.coeff A.td A.xd 1 ?_ ?_ A.unique ?_ bp (A.mass.trans_lt high) h big
    · simp [coeff,(A.diag _).1]
    · simp [td,(A.diag _).2]
    · intro σ
      simpa using sum_le_sum (s:=univ) (fun i _ => A.degree (σ i) i)
  have inj := mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det))
  exact nz (inj (kernel.trans (mulVec_zero _).symm))
end Pencil
end MRCN.Sample
