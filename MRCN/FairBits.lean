import MRCN.PermutationSampler
import Mathlib.Data.Nat.Log
set_option autoImplicit false
namespace MRCN.Split.FairBits
open Finset

/-- Each coordinate of this product is an independent fair bit. -/
def Word : ℕ → Type
  | 0 => Unit
  | n+1 => Fin 2 × Word n

instance (n : ℕ) : Fintype (Word n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Fin 2 × Word n))

def wordIndex : (n : ℕ) → Word n ≃ Fin (2^n)
  | 0 => ⟨fun _ => ⟨0,by decide⟩,fun _ => (),fun x => by cases x; rfl,
      fun i => by apply Fin.ext; have h := i.isLt; norm_num at h ⊢⟩
  | n+1 => (((Equiv.refl _).prodCongr (wordIndex n)).trans finProdFinEquiv).trans
      (finCongr (by rw [pow_succ,mul_comm]))

def choiceIndex : (n : ℕ) → Fin n.factorial ≃ ShuffleChoices n
  | 0 => ⟨fun _ => (),fun _ => ⟨0,by decide⟩,
      fun i => by apply Fin.ext; have h := i.isLt; norm_num at h ⊢,
      fun x => by cases x; rfl⟩
  | n+1 => ((finCongr (Nat.factorial_succ n)).trans finProdFinEquiv.symm).trans
      ((Equiv.refl _).prodCongr (choiceIndex n))

def blockIndex (D K : ℕ) : (Fin (D/K) × Fin K) ⊕ Fin (D%K) ≃ Fin D :=
  ((finProdFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv).trans
    (finCongr (by rw [mul_comm,Nat.div_add_mod]))

/-- Accept the full blocks of size K. The incomplete last block uses the fallback. -/
def decode (D K : ℕ) (i : Fin D) : Option (Fin K) :=
  match (blockIndex D K).symm i with
  | .inl p => some p.2
  | .inr _ => none

def width (K : ℕ) := (Nat.log 2 K).succ + 15

theorem width_enough (K : ℕ) : 10000*K ≤ 2^(width K) := by
  have h := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) K).le
  unfold width
  rw [pow_add]
  have h₁ := Nat.mul_le_mul_right (2^15) h
  norm_num at h₁
  omega

theorem perm_width (n : ℕ) : width n.factorial ≤ n^2 + 16 := by
  have h : n.factorial ≤ 2^(n^2) := by
    calc
      _ ≤ n^n := Nat.factorial_le_pow n
      _ ≤ (2^n)^n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = _ := by rw [← pow_mul,pow_two]
  have p := Nat.log_mono_right (b:=2) h
  rw [Nat.log_pow (by decide)] at p
  unfold width
  omega

noncomputable section
open scoped Classical

theorem sum_decode (D K : ℕ) (f : Fin K → ℝ) (fallback : ℝ) :
    (∑ i : Fin D, (decode D K i).elim fallback f) =
      (D/K:ℕ) * (∑ j, f j) + (D%K:ℕ) * fallback := by
  rw [← Equiv.sum_comp (blockIndex D K) (fun i => (decode D K i).elim fallback f)]
  simp [decode,Fintype.sum_sum_type,Fintype.sum_prod_type,nsmul_eq_mul]

def cappedMean (K : ℕ) (f : Fin K → ℝ) (fallback : ℝ) :=
  (∑ w : Word (width K), (decode (2^(width K)) K (wordIndex _ w)).elim fallback f) /
    (2:ℝ)^(width K)

theorem cappedMean_lower {K : ℕ} (pos : 0 < K) (f : Fin K → ℝ)
    (nonneg : ∀ i, 0 ≤ f i) {fallback : ℝ} (hf : 0 ≤ fallback) :
    (9999/10000:ℝ) * ((∑ i, f i)/K) ≤ cappedMean K f fallback := by
  let D := 2^(width K)
  have dpos : (0:ℝ) < D := by unfold D; positivity
  have kpos : (0:ℝ) < K := by exact_mod_cast pos
  have q : (D/K:ℕ)*(K:ℝ) + (D%K:ℕ) = D := by
    exact_mod_cast (by rw [mul_comm,Nat.div_add_mod] : D/K*K+D%K=D)
  have r : (D%K:ℕ) < K := Nat.mod_lt _ pos
  have b : (10000:ℝ)*K ≤ D := by exact_mod_cast width_enough K
  have a : (9999/10000:ℝ) ≤ ((D/K:ℕ)*(K:ℝ))/D := by
    rw [le_div_iff₀ dpos]
    linarith only [q,(show (D%K:ℕ) < (K:ℝ) by exact_mod_cast r),b]
  unfold cappedMean
  rw [Equiv.sum_comp (wordIndex (width K))
    (fun i => (decode (2^(width K)) K i).elim fallback f),sum_decode]
  rw [show (2:ℝ)^(width K) = (D:ℝ) by simp [D]]
  change _ ≤ ((D/K:ℕ)*(∑ i, f i) + (D%K:ℕ)*fallback)/(D:ℝ)
  calc
    _ ≤ (((D/K:ℕ)*(K:ℝ))/D)*((∑ i, f i)/K) :=
      mul_le_mul_of_nonneg_right a (div_nonneg (sum_nonneg fun i _ => nonneg i) kpos.le)
    _ = ((D/K:ℕ)*(∑ i, f i))/(D:ℝ) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg (D % K)) hf)) dpos.le

end
end MRCN.Split.FairBits
