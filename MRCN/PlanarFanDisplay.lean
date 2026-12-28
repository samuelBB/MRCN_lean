import MRCN.PlanarPaths
import MRCN.PlanarConstants

/-!
# The displayed fan terms bound every convex order (Theorem 3.7)

The bound is separately sharp for each fan. Source edges and crossings
between the two fans are outside the score here.
-/
set_option autoImplicit false
namespace MRCN.Planar.Bundle
open Finset
variable {I P : Type} [Fintype I] [DecidableEq I] [Fintype P]

private theorem twiceChoose (n : ℕ) : 2 * n.choose 2 + n = n * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [McGarvey.choose_two_succ]
    nlinarith

def mass (g : P → I) (i : I) := Fintype.card (Fiber g i)

theorem collapse (g : P → I) (f : I → ℕ) :
    (∑ p, f (g p)) = ∑ i, mass g i * f i := by
  rw [← Fintype.sum_fiberwise g (fun p => f (g p))]
  refine sum_congr rfl fun i _ => ?_
  have h (p : Fiber g i) : g p.val = i := p.property
  simp only [h,sum_const,card_univ,smul_eq_mul,mass,Fiber]

theorem mass_sum (g : P → I) : (∑ i, mass g i) = Fintype.card P := by
  simpa using (collapse g (fun _ => 1)).symm

def different (g : P → I) := ∑ p, ∑ q, if g p ≠ g q then 1 else 0

private theorem diff_eq (g : P → I) :
    different g = ∑ i, ∑ j, if i = j then 0 else mass g i * mass g j := by
  rw [different, collapse g (fun i => ∑ q, if i ≠ g q then 1 else 0)]
  refine sum_congr rfl fun i _ => ?_
  rw [collapse g (fun j => if i ≠ j then 1 else 0), mul_sum]
  exact sum_congr rfl fun j _ => by by_cases h : i = j <;> simp [h]

private theorem base (g : P → I) :
    withinCap g + different g = 2 * (Fintype.card P).choose 2 := by
  have row (i : I) :
      mass g i * (mass g i - 1) + (∑ j, if i = j then 0 else mass g i * mass g j) +
        mass g i = mass g i * Fintype.card P := by
    have diag : mass g i * (mass g i - 1) + mass g i = mass g i * mass g i := by
      cases mass g i <;> simp [mul_add]
    rw [add_right_comm, diag, ← mass_sum g, mul_sum]
    rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add univ (fun j =>
      mass g i * mass g j) (mem_univ i)]
    simp only [if_true,add_zero]
    rw [add_comm]
    exact congrArg (· + _) (sum_congr rfl fun j hj => if_neg (mem_erase.mp hj).1.symm)
  have h := sum_congr (s₁ := univ) rfl fun i _ => row i
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, mass_sum] at h
  rw [diff_eq]
  exact Nat.add_right_cancel (h.trans (twiceChoose _).symm)

theorem cap_eq (g : P → I) (o : I) :
    withinCap g + limit (mass g) o =
      2 * ((Fintype.card P).choose 2 + mass g o * (Fintype.card P - mass g o)) +
        different g := by
  have t : tally (mass g) (fun _ _ => 2) = different g * 2 := by
    rw [diff_eq,tally,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun j _ => by split <;> simp
  rw [limit,t,mass_sum,mul_add,← mul_assoc]
  have h := base g
  omega

/-- Keep the unbounded block labels used by PlanarCount in the statement. -/
theorem display {n t o : ℕ} (b : Fin n → ℕ) (top : ∀ p, b p ≤ t) (ho : o ≤ t)
    (pos : ∀ i, i ≤ t → 0 < sz b i) (heavy : n < 2 * sz b o)
    (z : ℕ) (d : Fin n → ℕ) (v : ℕ → ℕ) :
    (∑ p, ∑ q, count z (d p) (v (b p)) (d q) (v (b q))) ≤
      2 * (n.choose 2 + sz b o * (n - sz b o)) +
        ∑ p, ∑ q, if b p ≠ b q then 1 else 0 := by
  let g : Fin n → Fin (t+1) := fun p => ⟨b p, Nat.lt_succ_of_le (top p)⟩
  let u : Fin (t+1) := ⟨o, Nat.lt_succ_of_le ho⟩
  have m (i : Fin (t+1)) : mass g i = sz b i.val := by
    unfold mass Fiber sz
    rw [Fintype.card_subtype, card_filter]
    exact sum_congr rfl fun p _ => if_congr Fin.ext_iff rfl rfl
  have hp (i) : 0 < mass g i := by rw [m]; exact pos _ (Nat.le_of_lt_succ i.isLt)
  have hd : (∑ i, mass g i) < 2 * mass g u := by
    rw [mass_sum,Fintype.card_fin,m]
    exact heavy
  have le := (paths (g := g) (K := 1) (by decide) hp hd
    (fun i => (one_mul (mass g i)).symm) z d (fun i => v i.val)).1
  rw [one_pow,one_mul,cap_eq,Fintype.card_fin,m] at le
  have diff : different g = ∑ p, ∑ q, if b p ≠ b q then 1 else 0 := by
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ =>
      if_congr (not_congr Fin.ext_iff) rfl rfl
  rw [diff] at le
  exact le

open Red
variable {r K : ℕ}

/-- All position-fan path pairs in an arbitrary convex order. -/
theorem position_le (arcs : List (Fin r × Fin r)) (kp : 0 < K)
    (z : ℕ) (d : Fin (na K arcs) → ℕ) (v : ℕ → ℕ) :
    (∑ p, ∑ q, count z (d p) (v (bA K arcs p)) (d q) (v (bA K arcs q))) ≤
      2 * GA (bA K arcs) + TTA (bA K arcs) := by
  have pos (i : ℕ) (hi : i ≤ Ln arcs) : 0 < sz (bA K arcs) i := by
    cases i with
    | zero => rw [szA_zero]; exact Nat.mul_pos kp (Nat.succ_pos _)
    | succ i => rw [szA_succ K arcs i hi]; exact Nat.mul_pos kp (by omega)
  have heavy : na K arcs < 2 * sz (bA K arcs) 0 := by
    rw [szA_zero,na]
    nlinarith
  have le := display _ (bA_le_top K arcs) (Nat.zero_le _) pos heavy z d v
  rw [szA_zero] at le
  rw [GA_eq _ _ (Nat.le_add_right _ _) (bA_zero K arcs)]
  exact le

/-- All symbol-fan path pairs in an arbitrary convex order. -/
theorem symbol_le (r : ℕ) (kp : 0 < K)
    (z : ℕ) (d : Fin (nb r K) → ℕ) (v : ℕ → ℕ) :
    (∑ p, ∑ q, count z (d p) (v (bB r K p)) (d q) (v (bB r K q))) ≤
      2 * GB r (bB r K) + TTB (bB r K) := by
  have pos (i : ℕ) (hi : i ≤ r) : 0 < sz (bB r K) i := by
    rcases lt_or_eq_of_le hi with h|h
    · rw [szB_lt K kp i h]; exact kp
    · rw [h,szB_top K kp]; exact Nat.mul_pos kp (Nat.succ_pos _)
  have heavy : nb r K < 2 * sz (bB r K) r := by
    rw [szB_top K kp,nb]
    nlinarith
  have le := display _ (bB_le r K) le_rfl pos heavy z d v
  rw [szB_top K kp] at le
  rw [GB_eq _ _ _ (Nat.le_add_left _ _) (bB_dummy r K kp)]
  exact le

end MRCN.Planar.Bundle
