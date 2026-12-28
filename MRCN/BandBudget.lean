import MRCN.UniversalGrid
import Mathlib.Data.Nat.Log
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace MRCN.Template
open Slots Bypass Record Lattice
variable {h K : ℕ} (B : Bank (capacity h))

def scaleCost (h k : ℕ) := ((2:ℝ)^h)^2 * (h+1:ℝ) * k
def errorAt (h k : ℕ) := 10^12 / scaleCost h k
def allowance (N k : ℕ) := 2^(4000*2^k) + 51*Nat.log 2 N

theorem plain_pos (x) : 0 ≤ Precision.crossings (plainGraph B) x :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mark_nn _) (by norm_num)

theorem heavy_pos (x) : 0 ≤ Weighted.score (heavyGraph B) (weights B) x :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (mark_nn _)) (by norm_num)

theorem upper_at {p : Plan h} {g : ℕ → Bool} (q : Compressed B K p g) (band : K ≤ h) :
    Both B (stockBits (capacity K)) (errorAt h (K+1)) := by
  let δ := errorAt h (K+1)
  have a : 0 < scaleCost h (K+1) := by unfold scaleCost;positivity
  have m := small_charts (capacity K)
  rcases le_total δ 1 with le|le
  · apply conditional_upper B q band m (div_nonneg (by norm_num) a.le) le
    unfold Enough
    have e : δ * scaleCost h (K+1) = 10^12 := div_mul_cancel₀ _ a.ne'
    unfold scaleCost at e
    push_cast at e
    change _ ≤ δ * _ * _ * _
    linarith only [e]
  · obtain ⟨C,e,u⟩ := small_chart B q.1 m
    obtain ⟨⟨y,v,_⟩,z,w,_⟩ := expand B q e u (le_refl _)
    have neg := sub_nonpos.mpr le
    exact ⟨⟨y,v,fun x => (mul_nonpos_of_nonpos_of_nonneg neg (plain_pos B x)).trans
      (plain_pos B y)⟩,⟨z,w,fun x => (mul_nonpos_of_nonpos_of_nonneg neg (heavy_pos B x)).trans
      (heavy_pos B z)⟩⟩

theorem final_bits {N : ℕ} (e : 2^h ≤ N) :
    Expansion.bits (allowanceBits h (stockBits (capacity K))) (54+3*h) ≤ allowance N (K+1) := by
  have log := Nat.le_log_of_pow_le (by decide : 1 < 2) e
  unfold Expansion.bits allowanceBits allowance
  rw [stock_formula,capacity]
  have p : 2 ≤ (2:ℕ)^(K+1) := by rw [pow_succ];have := Nat.lt_two_pow_self (n:=K);omega
  let r := 2306+1100*(2*2^(K+1))
  have u : 2^(r+12) ≤ (2:ℕ)^(4000*2^(K+1)) :=
    Nat.pow_le_pow_right (by decide) (by unfold r;omega)
  rw [pow_add] at u
  have t : 1 ≤ 2^r := Nat.one_le_pow _ _ (by decide)
  change 6+2*(17+6*max (9+3*2^r) (54+3*h))+5*(54+3*h) ≤ _
  omega

theorem readers_lower : 2^h ≤ USize B ∧ 2^h ≤ WSize B := by
  have p : (2^h)^3 ≤ (USize B)^2 := (plain_lower B).2.1
  refine ⟨?_,(heavy_lower B).2.1⟩
  by_contra! a
  have e := Nat.pow_lt_pow_left a (by decide : 2 ≠ 0)
  have r := Nat.pow_le_pow_right (Nat.one_le_pow h 2 (by decide)) (by decide : 2 ≤ 3)
  exact (not_lt_of_ge (r.trans p)) e
end MRCN.Template
