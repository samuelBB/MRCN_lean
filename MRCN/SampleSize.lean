import MRCN.Contact
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace MRCN.Sample

def exponent (n : ℕ) := 2^(2*(5*n+1)+4)

theorem height {n r m : ℕ} (nr : r ≤ 2^(5*n+1)) (nm : m ≤ n^3) :
    (Nat.factorial r:ℝ)*((m:ℝ)*128+1)^r < (2:ℝ)^exponent n := by
  let l := 5*n+1
  have c : m*128+1 ≤ 2^(l+l+5) := by
    by_cases z : n = 0
    · subst n;norm_num [l] at *
      omega
    have f : m ≤ 2^(n*3) := by
      rw [pow_mul]
      exact nm.trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _)
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show n*3+8 ≤ l+l+5 by unfold l;omega))
    rw [pow_add]
    have e : 1 ≤ (2:ℕ)^(n*3) := Nat.one_le_pow _ _ (by decide)
    omega
  have p : r*(m*128+1) ≤ 2^(l+(l+l+5)) := by
    rw [pow_add]
    exact Nat.mul_le_mul nr c
  have k : l+(l+l+5) < 2^(l+4) := by
    rw [pow_add]
    have e : l < 2^l := Nat.lt_two_pow_self
    omega
  have d : (l+(l+l+5))*r < exponent n := by
    change _ < 2^(2*l+4)
    rw [show 2*l+4 = l+4+l by omega,pow_add]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ nr)
      (Nat.mul_lt_mul_of_pos_right k (by positivity))
  have u : Nat.factorial r*(m*128+1)^r < 2^exponent n := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.factorial_le_pow r))
    rw [← mul_pow]
    apply lt_of_le_of_lt (Nat.pow_le_pow_left p _)
    rw [← pow_mul]
    exact pow_lt_pow_right₀ (by decide) d
  exact_mod_cast u

variable {U E : Type} [DecidableEq U] [Fintype U] [Fintype E] (P : E → Sensor U)

/-- Bounded-margin sample for any unit-feasible family of tests.
The penalty parameter is allowed to depend on the input witness w;
the output bound is independent of it. -/
theorem sample {n : ℕ} (nu : Fintype.card U ≤ n) (ne : Fintype.card E ≤ n^3)
    (w : U → ℝ) (ok : ∀ e, 1 ≤ (P e).eval w) :
    ∃ z : U → ℝ, (∀ i, |z i| ≤ (2:ℝ)^exponent n) ∧ (∀ e, 1/2 ≤ (P e).eval z) := by
  classical
  let B := (2:ℝ)^exponent n
  let r := Fintype.card (Basis U)
  have a : 1 < B := one_lt_pow₀ (by norm_num) (by unfold exponent;positivity)
  have u : r ≤ 2^(5*n+1) := basis_bound.trans (Nat.pow_le_pow_right (by decide) (by omega))
  let t := B*(energy w+1)^r + 4*energy w + 1
  have v := energy_nn w
  have l : 0 ≤ B*(energy w+1)^r := by unfold B;positivity
  have tp : 0 < t := by unfold t;linarith
  obtain ⟨z,m,b⟩ := minimum P t tp w ok
  refine ⟨z,fun i => ?_,margin P t tp (by unfold t;linarith) b⟩
  have d := pow_le_pow_left₀ (abs_nonneg _) (inside P t tp b i) r
  apply le_of_lt
  apply stationary_box (stationary P z tp m) (by simp) i a (height u ne)
  exact (mul_le_mul_of_nonneg_left d (zero_le_one.trans a.le)).trans
    (show B*(energy w+1)^r ≤ t by unfold t;linarith)
end MRCN.Sample
