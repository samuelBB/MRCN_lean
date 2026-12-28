import MRCN.Tradeoff

/-! # The two transitions in coordinate precision
All logarithms are integer base two. An upper witness uses actual integer
coordinates. Lower bounds count denominators as well as numerators.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace MRCN.Template
open Record Lattice
variable {X : Type} [Fintype X] {h : ℕ} {s : (X → Pt) → ℝ}

omit [Fintype X] in
theorem grid_box {b : ℕ} {d : X → Pt} (g : Grid d b) (i : X) :
    Box (2^b) (d i) := by
  have aux {x : ℝ} (a : Height.small (2^b) x) : |x| ≤ 2^b := by
    obtain ⟨u,v,hv,hu,_,rfl⟩ := a
    rw [abs_div]
    exact (div_le_self (abs_nonneg _) (Height.one hv)).trans hu
  exact ⟨aux (g i).1,aux (g i).2⟩

/-- The two constants in the accuracy bounds do not depend on the
polynomial degree. Only the starting height depends on it. -/
def Window (s : (X → Pt) → ℝ) (h j lower upper : ℕ) : Prop :=
  (∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 / (2 * 10^30 * scaleCost h j) →
    ∀ d, close s d δ → ∀ b, Grid d b → lower < b) ∧
  ∃ d, Generic d ∧ (∀ i, Integral (d i) ∧ Box (2^upper) (d i)) ∧
    close s d (2 * 10^12 / scaleCost h j)

private theorem twice_le_pow (j : ℕ) : 2*j ≤ 2^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ]
    have := Nat.lt_two_pow_self (n := j)
    omega

private theorem amplify {j t D : ℕ} (a : D+24 ≤ j) (b : t < 2^(j+1)) :
    22 + 48 * 2^(D*t) ≤ 2^(2^(2*j)/4) := by
  have large : 8*(D+1) ≤ 2^j := by
    have w : D+1 ≤ 2^(j-3) :=
      (show D+1 ≤ j-3 by omega).trans Nat.lt_two_pow_self.le
    have e : 2^j = 2^(j-3)*8 := by
      conv => lhs; rw [show j = (j-3)+3 by omega, pow_add]
      rfl
    omega
  rw [pow_succ] at b
  have p := Nat.mul_le_mul_left D b.le
  have q := Nat.mul_le_mul_right (2^j) large
  have e : D*t + 7 ≤ 2^(2*j)/4 := by
    rw [two_mul, pow_add, Nat.le_div_iff_mul_le (by decide)]
    have big : 4 ≤ 2^j := by omega
    nlinarith
  have m := Nat.pow_le_pow_right (by decide : 0 < 2) e
  rw [pow_add] at m
  have : 0 < 2^(D*t) := Nat.pow_pos (by decide)
  omega

/-- For j = floor(log₂ t), use k = 2j and k = j−12 in the two halves
of the same tradeoff. This leaves an explicit factor of two in accuracy. -/
theorem Trade.window (tr : Trade s h) (pos : ∀ d, 0 ≤ s d)
    {t D lower upper : ℕ} (th : t ≤ h) (big : D+24 ≤ Nat.log 2 t)
    (low : lower ≤ 2^(D*t)) (up : 2^t + 51*Nat.log 2 (Fintype.card X) ≤ upper) :
    Window s h (Nat.log 2 t) lower upper := by
  let j := Nat.log 2 t
  change D+24 ≤ j at big
  have jt : j ≤ t := Nat.log_le_self _ _
  have a : 2^j ≤ t := Nat.pow_log_le_self _ (by omega)
  have b : t < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have room := (twice_le_pow j).trans a
  have jp : 0 < j := by omega
  have sc : 0 < scaleCost h j := by unfold scaleCost; positivity
  constructor
  · intro δ nn small d near bits g
    have eq : 10^30 * scaleCost h (2*j) = 2*10^30 * scaleCost h j := by
      unfold scaleCost
      push_cast
      ring
    have hard := (tr (2*j) (by omega) (by omega)).1 δ nn (by rw [eq]; exact small)
      d near bits g
    have := amplify big b
    omega
  · have kp : 0 < j-12 := by omega
    obtain ⟨d,gd,id',grid,near⟩ := (tr (j-12) kp (by omega)).2
    have size : allowance (Fintype.card X) (j-12) ≤ upper := by
      apply le_trans _ up
      apply Nat.add_le_add_right
      apply Nat.pow_le_pow_right (by decide)
      have e : 2^j = 2^(j-12)*4096 := by
        conv => lhs; rw [show j = (j-12)+12 by omega,pow_add]
        rfl
      omega
    have err : errorAt h (j-12) ≤ 2*10^12 / scaleCost h j := by
      have cp : 0 < scaleCost h (j-12) := by unfold scaleCost; positivity
      rw [errorAt, div_le_div_iff₀ cp sc]
      have le : (j:ℝ) ≤ 2*((j-12:ℕ):ℝ) := by exact_mod_cast (show j ≤ 2*(j-12) by omega)
      unfold scaleCost
      linarith only [mul_le_mul_of_nonneg_left le
        (show 0 ≤ ((2:ℝ)^h)^2 * (h+1:ℝ) by positivity)]
    refine ⟨d,gd,fun i => ⟨id' i,?_⟩,fun x => ?_⟩
    · have m := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) size
      exact ⟨(grid_box grid i).1.trans m,(grid_box grid i).2.trans m⟩
    · exact (mul_le_mul_of_nonneg_right (sub_le_sub_left err 1) (pos x)).trans (near x)

/-- At the triple logarithm of r = 2^h the upper drawing fits a polynomial
grid. At the double logarithm it uses linearly many bits. For any fixed D,
the respective lower sides exclude D log₂ N and N^D bits at large heights. -/
def Transitions (s : (X → Pt) → ℝ) (h : ℕ) : Prop :=
  let N := Fintype.card X
  ∀ D : ℕ, 2*D + 27 ≤ Nat.log 2 (Nat.log 2 h) →
    Window s h (Nat.log 2 (Nat.log 2 h)) (D * Nat.log 2 N) (52 * Nat.log 2 N) ∧
    Window s h (Nat.log 2 h) (N^D) (52*N)

theorem Trade.transitions (tr : Trade s h) (pos : ∀ d, 0 ≤ s d)
    (lo : 2^h ≤ Fintype.card X) (hi : Fintype.card X ≤ 2^(2*h)) :
    Transitions s h := by
  let N := Fintype.card X
  have hl : h ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) lo
  have hu : Nat.log 2 N ≤ 2*h := by
    have e := Nat.pow_log_le_self 2 (show N ≠ 0 from
      (lt_of_lt_of_le (Nat.pow_pos (by decide)) lo).ne')
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (e.trans hi)
  intro D big
  let t := Nat.log 2 h
  have tj : Nat.log 2 t ≤ t := Nat.log_le_self _ _
  change 2*D + 27 ≤ Nat.log 2 t at big
  constructor
  · apply tr.window pos (D := D+3) (Nat.log_le_self 2 h) (by change D+3+24 ≤ Nat.log 2 t; omega)
    · have u : h < 2^(t+1) := Nat.lt_pow_succ_log_self (by decide) _
      have r : D * Nat.log 2 N ≤ 2^D * 2^(t+2) := by
        apply Nat.mul_le_mul Nat.lt_two_pow_self.le
        rw [show t+2 = t+1+1 by omega,pow_succ]
        omega
      rw [← pow_add] at r
      apply r.trans
      apply Nat.pow_le_pow_right (by decide)
      nlinarith
    · have e : 2^t ≤ h := Nat.pow_log_le_self 2 (by
        have : t ≤ h := Nat.log_le_self _ _
        omega)
      change 2^t + 51 * Nat.log 2 N ≤ 52 * Nat.log 2 N
      omega
  · apply tr.window pos (D := 2*D) (le_refl h) (by omega)
    · have m := Nat.pow_le_pow_left hi D
      rwa [← pow_mul,show 2*h*D = 2*D*h by ring] at m
    · have := Nat.log_le_self 2 (Fintype.card X)
      omega

end MRCN.Template
