import MRCN.PrecisionWindow

/-! # One pair of families for Theorems 1.5 and 7.5
The graph pair is chosen before the intermediate accuracy, polynomial
degree, drawing or bit budget. The endpoint uses the actual vertex count.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace MRCN.Template
open Record Slots Bypass Band
variable {h N : ℕ} {X : Type} [Fintype X]

/-- A positive error on the natural scale of the whole bypass tree. -/
def endpointError (h : ℕ) := 1 / (10^30 * scaleCost h (h+1))

/-- The exponent in the lower bound on bits, after absorbing the fixed
cost of recovering a line intersection from rational endpoints. -/
def bitExponent (h : ℕ) := 2^h / 2 - 7

/-- A specified attainable cutoff and a relative bound at all smaller
errors, in addition to both grid transitions and the full tradeoff. -/
def Profile (s : (X → Pt) → ℝ) (h : ℕ) (K : ℝ) : Prop :=
  Trade s h ∧ Transitions s h ∧
  (∃ d₀, Graph.gp d₀ ∧ K ≤ s d₀) ∧
  (∀ d, K ≤ s d → ∀ b, Grid d b → 2^bitExponent h ≤ b) ∧
  ∀ δ : ℝ, 0 ≤ δ → δ ≤ endpointError h →
    ∀ d, close s d δ → ∀ b, Grid d b → 2^bitExponent h ≤ b

private theorem endpoint_bits (large : 54 ≤ h) {b : ℕ} (w : 2^(2^h/2) < 22+48*b) :
    2^bitExponent h ≤ b := by
  have r : 32 ≤ 2^h := Nat.pow_le_pow_right (n:=2) (by decide) (show 5 ≤ h by omega)
  have e : 2^h/2 = bitExponent h + 7 := by unfold bitExponent; omega
  rw [e,pow_add] at w
  have : 0 < 2^bitExponent h := Nat.pow_pos (by decide)
  omega

private theorem profile_of_trade {s : (X → Pt) → ℝ} {K : ℝ}
    (large : 54 ≤ h) (lo : 2^h ≤ Fintype.card X) (hi : Fintype.card X ≤ 2^(2*h))
    (tr : Trade s h) (pos : ∀ d, 0 ≤ s d)
    (att : ∃ d₀, Graph.gp d₀ ∧ K ≤ s d₀)
    (hard : ∀ d, K ≤ s d → ∀ b, Grid d b → 2^(2^h/2) < 22+48*b) :
    Profile s h K := by
  refine ⟨tr,tr.transitions pos lo hi,att,?_,?_⟩
  · exact fun d score b grid => endpoint_bits large (hard d score b grid)
  · intro δ nn small d near b grid
    have hard := (tr (h+1) (by omega) le_rfl).1 δ nn small d near b grid
    rw [pow_succ,show 2^h*2/4 = 2^h/2 by omega] at hard
    exact endpoint_bits large hard

/-- Integer ceiling for the graph-order logarithm, using one extra bit
at powers of two. -/
def width (N : ℕ) := Nat.log 2 N + 1

private theorem error_le {δ : ℝ} (lo : 2^h ≤ N) (nn : 0 ≤ δ)
    (budget : 10^30 * δ * (width N : ℝ)^2 * ((2:ℝ)^h)^2 ≤ 1) :
    δ ≤ endpointError h := by
  have hl : (h:ℝ)+1 ≤ width N := by
    exact_mod_cast Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide : 1 < 2) lo)
  unfold endpointError scaleCost
  push_cast
  rw [le_div_iff₀ (by positivity)]
  have a := pow_le_pow_left₀ (by positivity) hl 2
  linarith only [budget,mul_le_mul_of_nonneg_left a
    (show (0:ℝ) ≤ 10^30 * δ * ((2:ℝ)^h)^2 by positivity)]

theorem plain_error {δ : ℝ} (lo : 2^h ≤ N) (sz : (2^h)^3 ≤ N^2) (nn : 0 ≤ δ)
    (budget : (10^30 * δ * (width N : ℝ)^2)^3 * (N:ℝ)^4 ≤ 1) :
    δ ≤ endpointError h := by
  apply error_le lo nn
  have a : ((2:ℝ)^h)^3 ≤ (N:ℝ)^2 := by exact_mod_cast sz
  have b := pow_le_pow_left₀ (by positivity) a 2
  have c := mul_le_mul_of_nonneg_left b
    (show (0:ℝ) ≤ (10^30 * δ * (width N : ℝ)^2)^3 by positivity)
  by_contra! bad
  have gt := pow_lt_pow_left₀ bad (by norm_num) (by decide : 3 ≠ 0)
  linarith only [gt,c,budget]

theorem heavy_error {δ : ℝ} (lo : 2^h ≤ N) (nn : 0 ≤ δ)
    (budget : 10^30 * δ * (width N : ℝ)^2 * (N:ℝ)^2 ≤ 1) :
    δ ≤ endpointError h := by
  apply error_le lo nn
  have a : (2:ℝ)^h ≤ N := by exact_mod_cast lo
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a 2)
    (by positivity)).trans budget

/-- Orders are unbounded as h grows. Plain and Heavy include the graph
simplicity, order estimates, and the heavy family's edge and weight bounds. -/
theorem same_families (h : ℕ) (large : 54 ≤ h) :
    ∃ B : Bank (capacity h), Plain B ∧ Heavy B ∧
      2^h ≤ USize B ∧ 2^h ≤ WSize B ∧
      (USize B)^2 ≤ 10^18 * (bitExponent h)^3 ∧ WSize B ≤ 210000 * bitExponent h ∧
      Profile (Precision.crossings (plainGraph B)) h (target (dense B)) ∧
      Profile (Weighted.score (heavyGraph B) (weights B)) h
        (Weighted.reference (light B) (whole (spec B) h)) := by
  obtain ⟨B,p,w,u,v⟩ := intermediate h
  obtain ⟨a,b⟩ := readers_lower B
  have r : 10^16 ≤ 2^h :=
    (show 10^16 ≤ (2:ℕ)^54 by decide).trans (Nat.pow_le_pow_right (by decide) large)
  have e : 2^h ≤ 4 * bitExponent h := by unfold bitExponent; omega
  have pn : (USize B)^2 ≤ 10^16 * (2^h)^3 := p.2.2.1
  have wn : WSize B ≤ 50037 * 2^h := w.2.2.1
  have pu : USize B ≤ 2^(2*h) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    apply pn.trans
    apply (Nat.mul_le_mul_right _ r).trans
    rw [← pow_mul, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have wu : WSize B ≤ 2^(2*h) := by
    rw [two_mul,pow_add]
    exact wn.trans (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨x,gx,ax,_⟩ := p.2.2.2
  obtain ⟨y,gy,ay,_⟩ := w.2.2.2.2.2
  have tol : Tolerance h h 0 := by simp [Tolerance]
  have c := Slots.small (original B)
  have layout := Slots.layout (original B)
  refine ⟨B,p,w,a,b,?_,by omega,profile_of_trade large a pu u (plain_pos B) ⟨x,gx,ax⟩ ?_,
    profile_of_trade large b wu v (heavy_pos B) ⟨y,gy,ay⟩ ?_⟩
  · have m := Nat.pow_le_pow_left e 3
    rw [mul_pow] at m
    omega
  · intro d score bits g
    apply plain_bits c layout (reversal B) le_rfl le_rfl tol d _ bits g
    rw [sub_zero,one_mul]
    exact score
  · intro d score bits g
    apply heavy_bits c (Slots.realized (original B)) layout le_rfl le_rfl tol d _ bits g
    rw [sub_zero,one_mul]
    exact score

end MRCN.Template
