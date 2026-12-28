import MRCN.Bypass
set_option autoImplicit false
namespace MRCN.Bypass

/-- Root terms plus the two identical child costs. -/
noncomputable def sqrtCost : ℕ → ℝ
  | 0 => 2
  | h+1 => 2*Real.sqrt (2^(h+1)) + 2*sqrtCost h

theorem sqrtBound (h : ℕ) :
    sqrtCost h + 6*Real.sqrt (2^h) ≤ 8*2^h := by
  induction h with
  | zero => norm_num [sqrtCost]
  | succ n ih =>
    have g : Real.sqrt (2:ℝ) ≤ 3/2 := by rw [Real.sqrt_le_iff]; norm_num
    rw [sqrtCost,pow_succ,Real.sqrt_mul (by positivity)]
    linarith only [ih,mul_le_mul_of_nonneg_left g (Real.sqrt_nonneg ((2:ℝ)^n))]

theorem linear_sqrt (h : ℕ) : sqrtCost h ≤ 8*2^h := by
  linarith [sqrtBound h,Real.sqrt_nonneg ((2:ℝ)^h)]

/- A path carries a double exponential; its intermediate values need
not be graph coordinates. -/
variable {h : ℕ} {gone : ℕ → Bool} (x : ℕ → ℝ)
def Squares (h : ℕ) (gone : ℕ → Bool) (x : ℕ → ℝ) :=
  ∀ i j, Arc h i j → gone i = false → gone j = false → (x i)^2 < x j

theorem path_growth (sq : Squares h gone x) {i j d : ℕ} (p : Path h gone i j d)
    (hi : 0 ≤ x i) : x i ^ (2^d) < x j := by
  induction p with
  | edge a e f => simpa using sq _ _ a e f
  | @append i j l u v _ _ hp hq =>
    have e := hp hi
    have g : 0 ≤ x i ^ (2^u) := pow_nonneg hi _
    rw [pow_add, pow_mul]
    exact lt_of_le_of_lt (pow_le_pow_left₀ g e.le _) (hq (g.trans e.le))

theorem growth (sq : Squares h gone x) (start : 2 < x 0)
    (cost : loss h gone < 2^h) :
    (2:ℝ)^(2^(2^h-2*loss h gone : ℕ) : ℕ) < x (last h) := by
  obtain ⟨d,p,hp⟩ := survive h gone cost
  have e : 2^h-2*loss h gone ≤ d := by omega
  have f := path_growth x sq p (by linarith)
  exact lt_of_le_of_lt ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (Nat.pow_le_pow_right (by decide : (2:ℕ)>0) e)).trans
    (pow_le_pow_left₀ (by norm_num) start.le _)) f

/-- Geometric interfaces: recovered axis ratio (x ≤ span²),
and height estimate (span ≤ 2^11 H^24) with H ≤ 2^bits. -/
theorem bit_cost (sq : Squares h gone x) (start : 2 < x 0)
    (cost : loss h gone < 2^h) (bits : ℕ) (span H : ℝ)
    (hx : x (last h) ≤ span^2) (hs : 0 ≤ span)
    (hg : span ≤ 2^11*H^24) (hn : 0 ≤ H) (hb : H ≤ 2^bits) :
    2^(2^h-2*loss h gone) < 22+48*bits := by
  have e : span ≤ (2:ℝ)^(11+bits*24) := by
    rw [pow_add,pow_mul]
    exact hg.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hb 24) (by norm_num))
  have g := (growth x sq start cost).trans_le (hx.trans (pow_le_pow_left₀ hs e 2))
  rw [← pow_mul,pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)] at g
  omega

/-- The explicit budget used in Theorem 1.5, without asymptotic notation.
The bridge from failed geometric rows to charges is a hypothesis. -/
theorem budget_to_bits (sq : Squares h gone x) (start : 2 < x 0)
    (B : ℝ) (hB : 0 < B) (paid : 32*B*(loss h gone : ℝ) ≤ (2:ℝ)^h*(B+B))
    (bits : ℕ) (span H : ℝ) (hx : x (last h) ≤ span^2) (hs : 0 ≤ span)
    (hg : span ≤ 2^11*H^24) (hn : 0 ≤ H) (hb : H ≤ 2^bits) :
    2^((7*2^h)/8) < 22+48*bits := by
  have a : (16:ℝ) * loss h gone ≤ 2^h :=
    le_of_mul_le_mul_left (by linarith only [paid]) hB
  have b : 16*loss h gone ≤ 2^h := by exact_mod_cast a
  have p : 0 < (2:ℕ)^h := Nat.pow_pos (by decide)
  have c := bit_cost x sq start (by omega) bits span H hx hs hg hn hb
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) c
end MRCN.Bypass
