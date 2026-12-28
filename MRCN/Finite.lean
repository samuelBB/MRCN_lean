import MRCN.Order
set_option autoImplicit false
noncomputable section
namespace MRCN.Size
open Bypass Graph Record
variable {I V : Type} [Fintype I] [Fintype V]
  {W : I → Row V} {owner : I → Option ℕ} {h : ℕ}

/-- No real powers or logarithms are needed. With N vertices and
L = floor(log₂ N)+1 the cubic inequality means
δ ≤ 10^(-27)/(N^(4/3) L²). Constants were chosen for slack. -/
theorem accuracy (c : Counts W owner h) (cv : (Fintype.card V:ℝ) ≤ 10000*2^h)
    (L : ℕ) (hL : Fintype.card (Vertex W) < 2^L) (δ : ℝ) (hn : 0 ≤ δ)
    (tol : (10^27*δ*(L:ℝ)^2)^3 * (Fintype.card (Vertex W):ℝ)^4 ≤ 1) :
    δ * target W ≤ budget (readers W) := by
  let N : ℝ := Fintype.card (Vertex W)
  let r := (2:ℝ)^h
  have order : r^3 ≤ N^2 := (order_band c cv).1
  have nn : 0 ≤ N := Nat.cast_nonneg _
  have one : 1 ≤ r := leaf h
  have rn : r ≤ N := by
    have u := mul_le_mul_of_nonneg_left one (sq_nonneg r)
    nlinarith only [order,u,one,nn]
  have hl : (h:ℝ)+1 ≤ L := by
    have e : (2:ℝ)^h < (2:ℝ)^L := rn.trans_lt (by unfold N;exact_mod_cast hL)
    have f := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp e
    exact_mod_cast (Nat.succ_le_of_lt f)
  have u : (10^27*δ*(L:ℝ)^2*r^2)^3 ≤ 1 := by
    rw [mul_pow, show (r^2)^3 = (r^3)^2 by ring]
    apply le_trans _ tol
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change (r^3)^2 ≤ N^4
    rw [show N^4 = (N^2)^2 by ring]
    exact pow_le_pow_left₀ (by positivity) order 2
  have v : 10^27*δ*(L:ℝ)^2*r^2 ≤ 1 := by
    by_contra! e
    exact (one_lt_pow₀ e (by decide : (3:ℕ) ≠ 0)).not_ge u
  have w := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hl 2) (show (0:ℝ) ≤ 10^27*δ by positivity))
    (sq_nonneg r)).trans v
  apply le_trans _ (budget_range c).1
  apply (mul_le_mul_of_nonneg_left (threshold_upper c) hn).trans
  dsimp [r] at w
  linarith only [mul_le_mul_of_nonneg_right w (sq_nonneg ((2:ℝ)^h))]

theorem exponent (c : Counts W owner h) (cv : (Fintype.card V:ℝ) ≤ 10000*2^h)
    (pos : 1 ≤ h) :
    (Fintype.card (Vertex W))^2 ≤ 10^17 * ((7*2^h)/8)^3 := by
  have e : 2 ≤ (2:ℕ)^h := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) pos
  have f : 2^h ≤ 2 * ((7*2^h)/8 : ℕ) := by omega
  have g : Fintype.card (Vertex W)^2 ≤ 10^16 * ((2:ℕ)^h)^3 := by
    exact_mod_cast (order_band c cv).2
  apply g.trans
  have u := Nat.pow_le_pow_left f 3
  rw [mul_pow] at u
  omega

/-- Finite unweighted precision theorem. The input is discrete wiring,
size data and a strict source realization. There is no geometric recovery
hypothesis, assumed bound on a span, or assumed defect inequality. -/
theorem unweighted [Nonempty I] (c : Counts W owner h)
    (cv : (Fintype.card V:ℝ) ≤ 10000*2^h) (pos : 1 ≤ h)
    (p m : V) (flip : I → Bool) (layout : Layout (sheet W owner flip) h)
    (valid : ∀ i, Valid (W i) p m) (source : ∃ z, Realizes W z)
    (L : ℕ) (hL : Fintype.card (Vertex W) < 2^L)
    (δ : ℝ) (hn : 0 ≤ δ) (hd : δ ≤ 1)
    (tol : (10^27*δ*(L:ℝ)^2)^3 * (Fintype.card (Vertex W):ℝ)^4 ≤ 1) :
    (∃ d : Vertex W → Pt, gp d ∧ target W ≤ properCount W p m d) ∧
    ∃ e : ℕ, Fintype.card (Vertex W)^2 ≤ 10^17*e^3 ∧
      ∀ d : Vertex W → Pt, (∀ d' : Vertex W → Pt, gp d' →
        (1-δ)*properCount W p m d' ≤ properCount W p m d) →
      ∀ bits, Grid d bits → 2^e < 22+48*bits := by
  have hb := (show (0:ℝ) < (2^h)^2 by positivity).trans_le (budget_range c).1
  exact ⟨attainable W p m valid source,_,exponent c cv pos,fun d near bits grid =>
    relative_bits W p m owner flip h layout valid (fun i => (widths (c.widths i)).1)
      _ rfl hb (charged_price c) source d δ hd (accuracy c cv L hL δ hn tol) near bits grid⟩
end MRCN.Size
