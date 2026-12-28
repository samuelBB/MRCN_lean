import MRCN.Ledger
set_option autoImplicit false
noncomputable section
namespace MRCN.Weighted
open Finset Record
variable {I V : Type} [Fintype I] [Fintype V] {D : Source.Raw I V} {h : ℕ}

theorem mass_bound (sz : Source.LinearSize D h) :
    mass (weights (table D) (fee D h)) ≤ 10^15*((2:ℝ)^h)^2*(h+1:ℝ) := by
  have low : (2:ℝ)^h ≤ ((2:ℝ)^h)^2*(h+1:ℝ) := by
    apply le_trans _ (le_mul_of_one_le_right (sq_nonneg _) (by simp))
    simpa [sq] using (le_mul_of_one_le_right (show 0 ≤ (2:ℝ)^h by positivity) (Size.leaf h))
  rw [weight_mass]
  linarith only [low,Size.leaf h,total_fees D sz.loads,light_cap D sz]

theorem relative (sz : Source.LinearSize D h)
    (d₀ : Node I V → Pt) (goal : reference (table D) (fee D h) ≤
      score (graph (table D)) (weights (table D) (fee D h)) d₀)
    {L : ℕ} (bits : Fintype.card (Node I V) < 2^L) {δ : ℝ} (nn : 0 ≤ δ)
    (tol : 10^20*δ*(Fintype.card (Node I V):ℝ)^2*(L:ℝ)^2 ≤ 1) :
    threshold D h ≤ (1-δ)*score (graph (table D)) (weights (table D) (fee D h)) d₀ := by
  have hn := (order sz).1
  have hl : h < L := (pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp (hn.trans_lt bits)
  have e : (h:ℝ)+1 ≤ (L:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hl
  have f : (2:ℝ)^h ≤ (Fintype.card (Node I V):ℝ) := by exact_mod_cast hn
  have base : 10^20*δ*((2:ℝ)^h)^2*(h+1:ℝ)^2 ≤ 1 := by
    apply le_trans _ tol
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) f 2)
      (by positivity)) (pow_le_pow_left₀ (by positivity) e 2) (by positivity) (by positivity)
  let w := weights (table D) (fee D h)
  let G := graph (table D)
  have cap : score G w d₀ ≤ (10^15*((2:ℝ)^h)^2*(h+1:ℝ))^2 := by
    rw [asSum]
    exact (bounds _ _).2.trans (pow_le_pow_left₀
      (show 0 ≤ mass w from sum_nonneg fun _ _ => Nat.cast_nonneg _) (mass_bound sz) _)
  have loss : δ * score G w d₀ ≤ risk h := by
    apply le_trans (mul_le_mul_of_nonneg_left cap nn)
    have t := mul_le_mul_of_nonneg_right base (show 0 ≤ risk h by unfold risk;positivity)
    unfold risk at *
    linarith only [t]
  change reference (table D) (fee D h) ≤ score G w d₀ at goal
  change reference (table D) (fee D h) - risk h ≤ (1-δ)*score G w d₀
  linarith only [goal,loss]

theorem plain {N e : ℕ} (p : 14 ≤ e) (n : N ≤ 100000*e) :
    ∃ k : ℕ, N ≤ 200000*k ∧ ∀ b : ℕ, 2^e < 22+48*b → 2^k ≤ b := by
  let k := e-7
  have t : e = k+7 := by omega
  refine ⟨k,by omega,?_⟩
  intro b hb
  rw [t,pow_add] at hb
  have a : 0 < (2:ℕ)^k := Nat.pow_pos (by decide)
  omega
end MRCN.Weighted
