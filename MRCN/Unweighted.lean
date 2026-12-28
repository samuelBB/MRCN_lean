import MRCN.Simultaneous
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace MRCN.Precision
open Record Graph Source Size

/-- Crossing count of an arbitrary finite edge list, independent of the encoding. -/
def crossings {V E : Type} [Fintype E] (G : E → V × V) (d : V → Pt) : ℝ :=
  (∑ i, ∑ j, mark (Proper (d (G i).1) (d (G i).2) (d (G j).1) (d (G j).2))) / 2

theorem absorb {N e : ℕ} (p : 14 ≤ e) (n : N^2 ≤ 10^17*e^3) :
    ∃ k : ℕ, N^2 ≤ 10^18*k^3 ∧ ∀ b : ℕ, 2^e < 22+48*b → 2^k ≤ b := by
  let k := e-7
  have t : e = k+7 := by omega
  have u := Nat.pow_le_pow_left (show e ≤ 2*k by omega) 3
  rw [mul_pow] at u
  refine ⟨k,by omega,?_⟩
  intro b hb
  rw [t,pow_add] at hb
  have a : 0 < (2:ℕ)^k := Nat.pow_pos (by decide)
  omega

/-- Unweighted Theorem 1.5, including the attainable threshold. No diagram,
table, incidence, growth, or realization hypotheses. The comparison with
one specific drawing d₀ suffices, hence comparison with the optimum does too. -/
theorem unweighted (bound : ℕ) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : E → V × V),
      let N := Fintype.card V
      Simple G ∧ bound < N ∧
      ∃ (k : ℕ) (K : ℝ) (d₀ : V → Pt), N^2 ≤ 10^18*k^3 ∧ gp d₀ ∧
        K ≤ crossings G d₀ ∧
        (∀ (d : V → Pt) (b : ℕ), Grid d b → K ≤ crossings G d → 2^k ≤ b) ∧
        ∀ L : ℕ, N < 2^L → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
          (10^27*δ*(L:ℝ)^2)^3 * (N:ℝ)^4 ≤ 1 →
          ∀ d : V → Pt, (1-δ)*crossings G d₀ ≤ crossings G d →
            ∀ b, Grid d b → 2^k ≤ b := by
  let h := bound+4
  obtain ⟨A⟩ := Model.atlas h
  let D := Slots.data A
  obtain ⟨f,simple,order,⟨d₀,gp₀,att⟩,_⟩ := Slots.produce A (by unfold h;omega)
  let W := rows D h f
  let G := ends W D.p D.m
  have c := Slots.small A
  have cc := counts c f
  have big : 16 ≤ (2:ℕ)^h :=
    Nat.pow_le_pow_right (n:=2) (by decide) (show 4 ≤ h by unfold h;omega)
  obtain ⟨k,kn,kb⟩ := absorb (by omega) (exponent cc c.labels (by unfold h;omega))
  let K := target W - budget (Source.total D)
  have get (d : Vertex W → Pt) (b : ℕ) (grid : Grid d b) (score : K ≤ crossings G d) :
      2^k ≤ b := kb b (source_bits c (Slots.layout A) f d score b grid)
  have lb : bound < 2^h := lt_trans (by unfold h;omega) (Nat.lt_two_pow_self (n:=h))
  change target W ≤ crossings G d₀ at att
  have br : 0 ≤ budget (Source.total D) := by
    have t := (budget_range cc).1
    rw [reader_count] at t
    exact (sq_nonneg _).trans t
  refine ⟨Vertex W,Label W,inferInstance,inferInstance,G,simple,lb.trans_le order,
    k,K,d₀,kn,gp₀,(sub_le_self _ br).trans att,get,?_⟩
  intro L l δ nn le tol d near b grid
  have acc := accuracy cc c.labels L l δ nn tol
  rw [reader_count] at acc
  apply get d b grid
  exact (show K ≤ (1-δ)*target W by unfold K W D;linarith only [acc]).trans
    ((mul_le_mul_of_nonneg_left att (sub_nonneg.mpr le)).trans near)
end MRCN.Precision
