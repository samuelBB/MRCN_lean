import MRCN.CutAscent

set_option autoImplicit false
noncomputable section
namespace MRCN.Split.Ascent
open Finset
open scoped Classical

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] (G : I → Pair X)

def toggle (i : X) : Equiv.Perm (X → Bool) :=
  let f := fun (c : X → Bool) (j : X) => if j = i then !(c j) else c j
  have inv : Function.Involutive f := by
    intro c
    ext j
    by_cases h : j = i <;> simp [f,h]
  ⟨f,f,inv,inv⟩

theorem half_cut (simple : ∀ i, (G i).1 ≠ (G i).2) :
    Fintype.card I ≤ 2 * mc G := by
  let f := fun i (c : X → Bool) => tick (c (G i).1 ≠ c (G i).2)
  have pair (i : I) : 2 * (∑ c, f i c) = Fintype.card (X → Bool) := by
    rw [two_mul]
    have eq := Equiv.sum_comp (toggle (G i).1) (f i)
    calc
      _ = ∑ c, (f i (toggle (G i).1 c) + f i c) := by rw [sum_add_distrib,eq]
      _ = _ := by
        have one (c : X → Bool) : f i (toggle (G i).1 c) + f i c = 1 := by
          simp only [f,toggle,Equiv.coe_fn_mk,if_pos rfl,if_neg (simple i).symm]
          cases c (G i).1 <;> cases c (G i).2 <;> simp [tick]
        simp [one]
  have h := sum_le_sum (s := univ) fun c _ => le_mc G c
  change (∑ c, ∑ i, f i c) ≤ _ at h
  rw [sum_comm,sum_const,card_univ,smul_eq_mul] at h
  have d := Nat.mul_le_mul_left 2 h
  rw [mul_sum] at d
  simp only [pair,sum_const,card_univ,smul_eq_mul] at d
  rw [show 2 * (Fintype.card (X → Bool)*mc G) = 2 * mc G * Fintype.card (X → Bool) by ring] at d
  exact le_of_mul_le_mul_right d Fintype.card_pos

/-- Bins may repeat according to integer weights. A digit indexes one copy. -/
def digits (T d : ℕ) : Fin (T^d) ≃ (Fin d → Fin T) :=
  (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin d → Fin T) = T^d)).symm

def finiteMean {T d : ℕ} (answer : (Fin d → Fin T) → X → Bool) : ℝ :=
  (∑ j, (cut G (answer j) : ℝ)) / (T:ℝ)^d

theorem one_draw {T d : ℕ} (pos : 0 < T) (answer : (Fin d → Fin T) → X → Bool) :
    (9999/10000:ℝ) * finiteMean G answer ≤
      FairBits.cappedMean (T^d) (fun j => cut G (answer (digits T d j))) 0 := by
  have h := FairBits.cappedMean_lower (K := T^d) (by positivity)
    (fun j => (cut G (answer (digits T d j)) : ℝ)) (fun _ => Nat.cast_nonneg _) (le_refl 0)
  rw [Equiv.sum_comp (digits T d) (fun j => (cut G (answer j) : ℝ)),Nat.cast_pow] at h
  exact h

theorem capped_ratio {T d : ℕ} (pos : 0 < T) (answer : (Fin d → Fin T) → X → Bool)
    (simple : ∀ i, (G i).1 ≠ (G i).2)
    (ideal : ℝ) (gw : 0.87856 * (scoreV G (solve G) : ℝ) ≤ ideal)
    (rounding : ideal - Fintype.card I / (10000:ℝ) ≤ finiteMean G answer) :
    0.8780964695712 * (mc G : ℝ) ≤
      FairBits.cappedMean (T^d) (fun j => cut G (answer (digits T d j))) 0 := by
  obtain ⟨c,hc⟩ := best G
  have asc := solve_bound G c
  rw [hc] at asc
  have a : (mc G : ℝ) ≤ (scoreV G (solve G) : ℝ) + Fintype.card I / (10000:ℝ) := by
    have r := (Rat.cast_le (K := ℝ)).mpr asc
    push_cast at r
    exact r
  have half : (Fintype.card I : ℝ) ≤ 2 * mc G := by exact_mod_cast half_cut G simple
  exact le_trans (by linarith only [gw,rounding,a,half]) (one_draw G pos answer)

end MRCN.Split.Ascent
