import MRCN.PlanarJoint

/-! # Forcing both fans on the same tuple (Theorem 3.7) -/
set_option autoImplicit false
namespace MRCN.Planar.Bundle
open Finset
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  (ρ : V → ℕ) (a : I → ℕ) (b : J → ℕ) (w : I → ℕ) (u : J → ℕ)
  (D : I ⊕ J → V)

def opposite (i : I) (j : J) :=
  legs ρ .y (D (.inl i)) (.a (a i)) .x (D (.inr j)) (.b (b j))

def across := ∑ i, ∑ j, w i * u j * opposite ρ a b D i j

def firstScore := score w (ρ .y) (fun i => ρ (D (.inl i))) (fun i => ρ (.a (a i)))
def secondScore := score u (ρ .x) (fun j => ρ (D (.inr j))) (fun j => ρ (.b (b j)))

theorem split_representatives :
    representatives ρ centers (terminals a b) (Sum.elim w u) D =
      firstScore ρ a w D + secondScore ρ b u D + 2 * across ρ a b w u D := by
  have rev (j : J) (i : I) :
      u j * w i * legs ρ .x (D (.inr j)) (.b (b j)) .y (D (.inl i)) (.a (a i)) =
      w i * u j * opposite ρ a b D i j := by
    rw [mul_comm (u j),legs_swap]; rfl
  simp only [representatives,tally,Fintype.sum_sum_type,centers,terminals,Sum.elim_inl,
    Sum.elim_inr,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,if_false,
    legs_same,rev,sum_add_distrib,firstScore,secondScore,score,across,two_mul]
  rw [sum_comm (f := fun j i => w i * u j * opposite ρ a b D i j)]
  ac_rfl

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem opposite_le (i : I) (j : J) : opposite ρ a b D i j ≤ 4 := by
  have unit (e f) : hit ρ e f ≤ 1 := by
    unfold hit
    cases Split.crossRanks _ _ _ _ <;> decide
  unfold opposite legs
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (unit _ _) (unit _ _))
    (unit _ _)) (unit _ _)

omit [DecidableEq I] [DecidableEq J] in
theorem across_bound (pw : ∀ i, 0 < w i) (pu : ∀ j, 0 < u j) :
    across ρ a b w u D ≤ (∑ i, w i) * (∑ j, u j) * 4 ∧
    (across ρ a b w u D = (∑ i, w i) * (∑ j, u j) * 4 →
      ∀ i j, opposite ρ a b D i j = 4) := by
  have h (i : I) (j : J) (_ : j ∈ univ) :=
    Nat.mul_le_mul_left (w i * u j) (opposite_le ρ a b D i j)
  have row (i : I) (_ : i ∈ univ) := sum_le_sum (h i)
  have total : (∑ i, w i) * (∑ j, u j) * 4 = ∑ i, ∑ j, w i * u j * 4 := by
    simp only [sum_mul,mul_sum]
    exact sum_comm
  rw [total]
  refine ⟨sum_le_sum row, fun eq i j => ?_⟩
  have ri := (sum_eq_sum_iff_of_le row).mp eq i (mem_univ _)
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pw i) (pu j))
    ((sum_eq_sum_iff_of_le (h i)).mp ri j (mem_univ _))

def ceiling (o : I) (p : J) :=
  limit w o + limit u p + 2 * ((∑ i, w i) * (∑ j, u j) * 4)

def Saturated (o : I) (p : J) : Prop :=
  firstScore ρ a w D = limit w o ∧ secondScore ρ b u D = limit u p ∧
    ∀ i j, opposite ρ a b D i j = 4

variable {w u} {o : I} {p : J}
  (pw : ∀ i, 0 < w i) (pu : ∀ j, 0 < u j)
  (hw : (∑ i, w i) < 2 * w o) (hu : (∑ j, u j) < 2 * u p)

include pw pu hw hu in
theorem both_gap :
    let R := representatives ρ centers (terminals a b) (Sum.elim w u) D
    R ≤ ceiling w u o p ∧ (R + 2 ≤ ceiling w u o p ∨ Saturated ρ a b w u D o p) := by
  dsimp only
  rw [split_representatives,ceiling]
  have ha : firstScore ρ a w D ≤ limit w o := (fan w o pw hw _ _ _).1
  have hb : secondScore ρ b u D ≤ limit u p := (fan u p pu hu _ _ _).1
  obtain ⟨hc,all⟩ := across_bound ρ a b w u D pw pu
  refine ⟨by omega, ?_⟩
  by_cases A : firstScore ρ a w D = limit w o
  · by_cases B : secondScore ρ b u D = limit u p
    · rcases hc.eq_or_lt with h|h
      · exact .inr ⟨A,B,all h⟩
      · left; omega
    · have : secondScore ρ b u D + 2 ≤ limit u p := gap pu hu B
      left; omega
  · have : firstScore ρ a w D + 2 ≤ limit w o := gap pw hw A
    left; omega

variable {P : Type} [Fintype P] {L K : ℕ} (src : Fin L → V × V)
  (g : P → I ⊕ J) (d : P → V)

include pw pu hw hu in
/-- Any excess E over the displayed fan subtotal must come from the
sources on a single tuple attaining every representative fan bound. -/
theorem force_joint (sizes : ∀ i, mass g i = K * Sum.elim w u i)
    (large : 2 * L * ((∑ i, w i) + ∑ j, u j) + L.choose 2 < K)
    (E : ℕ) (reaches : withinCap g + K^2 * ceiling w u o p + E ≤
      joint ρ src g centers (terminals a b) d) :
    ∃ r : ∀ i, Fiber g i, let D := fun i => d (r i).val
      Saturated ρ a b w u D o p ∧ E ≤
        sourceScore ρ src K (Sum.elim w u) centers D (terminals a b) := by
  have pos (i : I ⊕ J) : 0 < Sum.elim w u i := by cases i with
    | inl i => exact pw i
    | inr j => exact pu j
  obtain ⟨r,hr⟩ := joint_choice ρ src g centers (terminals a b) d
    (show 0 < K by omega) pos sizes
  let D := fun i => d (r i).val
  have h := reaches.trans hr
  have diag := diagonal_le ρ g centers (terminals a b) d
  have small := source_strict ρ src K (Sum.elim w u) centers D (terminals a b)
    (by simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using large)
  obtain ⟨le,alt⟩ := both_gap ρ a b D pw pu hw hu
  unfold D at le alt small
  have bound := Nat.mul_le_mul_left (K^2) le
  refine ⟨r, ?_, by omega⟩
  rcases alt with loss|sat
  · have bad := Nat.mul_le_mul_left (K^2) loss
    rw [mul_add,mul_comm _ 2] at bad
    omega
  · exact sat

end MRCN.Planar.Bundle
