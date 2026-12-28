import MRCN.BandCount
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace MRCN.Split.Band
open Finset
variable {s : ℕ} {V : Type}
def strip : Edges s → Pair (Nodes V s s) := fan top bot

def Layout (R : Test (Nodes V s s)) :=
  ∀ i j, (top i).val < (top j).val → (rotate (bot i)).val < (rotate (bot j)).val →
    R (strip i) (strip j)

variable {R : Test (Nodes V s s)} (hs : 3 ≤ s) (a : Law R) (g : Layout R)
include hs a g

theorem account (i j : Edges s) :
    1 + tick (i = j) ≤ tick (R (strip i) (strip j)) +
      tick (bad i) + tick (bad j) + tick (top i = top j) + tick (bot i = bot j) +
      tick (flip i j) + tick (flip j i) := by
  by_cases u : i = j
  · subst j;rw [yes rfl,yes rfl,yes rfl];omega
  rw [no u]
  by_cases b : bad i
  · rw [yes b];omega
  by_cases c : bad j
  · rw [yes c];omega
  by_cases d : top i = top j
  · rw [yes d];omega
  by_cases e : bot i = bot j
  · rw [yes e];omega
  have f : (top i).val ≠ (top j).val := fun p => d (Fin.ext p)
  have k : (rotate (bot i)).val ≠ (rotate (bot j)).val := fun p => e (injective (Fin.ext p))
  have p := placed hs i b
  have q := placed hs j c
  rcases lt_or_gt_of_ne f with x|x <;> rcases lt_or_gt_of_ne k with y|y
  · rw [yes (g i j x y)];omega
  · rw [yes (inversion i j x (by omega))];omega
  · rw [yes (inversion j i x (by omega))];omega
  · rw [yes ((a.symm _ _).mpr (g j i x y))];omega

theorem loss :
    choose2 (3*s-1) ≤ score strip R + 3*(3*s-1) + (s-1) := by
  have b := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => account hs a g i j
  have eq (i : Edges s) : ∑ j, tick (i = j) = 1 := by
    rw [Fintype.sum_eq_single i (fun j h => no h.symm)]
    exact yes rfl
  have f : (∑ i : Edges s, ∑ j, tick (flip j i)) = ∑ i, ∑ j, tick (flip i j) := sum_comm
  have v := sum_le_sum (s:=univ) fun i _ => same_top (s:=s) i
  have w := sum_le_sum (s:=univ) fun i _ => same_bot hs i
  have y := Nat.mul_le_mul_left (Fintype.card (Edges s)) (wraps (s:=s))
  have z : (∑ i : Edges s, Fintype.card (Edges s) * tick (bad i)) ≤ Fintype.card (Edges s) := by
    rw [← mul_sum];simpa only [mul_one] using y
  have k := inversions (s:=s)
  simp only [sum_add_distrib,eq,sum_const,card_univ,smul_eq_mul,mul_one,f,
     ← double strip a] at b v w
  rw [mul_one] at y
  simp only [size hs] at b v w y z
  unfold choose2
  rw [Nat.mul_sub_left_distrib,mul_one]
  omega
end MRCN.Split.Band
