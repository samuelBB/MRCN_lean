import MRCN.PlanarSource

/-! # Joint representative choice for the complete edge list (Theorem 3.7)

Each path contributes two legs. Keep the within-bundle and source–source
terms fixed while sampling all other interactions together.
-/
set_option autoImplicit false
namespace MRCN.Planar.Bundle
open Finset

variable (ρ : V → ℕ)

def legs (z d v u e w : V) :=
  hit ρ (d,z) (e,u) + hit ρ (d,z) (e,w) + hit ρ (d,v) (e,u) + hit ρ (d,v) (e,w)

theorem legs_same (z d v e w : V) :
    legs ρ z d v z e w = count (ρ z) (ρ d) (ρ v) (ρ e) (ρ w) :=
  path_hits ρ z d v e w

theorem legs_swap (z d v u e w : V) : legs ρ z d v u e w = legs ρ u e w z d v := by
  have h (a b : V × V) : hit ρ a b = hit ρ b a := congrArg Bool.toNat (Bool.and_comm _ _)
  unfold legs
  rw [h (d,z) (e,u), h (d,z) (e,w), h (d,v) (e,u), h (d,v) (e,w)]
  ac_rfl

variable {L : ℕ} {P I : Type} [Fintype P] [Fintype I] [DecidableEq I]
  (src : Fin L → V × V) (g : P → I) (z v : I → V) (d : P → V)

def pathPairs (p q : P) := legs ρ (z (g p)) (d p) (v (g p)) (z (g q)) (d q) (v (g q))

def joint := block ρ src src + (∑ p, againstSources ρ src (z (g p)) (d p) (v (g p))) +
  ∑ p, ∑ q, pathPairs ρ g z v d p q

def representatives (w : I → ℕ) (D : I → V) :=
  tally w (fun i j => legs ρ (z i) (D i) (v i) (z j) (D j) (v j))

/-- One tuple of actual path interiors suffices for all source and fan terms. -/
theorem joint_choice {K : ℕ} {w : I → ℕ} (kp : 0 < K) (pos : ∀ i, 0 < w i)
    (sizes : ∀ i, mass g i = K * w i) :
    ∃ r : ∀ i, Fiber g i, let D := fun i => d (r i).val
      joint ρ src g z v d ≤ diagonal g (pathPairs ρ g z v d) +
        K^2 * representatives ρ z v w D + sourceScore ρ src K w z D v := by
  letI nonempty : ∀ i, Nonempty (Fiber g i) := fun i =>
    Fintype.card_pos_iff.mp (show 0 < mass g i by rw [sizes]; exact Nat.mul_pos kp (pos i))
  let a := fun p => againstSources ρ src (z (g p)) (d p) (v (g p))
  let f := pathPairs ρ g z v d
  let A := fun i (x : Fiber g i) => a x.val
  let B := fun i j (x : Fiber g i) (y : Fiber g j) => f x.val y.val
  obtain ⟨r,hr⟩ := exists_sample A B (block ρ src src + diagonal g f)
  refine ⟨r, ?_⟩
  unfold joint
  rw [regroup g a f]
  apply hr.trans_eq
  rw [scaled A B sizes]
  have fiber (i : I) : g (r i).val = i := (r i).property
  simp only [A,B,a,f,pathPairs,fiber,representatives,sourceScore,mul_sum,← mul_assoc]
  ac_rfl

theorem diagonal_le :
    diagonal g (pathPairs ρ g z v d) ≤ withinCap g := by
  refine sum_le_sum fun i _ => ?_
  have fiber (x : Fiber g i) : g x.val = i := x.property
  simp only [pathPairs,fiber,legs_same]
  exact within_sum (ρ (z i)) (ρ (v i)) (fun x : Fiber g i => ρ (d x.val))

variable {n m : ℕ}

def sources (s : Fin L → ℕ) (i : Fin L) : V × V := (.a (i.val+1), .b (s i))

def interiors : Fin n ⊕ Fin m → V := Sum.elim (fun i => .D i.val) (fun j => .E j.val)

def centers {J : Type} : I ⊕ J → V := Sum.elim (fun _ => .y) (fun _ => .x)

def terminals {J : Type} (a : I → ℕ) (b : J → ℕ) : I ⊕ J → V :=
  Sum.elim (fun i => .a (a i)) (fun j => .b (b j))

omit [Fintype I] [DecidableEq I] in
/-- The ordered sum on the original five edge kinds, with arbitrary bundle labels. -/
theorem edges_joint {J : Type} (gA : Fin n → I) (gB : Fin m → J)
    (a : I → ℕ) (b : J → ℕ) (s : Fin L → ℕ) :
    (∑ e, ∑ f, hit ρ (ends (a ∘ gA) (b ∘ gB) s e) (ends (a ∘ gA) (b ∘ gB) s f)) =
      joint ρ (sources s) (Sum.map gA gB) centers (terminals a b) interiors := by
  have flip (k : ℕ) (u : Fin k → V × V) :
      (∑ j, ∑ i, hit ρ (sources s j) (u i)) = ∑ i, ∑ j, hit ρ (sources s j) (u i) :=
    sum_comm
  simp only [Edge,Fintype.sum_sum_type,ends,sum_add_distrib,joint,block,againstSources,
    pathPairs,legs,centers,terminals,interiors,Sum.map_inl,Sum.map_inr,Sum.elim_inl,
    Sum.elim_inr,Function.comp_apply,sources]
  unfold sources at flip
  rw [flip n (fun i => (.D i.val,.y)),flip n (fun i => (.D i.val,.a (a (gA i)))),
    flip m (fun i => (.E i.val,.x)),flip m (fun i => (.E i.val,.b (b (gB i))))]
  ac_rfl

end MRCN.Planar.Bundle
