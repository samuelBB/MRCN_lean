import MRCN.PlanarAverage

/-!
# From representative paths to an entire convex fan (Theorem 3.9)

P indexes all paths and g maps each to its bundle. No monotonicity of
the bundle map or restriction on the cyclic order is needed.
-/
set_option autoImplicit false
namespace MRCN.Planar.Bundle
open Finset
variable {I P : Type} [Fintype I] [DecidableEq I] [Fintype P]

abbrev Fiber (g : P → I) (i : I) := {p // g p = i}

def diagonal (g : P → I) (f : P → P → ℕ) :=
  ∑ i, ∑ x : Fiber g i, ∑ y : Fiber g i, f x.val y.val

/-- Decompose the flat path sums into the constant, single and
distinct-bundle terms of the averaging identity. -/
theorem regroup (g : P → I) (a : P → ℕ) (f : P → P → ℕ) (C : ℕ) :
    C + (∑ p, a p) + (∑ p, ∑ q, f p q) =
      full (X := Fiber g) (fun _ x => a x.val) (fun _ _ x y => f x.val y.val)
        (C + diagonal g f) := by
  let t (i j : I) := ∑ x : Fiber g i, ∑ y : Fiber g j, f x.val y.val
  have blocks : (∑ p, ∑ q, f p q) = ∑ i, ∑ j, t i j := by
    rw [← Fintype.sum_fiberwise g (fun p => ∑ q, f p q)]
    refine sum_congr rfl fun i _ => ?_
    unfold t
    rw [sum_comm (f := fun j (x : Fiber g i) => ∑ y : Fiber g j, f x.val y.val)]
    exact sum_congr rfl fun x _ => (Fintype.sum_fiberwise g (f x.val)).symm
  have row (i : I) : (∑ j, t i j) = t i i + ∑ j, if i = j then 0 else t i j := by
    have split (j : I) : t i j = (if i = j then t i i else 0) +
        (if i = j then 0 else t i j) := by
      by_cases h : i = j <;> simp [h]
    rw [sum_congr rfl fun j _ => split j, sum_add_distrib]
    simp
  rw [blocks, ← Fintype.sum_fiberwise g a, sum_congr rfl fun i _ => row i, sum_add_distrib]
  rw [← add_assoc, add_right_comm C]
  rfl

private theorem self_count (z d v : ℕ) : count z d v d v = 0 := by
  simp [count,Split.crossRanks,Split.ccwRanks]; omega

theorem within_sum {Y : Type} [Fintype Y] (z v : ℕ) (d : Y → ℕ) :
    (∑ x, ∑ y, count z (d x) v (d y) v) ≤ Fintype.card Y * (Fintype.card Y - 1) := by
  classical
  have row (x : Y) (_ : x ∈ univ) :
      (∑ y, count z (d x) v (d y) v) ≤ Fintype.card Y - 1 := by
    rw [← sum_erase_add _ _ (mem_univ x), self_count, add_zero]
    have le := sum_le_sum (s := univ.erase x) (fun y _ => within_le z (d x) v (d y))
    simpa [card_erase_of_mem] using le
  simpa [smul_eq_mul] using sum_le_sum row

def pathScore (g : P → I) (z : ℕ) (d : P → ℕ) (v : I → ℕ) :=
  ∑ p, ∑ q, count z (d p) (v (g p)) (d q) (v (g q))

def withinCap (g : P → I) :=
  ∑ i, Fintype.card (Fiber g i) * (Fintype.card (Fiber g i) - 1)

/-- Ordered crossing count for all paths in one fan. Equality forces
every possible representative tuple to reach the weighted fan limit. -/
theorem paths {g : P → I} {K : ℕ} {w : I → ℕ} {o : I}
    (kp : 0 < K) (pos : ∀ i, 0 < w i) (heavy : (∑ i, w i) < 2 * w o)
    (sizes : ∀ i, Fintype.card (Fiber g i) = K * w i)
    (z : ℕ) (d : P → ℕ) (v : I → ℕ) :
    pathScore g z d v ≤ withinCap g + K^2 * limit w o ∧
    (pathScore g z d v = withinCap g + K^2 * limit w o →
      ∀ r : ∀ i, Fiber g i, score w z (fun i => d (r i).val) v = limit w o) := by
  letI nonempty : ∀ i, Nonempty (Fiber g i) := fun i =>
    Fintype.card_pos_iff.mp (by rw [sizes]; exact Nat.mul_pos kp (pos i))
  let f := fun p q => count z (d p) (v (g p)) (d q) (v (g q))
  let a := fun (i : I) (_ : Fiber g i) => (0 : ℕ)
  let b := fun i j (x : Fiber g i) (y : Fiber g j) => f x.val y.val
  have eq : pathScore g z d v = full a b (diagonal g f) := by
    simpa [a,b,pathScore] using regroup g (fun _ => 0) f 0
  have fiber (i : I) (x : Fiber g i) : g x.val = i := x.property
  have diag : diagonal g f ≤ withinCap g := by
    refine sum_le_sum fun i _ => ?_
    simpa only [f,fiber] using within_sum z (v i) (fun x : Fiber g i => d x.val)
  have rep (r : ∀ i, Fiber g i) : sample a b (diagonal g f) r =
      diagonal g f + K^2 * score w z (fun i => d (r i).val) v := by
    rw [scaled a b sizes]
    simp [a,b,f,score,fiber]
  have ub (r : ∀ i, Fiber g i) : sample a b (diagonal g f) r ≤
      diagonal g f + K^2 * limit w o := by
    rw [rep]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (fan w o pos heavy z _ v).1) _
  obtain ⟨le, sat⟩ := transfer a b ub
  rw [eq]
  refine ⟨le.trans (Nat.add_le_add_right diag _), ?_⟩
  intro h r
  have hit := sat.mp (le_antisymm le (by rw [h]; exact Nat.add_le_add_right diag _)) r
  rw [rep] at hit
  exact Nat.eq_of_mul_eq_mul_left (pow_pos kp 2) (Nat.add_left_cancel hit)

end MRCN.Planar.Bundle
