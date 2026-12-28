import MRCN.PlanarFanDisplay

/-!
# Both fans in arbitrary convex orders (Theorem 3.7)

Edge nA nB 0 is the original list with the source summand empty.
Ranks only need to be injective on the vertices used for the geometric
interpretation. The combinatorial upper bound holds for every rank map.
-/
set_option autoImplicit false
namespace MRCN.Planar.Bundle
open Split Finset Red

def hit (ρ : V → ℕ) (a b : V × V) :=
  (crossRanks (ρ a.1) (ρ a.2) (ρ b.1) (ρ b.2)).toNat

private theorem flip (a b c d : ℕ) : crossRanks a b c d = crossRanks b a c d := by
  unfold crossRanks
  rw [Bool.or_comm]
  simp only [Bool.and_comm, Bool.or_comm]

theorem path_hits (ρ : V → ℕ) (z d v e w : V) :
    hit ρ (d,z) (e,z) + hit ρ (d,z) (e,w) + hit ρ (d,v) (e,z) + hit ρ (d,v) (e,w) =
      count (ρ z) (ρ d) (ρ v) (ρ e) (ρ w) := by
  have shared (a b c : ℕ) : crossRanks a b c b = false := by
    simp [crossRanks,ccwRanks]; omega
  have swap (a b c d : ℕ) : crossRanks a b c d = crossRanks c d a b := Bool.and_comm _ _
  have rev (a b c d : ℕ) : crossRanks a b c d = crossRanks b a d c := by
    rw [flip,swap,flip,swap]
  simp only [hit,count,shared,Bool.toNat_false,zero_add]
  rw [rev (ρ d) (ρ z), swap (ρ z) (ρ d), rev (ρ d) (ρ v) (ρ e) (ρ z),
    rev (ρ d) (ρ v) (ρ e) (ρ w),add_comm _ (crossRanks (ρ v) (ρ d) (ρ z) (ρ e)).toNat]

variable {n m : ℕ} (ρ : V → ℕ)

def block (A : Fin n → V × V) (B : Fin m → V × V) :=
  ∑ i, ∑ j, hit ρ (A i) (B j)

private theorem block_le (A : Fin n → V × V) (B : Fin m → V × V) :
    block ρ A B ≤ n * m := by
  have h (i) (_ : i ∈ univ) (j) (_ : j ∈ univ) : hit ρ (A i) (B j) ≤ 1 := by
    unfold hit
    cases crossRanks _ _ _ _ <;> decide
  simpa [block,smul_eq_mul] using sum_le_sum (fun i hi => sum_le_sum (h i hi))

private theorem four (z : V) (d v : Fin n → V) :
    block ρ (fun i => (d i,z)) (fun j => (d j,z)) +
    block ρ (fun i => (d i,z)) (fun j => (d j,v j)) +
    block ρ (fun i => (d i,v i)) (fun j => (d j,z)) +
    block ρ (fun i => (d i,v i)) (fun j => (d j,v j)) =
    ∑ i, ∑ j, count (ρ z) (ρ (d i)) (ρ (v i)) (ρ (d j)) (ρ (v j)) := by
  simp only [block,← sum_add_distrib,path_hits]

def fanEdges (a : Fin n → ℕ) (b : Fin m → ℕ) :=
  let edge := ends a b (fun i : Fin 0 => i.elim0)
  ∑ e, ∑ f, hit ρ (edge e) (edge f)

private theorem combine (a : Fin n → ℕ) (b : Fin m → ℕ) :
    fanEdges ρ a b ≤
      (∑ i, ∑ j, count (ρ .y) (ρ (.D i.val)) (ρ (.a (a i))) (ρ (.D j.val)) (ρ (.a (a j)))) +
      (∑ i, ∑ j, count (ρ .x) (ρ (.E i.val)) (ρ (.b (b i))) (ρ (.E j.val)) (ρ (.b (b j)))) +
        8 * (n * m) := by
  let A := fun i : Fin n => (V.D i.val,V.y)
  let B := fun i : Fin n => (V.D i.val,V.a (a i))
  let C := fun j : Fin m => (V.E j.val,V.x)
  let D := fun j : Fin m => (V.E j.val,V.b (b j))
  have bound := fun (U : Fin n → V × V) (W : Fin m → V × V) =>
    And.intro (block_le ρ U W) ((block_le ρ W U).trans_eq (Nat.mul_comm m n))
  obtain ⟨ac,ca⟩ := bound A C
  obtain ⟨ad,da⟩ := bound A D
  obtain ⟨bc,cb⟩ := bound B C
  obtain ⟨bd,db⟩ := bound B D
  rw [← four ρ .y (fun i : Fin n => .D i.val) (fun i => .a (a i)),
      ← four ρ .x (fun i : Fin m => .E i.val) (fun i => .b (b i))]
  have split : fanEdges ρ a b =
      block ρ A A + (block ρ A B + (block ρ A C + block ρ A D)) +
      (block ρ B A + (block ρ B B + (block ρ B C + block ρ B D)) +
      (block ρ C A + (block ρ C B + (block ρ C C + block ρ C D)) +
      (block ρ D A + (block ρ D B + (block ρ D C + block ρ D D))))) := by
    simp only [fanEdges,Edge,Fintype.sum_sum_type,
      Fintype.sum_empty,add_zero,sum_add_distrib,ends,block,A,B,C,D]
    ac_rfl
  rw [split]
  unfold A B C D at *
  omega

/-- Same five fan terms as Planar.convex_total. -/
theorem fan_edges_le {r K : ℕ} (arcs : List (Fin r × Fin r)) (kp : 0 < K) :
    fanEdges ρ (bA K arcs) (bB r K) ≤
      2 * GA (bA K arcs) + TTA (bA K arcs) + 2 * GB r (bB r K) + TTB (bB r K) +
        8 * (na K arcs * nb r K) := by
  refine (combine ρ _ _).trans ?_
  rw [add_assoc (2 * GA _ + TTA _) (2 * GB _ _) (TTB _)]
  exact Nat.add_le_add_right (Nat.add_le_add
    (position_le arcs kp (ρ .y) (fun i => ρ (.D i.val)) (fun k => ρ (.a k)))
    (symbol_le r kp (ρ .x) (fun i => ρ (.E i.val)) (fun k => ρ (.b k)))) _

end MRCN.Planar.Bundle
