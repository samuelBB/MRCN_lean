import MRCN.PlanarThreshold
import MRCN.PlanarDrawing
import MRCN.Reduction

/-! # Graph class and explicit size bounds at the forced multiplier -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Planar.Bundle
open Red Split Finset
variable {r : ℕ} (K : ℕ) (arcs : List (Fin r × Fin r)) (loop : ∀ a ∈ arcs, a.1 ≠ a.2)

theorem graph_simple : Graph.Simple (graph K arcs loop) := by
  have raw (i) : Prod.map Subtype.val Subtype.val (graph K arcs loop i) = eds K arcs i := rfl
  refine ⟨fun i eq => eds_ne K arcs i (congrArg Subtype.val eq),?_,?_⟩
  · intro i j eq
    apply eds_inj K arcs
    rw [← raw,← raw,eq]
  · intro i j eq
    have h : eds K arcs i = (eds K arcs j).swap :=
      congrArg (Prod.map Subtype.val Subtype.val) eq
    rcases i with i|i|i|i|i <;> rcases j with j|j|j|j|j <;> simp [eds,ends] at h

theorem graph_adj (v w : Vx K arcs) :
    Adj K arcs v w ↔ ∃ i, graph K arcs loop i = (v,w) ∨ graph K arcs loop i = (w,v) := by
  have pair (i) (u t : Vx K arcs) : graph K arcs loop i = (u,t) ↔
      eds K arcs i = (u.val,t.val) := by
    constructor
    · exact fun h => congrArg (Prod.map Subtype.val Subtype.val) h
    · exact fun h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  simp only [pair]
  constructor
  · exact fun h => h.2
  · rintro ⟨i,h|h⟩
    · exact (adj_mk K arcs i v w h).1
    · exact (adj_mk K arcs i w v h).2

theorem output_class (ne : arcs ≠ []) :
    let k := multiplier arcs
    Graph.Simple (graph k arcs loop) ∧ Connected (Adj k arcs) ∧ Bipartite (Adj k arcs) ∧
      TreedepthLE (Adj k arcs) 5 ∧ TreewidthLE (Adj k arcs) 2 ∧
      ¬ TreewidthLE (Adj k arcs) 1 ∧ StraightPlanar ℝ (Adj k arcs) := by
  have kp : 0 < multiplier arcs := Nat.succ_pos _
  have tw := treewidth_two _ arcs kp loop ne
  exact ⟨graph_simple _ arcs loop,connected _ arcs kp loop ne,bipartite _ arcs,
    treedepth_le _ arcs loop,tw.1,tw.2,planar _ arcs loop ℝ⟩

/-- Bounds in the word length and the alphabet size. L = 2hr. -/
def multiplierBound (L r : ℕ) := 2 * L * (2 * (L * L) + 2 * r + 2) + L * L + 1

def pathBound (L r : ℕ) := multiplierBound L r * (2 * (L * L) + 2 * r + 2)

theorem multiplier_le : multiplier arcs ≤ multiplierBound (Ln arcs) r := by
  have weight : totalWeight arcs ≤ 2 * (Ln arcs * Ln arcs) + 2 * r + 2 := by
    have := S_le arcs
    unfold totalWeight
    omega
  have choose (t : ℕ) : t.choose 2 ≤ t * t := by
    induction t with
    | zero => simp
    | succ t ih => rw [McGarvey.choose_two_succ]; nlinarith
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ weight) (choose _)) 1

theorem paths_le : na (multiplier arcs) arcs + nb r (multiplier arcs) ≤ pathBound (Ln arcs) r := by
  obtain ⟨a,b⟩ := size_le (multiplier arcs) arcs
  rw [b]
  apply (Nat.add_le_add_right a _).trans
  rw [← mul_add,pathBound]
  exact Nat.mul_le_mul (multiplier_le arcs) (by omega)

include loop in
theorem graph_size :
    let k := multiplier arcs
    let L := Ln arcs
    Fintype.card (Vx k arcs) ≤ 8 * (pathBound L r + L + r + 1) ∧
      Fintype.card (Edge (na k arcs) (nb r k) (len arcs)) ≤ 2 * pathBound L r + L := by
  dsimp only
  have h := paths_le arcs
  constructor
  · have le := Fintype.card_le_of_injective (finiteSlot (multiplier arcs) arcs)
      (fun v w eq => Subtype.ext (slot_inj _ _ v.property w.property (congrArg Fin.val eq)))
    rw [Fintype.card_fin,width] at le
    omega
  · rw [len_eq arcs loop,card_edge]
    omega

include loop in
theorem cutoff_le (k : ℕ) :
    cutoff (multiplier arcs) arcs k ≤
      (2 * pathBound (Ln arcs) r + Ln arcs)^2 + 2 * arcs.length := by
  let G := graph (multiplier arcs) arcs loop
  obtain ⟨σ,_,eq⟩ := optimum_back (multiplier arcs) arcs loop (Nat.lt_succ_self _)
  have back_le : back arcs σ ≤ arcs.length := by have := arc_partition arcs loop σ; omega
  obtain ⟨R,adm,best⟩ := attained convex G
  have le := cap G (convex.laws _ adm)
  rw [best,choose2] at le
  have size := (graph_size arcs loop).2
  have square := Nat.mul_le_mul size (le_trans (Nat.sub_le _ 1) size)
  unfold cutoff
  rw [pow_two]
  unfold G at le
  omega

end MRCN.Planar.Bundle
