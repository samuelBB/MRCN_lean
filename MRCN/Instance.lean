import MRCN.Proper
import MRCN.Upper
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset
namespace MRCN.Example
variable (d : Placement)
abbrev Spokes := Σ v : V, ↥(nbr v)

/-- Reindex each reader edge by its apex and its actual port. -/
def regroup : ReaderLabel (rows d) ≃ Spokes where
  toFun := fun ⟨i,v,b⟩ =>
    ⟨v.val,⟨(i,pol i v.val,b),(presentation _ _ _ _).mpr ⟨v.property,rfl⟩⟩⟩
  invFun := fun ⟨v,⟨(i,s,b),h⟩⟩ =>
    ⟨i,⟨v,((presentation _ _ _ _).mp h).1⟩,b⟩
  left_inv := by rintro ⟨i,v,b⟩; rfl
  right_inv := by
    rintro ⟨v,⟨⟨i,s,b⟩,h⟩⟩
    have e := ((presentation _ _ _ _).mp h).2
    subst s
    rfl

theorem reader_sum (f : Edge → ℝ) :
    (∑ e, f (edge (rows d) d.z 0 1 (some e))) =
      ∑ u, ∑ j ∈ nbr u, f (d.z u, ports d j) := by
  let g : Spokes → ℝ := fun a => f (d.z a.1,ports d a.2.val)
  refine (Fintype.sum_equiv (regroup d) _ g ?_).trans ?_
  · rintro ⟨i,v,b⟩
    rfl
  · rw [Fintype.sum_sigma]
    exact sum_congr rfl fun u _ => sum_attach (nbr u) (fun j => f (d.z u, ports d j))

theorem residual_sum (f : Edge → ℝ) :
    (∑ e, f (edge (rows d) d.z 0 1 e)) =
      f (d.z 0,d.z 1) + ∑ u, ∑ j ∈ nbr u, f (d.z u, ports d j) := by
  rw [Fintype.sum_option,reader_sum]
  rfl

theorem same_residual :
    residual (rows d) d.z 0 1 = residualGrouped (ports d) nbr d.z 0 1 := by
  let P := (d.z 0,d.z 1)
  let g := fun u j => (d.z u,ports d j)
  have h (e : Edge) : (∑ f, hit e (edge (rows d) d.z 0 1 f)) =
      hit e P + ∑ u, ∑ j ∈ nbr u, hit e (g u j) := residual_sum d (hit e)
  have z : hit P P = 0 := by simp [P,hit,cr,mark,Cross]
  have q : (∑ u, ∑ j ∈ nbr u, hit (g u j) P) = pmBlock (ports d) nbr d.z 0 1 :=
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => cr_swap _ _ _ _
  have r : (∑ u, ∑ j ∈ nbr u, ∑ v, ∑ k ∈ nbr v, hit (g u j) (g v k)) =
      ∑ u, ∑ v, if u = v then 0 else block (nbr u) (nbr v) (ports d) (d.z u) (d.z v) := by
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    split
    · subst v; simp [g,hit,cr,mark,Cross]
    · rfl
  unfold residual
  simp only [h]
  rw [residual_sum d (fun e => hit e P + ∑ u, ∑ j ∈ nbr u, hit e (g u j))]
  change (hit P P + (∑ u, ∑ j ∈ nbr u, hit P (g u j)) +
    (∑ u, ∑ j ∈ nbr u, (hit (g u j) P + ∑ v, ∑ k ∈ nbr v, hit (g u j) (g v k)))) / 2 = _
  simp only [sum_add_distrib,z,q,r]
  have t : (∑ u, ∑ j ∈ nbr u, hit P (g u j)) = pmBlock (ports d) nbr d.z 0 1 := rfl
  rw [t]
  unfold residualGrouped
  ring

/-- The zero coordinates in this template are placeholders. All 1164
coordinates in the final assertion are free variables. -/
def fixed := rows ⟨fun _ _ => (0,0),fun _ _ => (0,0),fun _ => (0,0)⟩

theorem actual_upper (D : Graph.Vertex fixed → Pt) :
    Graph.properCount fixed 0 1 D ≤ 807659937 := by
  let d' : Placement := ⟨fun i u => D (.inr ⟨i,true,u⟩),
    fun i u => D (.inr ⟨i,false,u⟩), fun v => D (.inl v)⟩
  rw [Graph.counted,Graph.unpack]
  change score (rows d') d'.z 0 1 ≤ 807659937
  rw [score,same_residual]
  exact straight_upper d'

theorem graph_bound :
    Graph.Simple (Graph.ends fixed 0 1) ∧
    Fintype.card (Graph.Vertex fixed) = 1164 ∧
    Fintype.card (Graph.Label fixed) = 41597 ∧
    ∀ D, Graph.properCount fixed 0 1 D ≤ 807659937 := by
  refine ⟨Graph.simple fixed 0 1 (by decide),?_,?_,actual_upper⟩
  · rw [Graph.vertex_size]
    change Fintype.card V + (∑ _ : I, 2*(70+2)) = 1164
    norm_num [I,V]
  · rw [Graph.edge_size]
    change (∑ _ : I, (70+2)^2) + ((∑ i, (used i).card * 2)+1) = 41597
    rw [← sum_mul,num_readers]
    norm_num [I]
end MRCN.Example
