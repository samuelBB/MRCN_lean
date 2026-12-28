import MRCN.PlanarRealize

/-! # The unrestricted geometric convex optimum of the planar reduction -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Planar.Bundle
open Red Split Lattice Finset
open scoped Classical
variable {r : ℕ} (K : ℕ) (arcs : List (Fin r × Fin r)) (loop : ∀ a ∈ arcs, a.1 ≠ a.2)

/-- The actual list of edges with endpoints in the finite valid vertex type. -/
def graph (e : Edge (na K arcs) (nb r K) (len arcs)) : Pair (Vx K arcs) :=
  (⟨(eds K arcs e).1,(eds_valid K arcs loop e).1⟩,
   ⟨(eds K arcs e).2,(eds_valid K arcs loop e).2⟩)

theorem graph_curve (ρ : V → ℕ) (d : Vx K arcs → Pt)
    (inj : Function.Injective (fun v : Vx K arcs => ρ v.val))
    (c : curve (fun v : Vx K arcs => ρ v.val) d) :
    graphScore arcs K ρ = 2 * Split.score (graph K arcs loop) (geom d) := by
  rw [double _ (geom_law d)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  let e := graph K arcs loop i
  let f := graph K arcs loop j
  have iff := crossRanks_iff c inj e.1 e.2 f.1 f.2
  change (crossRanks (ρ e.1.val) (ρ e.2.val) (ρ f.1.val) (ρ f.2.val)).toNat = tick (geom d e f)
  rw [tick,← iff]
  cases crossRanks _ _ _ _ <;> simp

theorem displayed_admissible (kp : 0 < K) (σ : Equiv.Perm (Fin r)) :
    ∃ R, convex.adm R ∧ 2 * Split.score (graph K arcs loop) R = ordered K arcs σ := by
  obtain ⟨ρ,inj,h⟩ := display_ranks K arcs loop kp σ
  let q := fun v : Vx K arcs => ρ v.val
  obtain ⟨d,g,p,_⟩ := Sample.universal (parabola q)
  have c : curve q d := fun a b t ab bt => (p a b t).1 (parabolic q a b t ab bt)
  exact ⟨geom d,⟨d,⟨g,q,inj,c⟩,rfl⟩,(graph_curve K arcs loop ρ d inj c).symm.trans h⟩

theorem admissible_ranks (R : Test (Vx K arcs)) (adm : convex.adm R) :
    ∃ ρ, graphScore arcs K ρ = 2 * Split.score (graph K arcs loop) R := by
  obtain ⟨d,⟨_,q,inj,c⟩,rfl⟩ := adm
  let ρ := fun v => if h : Red.Valid K arcs v then q ⟨v,h⟩ else 0
  have eq : (fun v : Vx K arcs => ρ v.val) = q := by
    funext v
    simp [ρ,v.property]
  exact ⟨ρ,graph_curve K arcs loop ρ d (by rwa [eq]) (by rwa [eq])⟩

/-- Twice the geometric optimum equals the best ordered display score.
The first conclusion also supplies a maximizing symbol permutation. -/
theorem convex_optimum (large : 2 * Ln arcs * totalWeight arcs + (Ln arcs).choose 2 < K) :
    (∃ σ, 2 * opt convex (graph K arcs loop) = ordered K arcs σ) ∧
    ∀ σ, ordered K arcs σ ≤ 2 * opt convex (graph K arcs loop) := by
  have upper (σ) : ordered K arcs σ ≤ 2 * opt convex (graph K arcs loop) := by
    obtain ⟨R,adm,eq⟩ := displayed_admissible K arcs loop (by omega) σ
    rw [← eq]
    exact Nat.mul_le_mul_left 2 (le_opt convex _ adm)
  refine ⟨?_,upper⟩
  obtain ⟨R,adm,best⟩ := attained convex (graph K arcs loop)
  obtain ⟨ρ,eq⟩ := admissible_ranks K arcs loop R adm
  obtain ⟨σ,h⟩ := dominates arcs loop large ρ
  rw [eq,best] at h
  exact ⟨σ,le_antisymm h (upper σ)⟩

end MRCN.Planar.Bundle
