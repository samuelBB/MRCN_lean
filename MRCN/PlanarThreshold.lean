import MRCN.PlanarOptimum
import MRCN.PlanarFAS

/-! # Maximum convex crossings and feedback arc deletion (Theorem 3.7) -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Planar.Bundle
open Red Split Finset
variable {r : ℕ} (K : ℕ) (arcs : List (Fin r × Fin r)) (loop : ∀ a ∈ arcs, a.1 ≠ a.2)

include loop in
theorem arc_partition (σ : Equiv.Perm (Fin r)) : fwd arcs σ + back arcs σ = arcs.length := by
  unfold fwd back
  induction arcs with
  | nil => simp
  | cons a rest ih =>
    have h := Fin.val_injective.ne (σ.injective.ne (loop a List.mem_cons_self))
    have count := ih (fun b hb => loop b (List.mem_cons_of_mem _ hb))
    simp only [List.countP_cons,List.length_cons,decide_eq_true_eq]
    split_ifs <;> omega

include loop in
theorem display_back (σ : Equiv.Perm (Fin r)) :
    ordered K arcs σ + 4 * back arcs σ = Const K arcs + 2 * arcs.length := by
  have := ordered_eq K arcs loop σ
  have := arc_partition arcs loop σ
  omega

/-- Integer cutoff for unordered crossings. Subtraction saturates at zero. -/
def cutoff (k : ℕ) := (Const K arcs + 2 * arcs.length + 1 - 4 * k) / 2

/-- Exact loss of two unordered crossings per backward arc, minimized over all orders. -/
theorem optimum_back (large : 2 * Ln arcs * totalWeight arcs + (Ln arcs).choose 2 < K) :
    ∃ σ : Equiv.Perm (Fin r), (∀ τ, back arcs σ ≤ back arcs τ) ∧
      2 * opt convex (graph K arcs loop) + 4 * back arcs σ = Const K arcs + 2 * arcs.length := by
  obtain ⟨⟨σ,h⟩,ub⟩ := convex_optimum K arcs loop large
  refine ⟨σ,fun τ => ?_,by rw [h,display_back K arcs loop]⟩
  have := ub τ
  have := display_back K arcs loop σ
  have := display_back K arcs loop τ
  omega

/-- Maximum-crossing threshold on the full geometric convex model.
F counts arc positions, so parallel input arcs are charged separately. -/
theorem convex_decision (large : 2 * Ln arcs * totalWeight arcs + (Ln arcs).choose 2 < K)
    (k : ℕ) :
    cutoff K arcs k ≤ opt convex (graph K arcs loop) ↔
      ∃ F : Finset (Fin arcs.length), F.card ≤ k ∧ Acyc (keep arcs F) := by
  rw [← fas_equiv arcs loop k]
  obtain ⟨σ,best,eq⟩ := optimum_back K arcs loop large
  unfold cutoff
  constructor
  · intro h
    exact ⟨σ,by omega⟩
  · rintro ⟨τ,h⟩
    have := best τ
    omega

/-- The multiplier chosen in the paper. -/
def multiplier := 2 * Ln arcs * totalWeight arcs + (Ln arcs).choose 2 + 1

theorem reduction (k : ℕ) :
    cutoff (multiplier arcs) arcs k ≤ opt convex (graph (multiplier arcs) arcs loop) ↔
      ∃ F : Finset (Fin arcs.length), F.card ≤ k ∧ Acyc (keep arcs F) :=
  convex_decision _ arcs loop (Nat.lt_succ_self _) k

end MRCN.Planar.Bundle
