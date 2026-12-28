import MRCN.PlanarTurnEdges
import MRCN.OrderMaximum

/-! # Convex domination of every uniform acyclic order on the reduction graph -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Planar.TurnFan
open Split Finset Red
open Bundle (mass withinCap ceiling symbolWeight symbol_pos symbol_size
  groupA groupB positionWeight totalWeight graph)
open scoped Classical
variable {X : Type} {n m L M r K : ℕ}

theorem word_bound (t : Turns X) (ac : t.Acyclic) (φ : V → X) (eq : L = M)
    (s : Fin L → Fin r) (g : Fin n → Fin (M+1)) (h : Fin m → Fin (r+1))
    (w : Fin (M+1) → ℕ) (weights : ∀ i : Fin M, w i.succ = M - i.val)
    (sa : ∀ i, mass g i = K * w i) (sb : ∀ j, mass h j = K * symbolWeight j)
    (pw : ∀ i, 0 < w i) (hw : (∑ i, w i) < 2 * w 0)
    (large : 2 * M * ((∑ i, w i) + ∑ j : Fin (r+1), symbolWeight j) + M.choose 2 < K) :
    ∃ σ : Equiv.Perm (Fin r), let q := fun i => (σ (s i)).val
      2 * Split.score (Split.lift (ends (Fin.val ∘ g) (Fin.val ∘ h) (Fin.val ∘ s)) φ) t.cross ≤
        withinCap (Sum.map g h) + K^2 * ceiling w symbolWeight 0 (Fin.last r) +
        (2 * (L * n) + 2 * (L * m) + 2 * PA (L := L) (Fin.val ∘ g) +
          2 * PB (Fin.val ∘ h) q + 2 * AG q) := by
  subst M
  have pos (i : Fin (L+1) ⊕ Fin (r+1)) : 0 < Sum.elim w symbolWeight i := by
    cases i with
    | inl i => exact pw i
    | inr j => exact symbol_pos j
  have sizes (i) : mass (Sum.map g h) i = K * Sum.elim w symbolWeight i := by
    rw [Bundle.mass_map]
    cases i with
    | inl i => exact sa i
    | inr j => exact sb j
  obtain ⟨p,le⟩ := choice t ac (rawSrc φ s) (Sum.map g h) (center (φ .y) (φ .x))
    (Sum.elim (positions φ) (symbols φ)) (φ ∘ Bundle.interiors) (Sum.elim w symbolWeight)
    (show 0 < K by omega) pos sizes
  obtain ⟨σ,bound⟩ := representative_bound t ac s (φ .y) (φ .x) (positions φ) (symbols φ)
    w (fun i => φ (Bundle.interiors (p i).val)) weights pw hw large
  have a := Bundle.mass_sum g
  have b := Bundle.mass_sum h
  rw [funext sa,← mul_sum,Fintype.card_fin] at a
  rw [funext sb,← mul_sum,Fintype.card_fin] at b
  unfold Bundle.sourceCap at bound
  rw [a,b] at bound
  refine ⟨σ,?_⟩
  dsimp only
  rw [edges_joint,Bundle.position_cap g w sa weights,Bundle.symbol_cap h sb s σ]
  apply le.trans
  rw [add_assoc,add_assoc (withinCap _)]
  exact Nat.add_le_add_left bound _

variable (K : ℕ) (arcs : List (Fin r × Fin r)) (loop : ∀ a ∈ arcs, a.1 ≠ a.2)

/-- Extend the vertex map to the unused labels with an arbitrary valid vertex. -/
def vertex (v : V) : Vx K arcs :=
  if h : Red.Valid K arcs v then ⟨v,h⟩ else ⟨.x,trivial⟩

theorem lift_graph : Split.lift (eds K arcs) (vertex K arcs) = graph K arcs loop := by
  funext i
  have h := eds_valid K arcs loop i
  simp only [Split.lift,vertex,dif_pos h.1,dif_pos h.2,Bundle.graph]

theorem dominates (large : 2 * Ln arcs * totalWeight arcs + (Ln arcs).choose 2 < K)
    (t : Turns (Vx K arcs)) (ac : t.Acyclic) :
    ∃ σ, 2 * Split.score (graph K arcs loop) t.cross ≤ ordered K arcs σ := by
  have kp : 0 < K := by omega
  have weights (i : Fin (Ln arcs)) : positionWeight arcs i.succ = Ln arcs - i.val := by
    simp [positionWeight]
  obtain ⟨σ,h⟩ := word_bound t ac (vertex K arcs) (len_eq arcs loop) (McGarvey.word r arcs).get
    (groupA arcs K) (groupB r K) (positionWeight arcs) weights (Bundle.position_size arcs K)
    (symbol_size kp) (Bundle.position_pos arcs) (Bundle.position_heavy arcs)
    (by rw [Bundle.position_sum,Bundle.symbol_sum]; exact large)
  refine ⟨σ,?_⟩
  rw [← lift_graph,Bundle.display_eq,← Bundle.subtotal_eq arcs kp]
  exact h

theorem abstract_eq (large : 2 * Ln arcs * totalWeight arcs + (Ln arcs).choose 2 < K) :
    opt abstractOrders (graph K arcs loop) = opt convex (graph K arcs loop) := by
  apply le_antisymm
  · obtain ⟨R,⟨t,ac,_,rfl⟩,best⟩ := attained abstractOrders (graph K arcs loop)
    obtain ⟨σ,h⟩ := dominates K arcs loop large t ac
    rw [← best]
    exact Nat.le_of_mul_le_mul_left (h.trans ((Bundle.convex_optimum K arcs loop large).2 σ))
      (by decide : 0 < 2)
  · obtain ⟨R,⟨d,⟨g,_⟩,rfl⟩,best⟩ := attained convex (graph K arcs loop)
    rw [← best]
    exact le_opt abstractOrders _ ⟨Turns.euclidean g.gp,Turns.euclidean_acyclic g.gp,
      trivial,(Turns.of_gp g.gp).test⟩

theorem straight_eq (large : 2 * Ln arcs * totalWeight arcs + (Ln arcs).choose 2 < K) :
    opt straight (graph K arcs loop) = opt convex (graph K arcs loop) := by
  apply le_antisymm
  · rw [← real_eq_straight,← abstract_eq K arcs loop large]
    obtain ⟨R,⟨t,ac,_,rfl⟩,best⟩ := attained realOrders (graph K arcs loop)
    rw [← best]
    exact le_opt abstractOrders _ ⟨t,ac,trivial,rfl⟩
  · obtain ⟨R,⟨d,_,rfl⟩,best⟩ := attained convex (graph K arcs loop)
    rw [← best]
    exact le_opt straight _ ⟨d,trivial,rfl⟩

end MRCN.Planar.TurnFan
