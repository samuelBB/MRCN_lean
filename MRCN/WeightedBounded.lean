import MRCN.Compact
import MRCN.IncidenceCount
import MRCN.IncidenceComplete
import MRCN.BandDegrees


/-!
# Corollary C.3: weighted MRCN with maximum degree 18

The construction of Corollary C.3, with the gadget of Proposition C.1, which has
four private vertices per row (`Weighted.compact`).

Gadget degrees for any rows `W` (`Weighted`):
- a witness has degree twice its number of rows (`deg_wit`);
- a center has degree `3 + |R i|` (`deg_center`);
- a leaf has degree 1 (`deg_leaf`);
- a port has degree at most `2 + |R i|` (`deg_port`).

`WeightedBounded.weighted_bounded` applies the gadget to the C.2 output
specification (`Incidence.Bounded.sgn`: at most 12 signs per row, at most 9
rows per witness). The result is a simple graph with positive weights and:
- maximum degree at most 18: center ≤ 15, port ≤ 14,
  witness ≤ 18;
- weights in `{1, …, 13} ∪ {W}`, where
  `W = T² + 1 ≤ 2601 N² + 1` is the common core weight and `N` the number of
  vertices;
- soundness: a drawing reaching the threshold gives a realization of the
  input specification;
- completeness relative to C.2: a realization of the transformed
  specification reaches the threshold.

`threshold_iff` combines both directions with the completeness half of Lemma C.2.
The claim of C.3 on coordinate size is in `BoundedPrecision`.
-/

set_option autoImplicit false
noncomputable section
namespace MRCN.Weighted
open Finset
open scoped Classical

variable {I V : Type} [Fintype I] (W : I → Row V)

theorem deg_wit (v : V) :
    Split.degree (graph W) (.inl v) = 2 * ∑ i, Split.tick (v ∈ (W i).R) := by
  simp [graph, Split.degree, Split.touches, Split.tick, hubs, aux, Fintype.sum_sigma,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h : ∀ x, ∑ x_1 ∈ (W x).R.attach, ((if ↑x_1 = v then 1 else 0) + if ↑x_1 = v then 1 else 0)
      = 2 * Split.tick (v ∈ (W x).R) := by
    intro x
    rw [Finset.sum_attach (W x).R (fun u => (if u = v then 1 else 0) + if u = v then 1 else 0),
      sum_add_distrib, sum_ite_eq']
    unfold Split.tick
    split_ifs <;> rfl
  simp only [h, ← mul_sum]
  rfl

theorem deg_center (i : I) :
    Split.degree (graph W) (.inr (i, .inl false)) = 3 + (W i).R.card := by
  simp [graph, Split.degree, Split.touches, Split.tick, hubs, aux, Fintype.sum_sigma,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']
  simp
  omega

theorem deg_leaf (i : I) : Split.degree (graph W) (.inr (i, .inl true)) = 1 := by
  simp [graph, Split.degree, Split.touches, Split.tick, hubs, aux, Fintype.sum_sigma,
    Fintype.sum_sum_type, Fintype.sum_prod_type]

theorem deg_port (i : I) (s : Bool) :
    Split.degree (graph W) (.inr (i, .inr s)) ≤ 2 + (W i).R.card := by
  simp [graph, Split.degree, Split.touches, Split.tick, hubs, aux, Fintype.sum_sigma,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
  have := card_filter_le ((W i).R.attach) (fun x_1 => (W i).pos ↑x_1 = s)
  rw [card_attach] at this
  have e1 : (({true, false} : Finset Bool).filter fun x => x = false).card = 1 := by decide
  have e2 : (({true, false} : Finset Bool).filter fun x => x = true).card = 1 := by decide
  cases s <;> simp <;> omega


end MRCN.Weighted

namespace MRCN.WeightedBounded
open Finset
open scoped Classical
open MRCN.Weighted

variable {I V : Type} [Fintype I] [Fintype V] (R : I → Finset V) (pos : I → V → Bool)

/-- The C.2 output specification as weighted rows: support and signs only
(the cap fields are unused by the graph). -/
def rows (r : Incidence.Bounded.Row R pos) : MRCN.Row (Incidence.Bounded.Wit R pos) where
  k := 0
  A := fun _ => 0
  B := fun _ => 0
  R := Incidence.Bounded.supp R pos r
  pos := fun w => decide (Incidence.Bounded.sgn R pos r w = some true)

/-- The common core weight `W = T² + 1`. -/
def fee : ℕ := uniformFee (rows R pos)

/-- Edge weights: every core gets `fee`. -/
def wt : Incidence.Bounded.Row R pos → ℕ := fun _ => fee R pos

theorem feasible_iff : Feasible (rows R pos) ↔ Incidence.Bounded.Realizes (Incidence.Bounded.sgn R pos) := by
  constructor
  · rintro ⟨z, L, h⟩
    refine ⟨z, L, fun r => ⟨(h r).1, fun w b hb => ?_⟩⟩
    have hw : w ∈ (rows R pos r).R := by
      simp [rows, Incidence.Bounded.supp, hb]
    have := (h r).2 w hw
    cases b <;> simpa [rows, hb] using this
  · rintro ⟨z, L, h⟩
    refine ⟨z, L, fun r => ⟨(h r).1, fun w hw => ?_⟩⟩
    simp only [rows, Incidence.Bounded.supp, mem_filter, mem_univ, true_and] at hw
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hw
    have := (h r).2 w b hb
    cases b <;> simpa [rows, hb] using this

theorem sum_supp : ∑ r, (rows R pos r).R.card ≤ 12 * Fintype.card (Incidence.Bounded.Row R pos) := by
  have := sum_le_card_nsmul univ (fun r => (rows R pos r).R.card) 12
    (fun r _ => Incidence.Bounded.row_le R pos r)
  simpa [mul_comm] using this

theorem card_vertices :
    Fintype.card (Node (Incidence.Bounded.Row R pos) (Incidence.Bounded.Wit R pos)) =
      Fintype.card V + 4 * Fintype.card I + 108 * (Fintype.card I + ∑ i, (R i).card) := by
  rw [vertices, Incidence.Bounded.card_wit, Incidence.Bounded.card_row, Incidence.Bounded.card_test]
  ring

theorem deg_le (x : Node (Incidence.Bounded.Row R pos) (Incidence.Bounded.Wit R pos)) :
    Split.degree (graph (rows R pos)) x ≤ 18 := by
  rcases x with v | ⟨r, (_ | _) | s⟩
  · rw [deg_wit]
    have := Incidence.Bounded.occ_le R pos v
    have e : ∑ r, Split.tick (v ∈ (rows R pos r).R) ≤ (Incidence.Bounded.occ R pos v).card := by
      rw [Incidence.Bounded.occ, card_eq_sum_ones, sum_filter]
      apply sum_le_sum
      intro r _
      unfold Split.tick
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (mem_filter.mp h1).2 h2
      · exact Nat.zero_le _
      · exact le_rfl
    omega
  · rw [deg_center]
    have := Incidence.Bounded.row_le R pos r
    change 3 + (Incidence.Bounded.supp R pos r).card ≤ 18
    omega
  · rw [deg_leaf]
    omega
  · have h1 := deg_port (rows R pos) r s
    have := Incidence.Bounded.row_le R pos r
    change _ ≤ 2 + (Incidence.Bounded.supp R pos r).card at h1
    omega

theorem weight_le (e : Label (rows R pos)) :
    weights (rows R pos) (wt R pos) e = fee R pos ∨ weights (rows R pos) (wt R pos) e ≤ 13 := by
  rcases e with r | ⟨r, (_ | s) | _⟩
  · exact Or.inl rfl
  · exact Or.inr (by simp [weights, rate])
  · right
    have := Incidence.Bounded.row_le R pos r
    change (Incidence.Bounded.supp R pos r).card + 1 ≤ 13
    omega
  · exact Or.inr (by simp [weights, rate])

theorem fee_le : fee R pos ≤
    2601 * (Fintype.card (Node (Incidence.Bounded.Row R pos) (Incidence.Bounded.Wit R pos)))^2 + 1 := by
  have hs := sum_supp R pos
  have hN : Fintype.card (Incidence.Bounded.Row R pos) ≤
      Fintype.card (Node (Incidence.Bounded.Row R pos) (Incidence.Bounded.Wit R pos)) := by
    rw [vertices]
    omega
  have hT : 4 * (∑ r, (rows R pos r).R.card) + 3 * Fintype.card (Incidence.Bounded.Row R pos) ≤
      51 * Fintype.card (Node (Incidence.Bounded.Row R pos) (Incidence.Bounded.Wit R pos)) := by
    omega
  unfold fee uniformFee
  have := Nat.pow_le_pow_left hT 2
  rw [mul_pow] at this
  omega

/-- **Corollary C.3, the construction.** Composing the
bounded-incidence specification (C.2) with the compact weighted encoding gives a simple
graph with positive weights, maximum degree at most `18`, light weights at most `13`
and one common core weight `W ≤ 2601 N² + 1`, where `N` is the number of vertices.
Reaching the threshold gives a realization of the input specification. Conversely, a
realization of the transformed specification reaches it, so the threshold test is
equivalent to realizability by Lemma C.2, see `threshold_iff`. -/
theorem weighted_bounded :
    Graph.Simple (graph (rows R pos)) ∧ (∀ e, 0 < weights (rows R pos) (wt R pos) e) ∧
    (∀ x, Split.degree (graph (rows R pos)) x ≤ 18) ∧
    (∀ e, weights (rows R pos) (wt R pos) e = fee R pos ∨ weights (rows R pos) (wt R pos) e ≤ 13) ∧
    fee R pos ≤ 2601 * (Fintype.card (Node (Incidence.Bounded.Row R pos) (Incidence.Bounded.Wit R pos)))^2 + 1 ∧
    ((∃ d, Graph.gp d ∧ reference (rows R pos) (wt R pos) ≤
        Weighted.score (graph (rows R pos)) (weights (rows R pos) (wt R pos)) d) → Incidence.Bounded.Orig R pos) ∧
    (Incidence.Bounded.Realizes (Incidence.Bounded.sgn R pos) → ∃ d, Graph.gp d ∧
        reference (rows R pos) (wt R pos) ≤ Weighted.score (graph (rows R pos)) (weights (rows R pos) (wt R pos)) d) := by
  have c := compact (rows R pos) (wt R pos) (fun _ => uniform_ok (rows R pos))
  exact ⟨c.1, c.2.1, deg_le R pos, weight_le R pos, fee_le R pos,
    fun h => Incidence.Bounded.bounded_sound R pos ((feasible_iff R pos).mp (c.2.2.2.2.mpr h)),
    fun h => c.2.2.2.2.mp ((feasible_iff R pos).mpr h)⟩

/-- The finite threshold of the degree-18 construction is attainable
exactly when the original sidedness specification is realizable. -/
theorem threshold_iff :
    (∃ d, Graph.gp d ∧ reference (rows R pos) (wt R pos) ≤
        Weighted.score (graph (rows R pos)) (weights (rows R pos) (wt R pos)) d) ↔
      Incidence.Bounded.Orig R pos := by
  obtain ⟨_,_,_,_,_,sound,complete⟩ := weighted_bounded R pos
  exact ⟨sound, fun h => complete (Incidence.Bounded.bounded_complete R pos h)⟩

end MRCN.WeightedBounded
