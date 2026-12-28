import MRCN.WiringCommute

/-!
# The reduction of Section 5.2 for raw wiring diagrams

For a raw diagram `D` with marked sides `top`, the bipolarized graph is simple
(`simple`), has explicit polynomial vertex and edge-label counts in `n`
(`encoding_sizes`), and reaches the straight crossing threshold exactly when
a commutation-equivalent diagram has a straight drawing (`reduction_iff`).

The forward implication is proved. The backward implication is stated with
the single explicit hypothesis `Recovers D top`: every homogeneous realization
of the marked tope system yields a straight drawing of a diagram equivalent to
`D`. `Raw.recovers` in `WiringRecover` proves this hypothesis for every diagram.
-/

set_option autoImplicit false
namespace MRCN.Arrangement.Sweep.Raw
open Finset

variable {n : ℕ}

theorem card_cells : Fintype.card (Cell n) = count n := by
  simp only [Cell, Event, Fintype.card_sum, Fintype.card_fin, count]
  omega

theorem simple [NeZero n] (D : Diagram n) (top : Fin n → Bool) :
    Graph.Simple (Graph.ends (rows (table (D.wiring top)) (upper n)) (.inr true) (.inr false)) :=
  (reduction (D.wiring top)).1

theorem encoding_sizes (D : Diagram n) (top : Fin n → Bool) :
    Fintype.card (Graph.Vertex (rows (table (D.wiring top)) (upper n))) =
        count n + 2 + n * (2 * (2 * (n * (count n + 2)) + 3)) ∧
      Fintype.card (Graph.Label (rows (table (D.wiring top)) (upper n))) =
        n * (2 * (n * (count n + 2)) + 3) ^ 2 + (2 * (n * (count n + 2)) + 1) := by
  have h := sizes (table (D.wiring top)) (upper n)
  simp only [Fintype.card_fin, card_cells] at h
  exact h

/-- Every homogeneous realization of the marked tope system of `D` yields a
straight drawing of a commutation-equivalent diagram. External input. -/
def Recovers (D : Diagram n) (top : Fin n → Bool) : Prop :=
  (∃ F : Fin n → Form, homogeneous F = topes (patterns (table (D.wiring top)))) →
    ∃ D' : Diagram n, D.initial = D'.initial ∧
      Relation.ReflTransGen FarSwap D.word D'.word ∧ Nonempty (Stretch D')

theorem reduction_iff [NeZero n] (D : Diagram n) (top : Fin n → Bool) (rec : Recovers D top) :
    (∃ D' : Diagram n, D.initial = D'.initial ∧
      Relation.ReflTransGen FarSwap D.word D'.word ∧ Nonempty (Stretch D')) ↔
    (let W := rows (table (D.wiring top)) (upper n)
     target W ≤ (Split.opt Split.straight (Graph.ends W (.inr true) (.inr false)) : ℝ)) := by
  constructor
  · rintro ⟨D', hi, hw, ⟨S⟩⟩
    exact threshold_of_equiv hi hw S top
  · intro h
    exact rec ((maximum_iff (D.wiring top)).2 h)

end MRCN.Arrangement.Sweep.Raw
