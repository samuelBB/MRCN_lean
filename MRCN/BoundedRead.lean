import MRCN.IncidenceComplete
import MRCN.IncidenceCount

/-! # Lemma C.2 in one statement
The bounded specification has the stated sizes and bounds and is realizable
exactly when the original one is. From any realization, each original point is
an output witness and each original line is the join of two output witnesses.
-/
set_option autoImplicit false
noncomputable section
namespace MRCN.Incidence.Bounded
open Finset
open scoped Classical
variable {I V : Type} [Fintype I] [Fintype V] (R : I → Finset V) (pos : I → V → Bool)

/-- The output witness that represents an original point. -/
def point (v : V) : Wit R pos := .inl (.inl v)
/-- Two output witnesses on every original line. -/
def endA (i : I) : Wit R pos := .inl (.inr (i, 0))
def endB (i : I) : Wit R pos := .inl (.inr (i, 1))

/-- Read the original configuration off any realization of the output. -/
theorem readout (z : Wit R pos → Pt) (L : Row R pos → Form)
    (h : ∀ r, Source.Genuine (L r) ∧ ∀ w b, sgn R pos r w = some b →
      if b then 0 < (L r).val (z w) else (L r).val (z w) < 0) :
    ∃ M : I → Form, ∀ i, Source.Genuine (M i) ∧ z (endA R pos i) ≠ z (endB R pos i) ∧
      (∀ x, (M i).val x = 0 ↔ det (z (endA R pos i)) (z (endB R pos i)) x = 0) ∧
      ∀ v ∈ R i, if pos i v then 0 < (M i).val (z (point R pos v)) else (M i).val (z (point R pos v)) < 0 := by
  have tested := base_crossings R pos z L h
  have line (i : I) : Cross (z (endA R pos i)) (z (endB R pos i)) (z (.inl (.inr (i, 2)))) (z (.inl (.inr (i, 3)))) :=
    tested (.inl i)
  have sign (i : I) (v : V) (hv : v ∈ R i) : Cross (z (endA R pos i)) (z (endB R pos i)) (z (point R pos v))
      (if pos i v then z (.inl (.inr (i, 3))) else z (.inl (.inr (i, 2)))) := by
    have := tested (.inr ⟨(i, v), hv⟩)
    cases e : pos i v <;> simpa [pt, e, endA, endB, point] using this
  refine ⟨fun i => lineForm (z (endA R pos i)) (z (endB R pos i)) (z (.inl (.inr (i, 2)))), fun i => ?_⟩
  have g := (read_line (line i) true (by simpa using line i)).1
  have off := det_ne_of_cross (line i)
  refine ⟨g, fun e => off ?_, fun x => ?_, fun v hv => (read_line (line i) (pos i v) (sign i v hv)).2.2⟩
  · rw [e]; simp [det, join, Form.val]; ring
  · rw [lineForm_val, mul_eq_zero]
    exact ⟨fun h => h.resolve_left off, .inr⟩

/-- Lemma C.2. With n lines, p witnesses and γ signs, the output has
p + 4n + 36(n+γ) witnesses and 18(n+γ) rows. -/
theorem bounded_incidence :
    (Realizes (sgn R pos) ↔ Orig R pos) ∧
    (∀ r, (supp R pos r).card ≤ 12) ∧ (∀ w, (occ R pos w).card ≤ 9) ∧
    Fintype.card (Wit R pos) = Fintype.card V + 4*Fintype.card I + 36*(Fintype.card I + ∑ i, (R i).card) ∧
    Fintype.card (Row R pos) = 18*(Fintype.card I + ∑ i, (R i).card) := by
  exact ⟨bounded_iff R pos, row_le R pos, occ_le R pos, by rw [card_wit, card_test], by rw [card_row, card_test]⟩

end MRCN.Incidence.Bounded
