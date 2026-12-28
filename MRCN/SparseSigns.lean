import MRCN.Example
import MRCN.RingelWiring

/-! # Lemma 5.6 in one statement
The sparse signs of §5 have a realization by eight x-monotone curves, every
two of which meet once and cross there, and no realization by straight lines. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Sparse
open Example Ringel

/-- A point of a cell is never on a wire. -/
theorem off_wire {v i : ℕ} (hv' : v < 12) : wire i (point v).1 ≠ (point v).2 := by
  have h := checkCells_eq
  simp only [checkCells, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨kle, -⟩ := h v hv'
  rw [point, wire, pl_nat _ kle]
  intro e
  have f : ((2 * lev (kv v) i : ℤ) : ℝ) = ((2 * hv v + 1 : ℤ) : ℝ) := by push_cast; linarith
  have g : 2 * lev (kv v) i = 2 * hv v + 1 := by exact_mod_cast f
  omega

/-- Two continuous graphs meet once and change their order there. -/
def CrossOnce (f g : C(ℝ, ℝ)) : Prop :=
  ∃ x₀, f x₀ = g x₀ ∧ ((∀ x, x ≠ x₀ → 0 < (x - x₀) * (g x - f x)) ∨ ∀ x, x ≠ x₀ → 0 < (x - x₀) * (f x - g x))

/-- 5.6. Vertices 0 and 1 are the poles P and M, on the positive and the
negative side of every line. -/
theorem obstruction :
    (∀ i : I, (0 : V) ∈ used i ∧ (1 : V) ∈ used i ∧ pol i 0 = true ∧ pol i 1 = false) ∧
    (∃ (w : I → C(ℝ, ℝ)) (z : V → ℝ × ℝ), (∀ i j, i ≠ j → CrossOnce (w i) (w j)) ∧
      ∀ i, ∀ v ∈ used i, if pol i v then w i (z v).1 < (z v).2 else (z v).2 < w i (z v).1) ∧
    ¬∃ (F : I → Form) (z : V → Pt), ∀ i, ∀ v ∈ used i,
      if pol i v then 0 < (F i).val (z v) else (F i).val (z v) < 0 := by
  refine ⟨by decide +kernel, ⟨fun i => wire (i.val+1), fun v => point v.val, ?_, ?_⟩, ?_⟩
  · intro i j ne
    have hi := i.isLt
    have hj := j.isLt
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ne) with h | h
    · obtain ⟨x, -, -, e, f⟩ := wire_cross (i := i.val+1) (j := j.val+1) (by omega) (by omega) (by omega)
      exact ⟨x, e, .inl f⟩
    · obtain ⟨x, -, -, e, f⟩ := wire_cross (i := j.val+1) (j := i.val+1) (by omega) (by omega) (by omega)
      exact ⟨x, e.symm, .inr f⟩
  · intro i v hv
    have hi := i.isLt
    have c := ringel_cells (v := v.val) (i := i.val+1) v.isLt (by omega) (by omega)
    rw [Table.extends_rows v i hv] at c
    rw [c]
    by_cases h : wire (i.val+1) (point v.val).1 < (point v.val).2
    · rw [decide_eq_true h, if_pos rfl]; exact h
    · rw [decide_eq_false h, if_neg (by decide)]
      exact lt_of_le_of_ne (not_lt.1 h) (off_wire v.isLt).symm
  · rintro ⟨F, z, h⟩
    exact noRealization ⟨fun _ _ => 0, fun _ _ => 0, z⟩ ⟨F, h⟩
end MRCN.Sparse
