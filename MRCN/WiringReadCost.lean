import MRCN.WiringLanguage

/-! Charge the raw field reader on all inputs, including failures. The
unconsumed suffix pays for later calls. Retain space for decoded fields. -/
set_option autoImplicit false
namespace MRCN.Incidence.Wiring
open Split.InputParser

private def reserve {α : Type} (size : α → ℕ) : Option (α × List Bool) → ℕ
  | none => 0
  | some (a,bs) => size a + 6*bs.length

private theorem prefix_charge (bs : List Bool) :
    (readPrefix bs).2 + reserve (fun _ => 0) (readPrefix bs).1 ≤ 6*bs.length+1 := by
  induction bs with
  | nil => simp [readPrefix, reserve]
  | cons b bs ih =>
    cases b with
    | false => simp [readPrefix, reserve]; omega
    | true =>
      cases h : (readPrefix bs).1 with
      | none => simp [readPrefix, h, reserve] at ih ⊢; omega
      | some p =>
        obtain ⟨q,t⟩ := p
        simp [readPrefix, h, reserve] at ih ⊢
        omega

private theorem payload_charge (q : List Unit) (bs : List Bool) :
    (payload q bs).2 + reserve List.length (payload q bs).1 ≤ 6*bs.length+1 := by
  induction q generalizing bs with
  | nil => simp [payload, reserve]; omega
  | cons u q ih =>
    cases bs with
    | nil => simp [payload, reserve]
    | cons b bs =>
      specialize ih bs
      cases h : (payload q bs).1 with
      | none => simp [payload, h, reserve] at ih ⊢; omega
      | some p =>
        obtain ⟨f,t⟩ := p
        simp [payload, h, reserve] at ih ⊢
        omega

private theorem field_charge (bs : List Bool) :
    (readField bs).2 + reserve List.length (readField bs).1 ≤ 6*bs.length+3 := by
  have a := prefix_charge bs
  cases h : (readPrefix bs).1 with
  | none => simp [readField, h, reserve] at a ⊢; omega
  | some p =>
    obtain ⟨q,t⟩ := p
    have c := payload_charge q t
    simp only [h, reserve] at a
    simp only [readField, h]
    omega

def fieldCells (fs : List Field) := fs.length + (fs.map List.length).sum

private theorem reader_reserve (fuel bs : List Bool) :
    (records readField fuel bs).2 + reserve fieldCells (records readField fuel bs).1 ≤
      6*bs.length+1 := by
  induction fuel generalizing bs with
  | nil =>
    cases bs with
    | nil => simp [records, reserve]
    | cons b bs => cases b <;> simp [records, reserve, fieldCells]; omega
  | cons u fuel ih =>
    cases bs with
    | nil => simp [records, reserve]
    | cons b bs =>
      cases b with
      | false => simp [records, reserve, fieldCells]; omega
      | true =>
        have a := field_charge bs
        cases h : (readField bs).1 with
        | none => simp [records, h, reserve] at a ⊢; omega
        | some p =>
          obtain ⟨f,t⟩ := p
          specialize ih t
          cases e : (records readField fuel t).1 with
          | none =>
            simp [records, h, e, reserve] at a ih ⊢
            omega
          | some r =>
            obtain ⟨fs,s⟩ := r
            simp [records, h, e, reserve, fieldCells] at a ih ⊢
            omega

theorem reader_charge (fuel bs : List Bool) :
    (records readField fuel bs).2 ≤ 6*bs.length+1 := by
  exact (Nat.le_add_right _ _).trans (reader_reserve fuel bs)

theorem reader_cells (fuel bs : List Bool) (fs : List Field) (suffix : List Bool)
    (h : (records readField fuel bs).1 = some (fs,suffix)) :
    (records readField fuel bs).2 + fieldCells fs + 6*suffix.length ≤ 6*bs.length+1 := by
  have a := reader_reserve fuel bs
  rw [h, reserve] at a
  omega

end MRCN.Incidence.Wiring
