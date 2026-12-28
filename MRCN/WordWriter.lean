import MRCN.WiringDecode
import MRCN.WordFormula

/-! A serializer for little-endian words. Suppress all high zeros, then
emit the field with a unary length and a record marker. One reverse and
one fold avoid recursive descent through the entire output list. -/
set_option autoImplicit false
namespace MRCN.Incidence.Wiring
open Split Split.FairBits Split.BitScorer

def digits : (w : ℕ) → Word w → List Bool
  | 0, _ => []
  | w+1, x =>
    let tail := digits w x.2
    if x.1.val = 0 then
      if tail.isEmpty then [] else false :: tail
    else true :: tail

theorem digits_value (w : ℕ) (x : Word w) : digits w x = (value w x).bits := by
  induction w with
  | zero => simp [digits, value]
  | succ w ih =>
    rw [digits, ih, value]
    by_cases b : x.1.val = 0
    · rw [if_pos b, b, zero_add]
      by_cases z : value w x.2 = 0
      · simp [z]
      · have ne : (value w x.2).bits ≠ [] := by
          intro e
          apply z
          rw [← payloadNat_bits (value w x.2), e]
          rfl
        simp [ne, Nat.bit0_bits _ z]
    · rw [if_neg b, show x.1.val = 1 by omega, add_comm, Nat.bit1_bits]

/-- Charge a full word scan and conversion, then prefix construction,
length, append and output. The trailing list is shared. -/
def writeStep (w : ℕ) (tail : List Bool × ℕ) (x : Word w) : List Bool × ℕ :=
  let bs := digits w x
  let k := bs.length
  (true :: (List.replicate k true ++ false :: (bs ++ tail.1)),
    tail.2 + (6*w+6*k+6))

def writeWords (w : ℕ) (xs : List (Word w)) : List Bool × ℕ :=
  xs.reverse.foldl (writeStep w) ([false], 2*xs.length+1)

private theorem fold_write (w : ℕ) (xs : List (Word w)) (start : ℕ) :
    let a := xs.reverse.foldl (writeStep w) ([false],start)
    a.1 = Encoded.Input.vertexFields (xs.map (value w)) ∧
    a.2 ≤ start + xs.length*(12*w+6) := by
  induction xs with
  | nil => simp [Encoded.Input.vertexFields]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := ih
    have h := Arrangement.Serial.bits_length_le w _ (DecoderArithmetic.value_lt w x)
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      writeStep, digits_value, a, List.map_cons, Encoded.Input.vertexFields,
      Encoded.Input.natField, List.append_assoc, List.cons_append, List.length_cons,
      Nat.succ_mul xs.length]
    exact ⟨trivial, by omega⟩

theorem writeWords_spec (w : ℕ) (xs : List (Word w)) :
    (writeWords w xs).1 = encodeFields (xs.map (value w)) ∧
    (writeWords w xs).2 ≤ xs.length*(12*w+8)+1 := by
  rw [encodeFields_eq]
  have a := fold_write w xs (2*xs.length+1)
  exact ⟨a.1, a.2.trans (by apply le_of_eq; ring)⟩

def writeFields (w : ℕ) (xs : List ℕ) := writeWords w (xs.map (encode w))

theorem writeFields_spec (w : ℕ) (xs : List ℕ) (h : ∀ x ∈ xs, x < 2^w) :
    (writeFields w xs).1 = encodeFields xs ∧
    (writeFields w xs).2 ≤ xs.length*(12*w+8)+1 := by
  have a := writeWords_spec w (xs.map (encode w))
  have e : (xs.map (encode w)).map (value w) = xs := by
    rw [List.map_map]
    exact List.map_congr_left (g := id) (fun x hx => value_encode w x (h x hx)) |>.trans
      (List.map_id _)
  rw [e, List.length_map] at a
  exact a

end MRCN.Incidence.Wiring
