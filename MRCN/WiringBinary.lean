import MRCN.WiringStream

/-! Binary C.3 reduction. The reader shares its parse with the validator.
The counter includes field reading and the declared production charges.
Validation, payload conversion and machine simulation remain separate. -/
set_option autoImplicit false
namespace MRCN.Incidence.Wiring
open Split.InputParser Arrangement.Sweep.Raw

def validate (bits : List Bool) (r : Option (List Field × List Bool)) : Option AnyDiagram :=
  let xs := match r with
    | some (fields, []) => fields.map payloadNat
    | _ => []
  match candidate bits.length xs with
  | some ⟨k,D⟩ => if diagramBits D = bits then some ⟨k,D⟩ else none
  | none => none

theorem validate_eq (bits : List Bool) :
    validate bits (records readField bits bits).1 = decodeDiagram bits := rfl

def dispatch (m : ℕ) : Option AnyDiagram → List Bool × ℕ
  | some ⟨_,D⟩ => produce m D
  | none => ([true,false,true,true,false,true,false],7)

theorem dispatch_none (m : ℕ) : dispatch m none = (outputBits rejectGraph,7) := by
  simp [dispatch,outputBits,rejectGraph,pack,encodeFields_eq,Split.Encoded.Input.vertexFields,
    Split.Encoded.Input.natField]

def binary (bits : List Bool) : List Bool × ℕ :=
  let r := records readField bits bits
  let p := dispatch bits.length (validate bits r.1)
  (p.1,r.2 + p.2)

def binaryBound (m : ℕ) := 6*m+1 + (produceBound m + 7)

theorem dispatch_spec (bits : List Bool) :
    let p := dispatch bits.length (decodeDiagram bits)
    p.1 = translate bits ∧ p.2 ≤ produceBound bits.length + 7 := by
  cases hd : decodeDiagram bits with
  | none =>
    simp only [dispatch_none,translate,onInput,hd]
    exact ⟨trivial,Nat.le_add_left _ _⟩
  | some p =>
    obtain ⟨n,D⟩ := p
    have e := (decodeDiagram_iff bits D).mp hd
    subst bits
    have a := produce_spec _ D (diagram_lower D)
    simp only [dispatch,translate,onInput_value]
    exact ⟨a.1,a.2.trans (Nat.le_add_right _ _)⟩

theorem binary_spec (bits : List Bool) :
    (binary bits).1 = translate bits ∧ (binary bits).2 ≤ binaryBound bits.length := by
  have a := dispatch_spec bits
  simp only [binary,validate_eq]
  exact ⟨a.1,Nat.add_le_add (reader_charge bits bits) a.2⟩

theorem binary_value {n : ℕ} (D : Diagram n) :
    (binary (diagramBits D)).1 = outputBits (reduce D).1 := by
  rw [(binary_spec _).1,translate,onInput_value]

theorem binary_reject (bits : List Bool) (h : decodeDiagram bits = none) :
    binary bits = (outputBits rejectGraph,(records readField bits bits).2 + 7) := by
  simp only [binary,validate_eq,h,dispatch_none]

theorem binary_reduction (bits : List Bool) :
    (stretchLanguage bits ↔ weightedLanguage (binary bits).1) ∧
    (binary bits).1.length ≤ outputBound bits.length bits.length + 7 ∧
    (binary bits).2 ≤ binaryBound bits.length := by
  obtain ⟨e,c⟩ := binary_spec bits
  rw [e]
  exact ⟨translate_correct bits,(total_spec bits).2.2.1,c⟩

end MRCN.Incidence.Wiring
