import MRCN.WiringDecode
import MRCN.RecoversHardness

/-! Total binary function for C.3, including noncanonical and invalid inputs.
The numerical counter is for the inner reduction only. -/
set_option autoImplicit false
namespace MRCN.Incidence.Wiring
open Arrangement Arrangement.Sweep.Raw Compute

def rejectGraph : Output := ⟨0, [], 1⟩

theorem reject_bounded : rejectGraph.Bounded := by
  have valid : rejectGraph.Valid := by simp [Output.Valid, rejectGraph]
  refine ⟨valid, 1, ?_, ?_, by simp [rejectGraph], ?_⟩
  · exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  · exact fun v => Fin.elim0 v
  · exact fun i => Fin.elim0 i

theorem reject_no : ¬rejectGraph.Attains := by
  rintro ⟨valid, d, _, score⟩
  haveI : IsEmpty rejectGraph.Index := inferInstanceAs (IsEmpty (Fin 0))
  simp [Weighted.score, show rejectGraph.twiceCutoff = 1 from rfl] at score
  norm_num at score

def onInput (bits : List Bool) : Output × ℕ :=
  match decodeDiagram bits with
  | none => (rejectGraph, 0)
  | some ⟨_,D⟩ => reduceShared D

def translate (bits : List Bool) : List Bool := outputBits (onInput bits).1

theorem onInput_value {n : ℕ} (D : Diagram n) :
    onInput (diagramBits D) = reduce D := by
  simp [onInput, decodeDiagram_value, reduceShared_eq]

def stretchLanguage (bits : List Bool) : Prop :=
  ∃ (n : ℕ) (D : Diagram n), bits = diagramBits D ∧ ETR.Stretchable D

def weightedLanguage (bits : List Bool) : Prop :=
  ∃ o : Output, bits = outputBits o ∧ o.Bounded ∧ o.Attains

theorem total_spec (bits : List Bool) :
    (onInput bits).1.Bounded ∧ (stretchLanguage bits ↔ (onInput bits).1.Attains) ∧
    (translate bits).length ≤ outputBound bits.length bits.length + 7 ∧
    (onInput bits).2 ≤ workBound bits.length := by
  cases hd : decodeDiagram bits with
  | none =>
    have bad : ¬stretchLanguage bits := by
      rintro ⟨n,D,rfl,_⟩
      rw [decodeDiagram_value] at hd
      contradiction
    have len : (outputBits rejectGraph).length = 7 := by
      simp [outputBits, rejectGraph, pack, encodeFields_eq, Split.Encoded.Input.vertexFields,
        Split.Encoded.Input.natField]
    rw [translate, onInput, hd]
    exact ⟨reject_bounded, iff_of_false bad reject_no,
      len.le.trans (Nat.le_add_left _ _), Nat.zero_le _⟩
  | some p =>
    obtain ⟨n,D⟩ := p
    have e := (decodeDiagram_iff bits D).mp hd
    subst bits
    obtain ⟨b,c,_,s,w⟩ := reduction' D
    rw [translate, onInput_value]
    refine ⟨b, ⟨?_,fun h => ⟨n,D,rfl,c.mpr h⟩⟩, s.trans (Nat.le_add_right _ _), w⟩
    rintro ⟨k,E,eq,yes⟩
    rw [← onInput_value, eq, onInput_value]
    exact (correct' E).mp yes

/-- Equality of languages via the executable map on all finite bit lists. -/
theorem translate_correct (bits : List Bool) :
    stretchLanguage bits ↔ weightedLanguage (translate bits) := by
  obtain ⟨b,c,_⟩ := total_spec bits
  refine ⟨fun h => ⟨_,rfl,b,c.mp h⟩, ?_⟩
  rintro ⟨o,e,_,h⟩
  apply c.mpr
  rw [outputBits_injective e]
  exact h

end MRCN.Incidence.Wiring
