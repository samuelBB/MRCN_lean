import MRCN.WiringShared

/-! Total input validator for the C.3 field stream. Never enumerate a
wire domain until the decoded size has been checked against the input.
A final encoding comparison enforces canonical spelling of every field. -/
set_option autoImplicit false
namespace MRCN.Incidence.Wiring
open Arrangement.Sweep.Raw
variable {n : ℕ}

private def asIndex (i : Fin n) (x : ℕ) : Fin n :=
  if h : x < n then ⟨x,h⟩ else i

private def forwardRank (xs : List ℕ) (i : Fin n) :=
  asIndex i (xs[i.val]?.getD n)

private def inverseRank (xs : List ℕ) (j : Fin n) :=
  asIndex j (xs.idxOf j.val)

/-- A candidate permutation. Out-of-range fallbacks are rejected by the
final re-encoding comparison in decodeDiagram. -/
def readRanks (n : ℕ) (xs : List ℕ) : Option (Fin n ≃ Fin n) :=
  let f := forwardRank (n := n) xs
  let g := inverseRank (n := n) xs
  if h : ∀ i, g (f i) = i then
    some ⟨f, g, h, Function.LeftInverse.rightInverse_of_card_le h le_rfl⟩
  else none

theorem readRanks_value (σ : Fin n ≃ Fin n) :
    readRanks n (ranks σ) = some σ := by
  have at_i (i : Fin n) : (ranks σ)[i.val]'(by rw [ranks_length]; exact i.isLt) =
      (σ i).val := by simp [ranks]
  have e (i : Fin n) : forwardRank (ranks σ) i = σ i := by
    unfold forwardRank
    rw [List.getElem?_eq_getElem (show i.val < (ranks σ).length by
      rw [ranks_length]; exact i.isLt), at_i]
    simp [asIndex]
  have good (i : Fin n) : inverseRank (ranks σ) (forwardRank (ranks σ) i) = i := by
    have nd : (ranks σ).Nodup := List.nodup_ofFn.mpr (Fin.val_injective.comp σ.injective)
    have z := List.idxOf_getElem nd i.val (by rw [ranks_length]; exact i.isLt)
    rw [at_i] at z
    rw [e, inverseRank, z]
    simp [asIndex]
  simp only [readRanks, dif_pos good, Option.some.injEq]
  exact Equiv.ext e

def readWord (n : ℕ) (xs : List ℕ) : Option (List (Pos n)) :=
  if h : ∀ k ∈ xs, k+1 < n then some (xs.attachWith (fun k => k+1 < n) h)
  else none

theorem readWord_value (ks : List (Pos n)) :
    readWord n (ks.map Subtype.val) = some ks := by
  have h : ∀ k ∈ ks.map Subtype.val, k+1 < n := by
    intro k hk
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hk
    exact a.property
  rw [readWord, dif_pos h, Option.some.injEq]
  apply List.map_injective_iff.mpr (Subtype.val_injective (p := fun k : ℕ => k+1 < n))
  exact List.attachWith_map_subtype_val _

def checkDiagram (σ : Fin n ≃ Fin n) (ks : List (Pos n)) : Option (Diagram n) :=
  if h : ks.length = n*(n-1)/2 then
    let last := run σ ks
    if rev : ∀ i j, i ≠ j → (last i < last j ↔ σ j < σ i) then
      some ⟨σ, ks, h.trans (Nat.choose_two_right n).symm, rev⟩
    else none
  else none

theorem checkDiagram_value (D : Diagram n) :
    checkDiagram D.initial D.word = some D := by
  simp only [checkDiagram, dif_pos (D.length.trans (Nat.choose_two_right n)), dif_pos D.reverses]

def readBody (n : ℕ) (xs : List ℕ) : Option (Diagram n) := do
  let σ ← readRanks n (xs.take n)
  let ks ← readWord n (xs.drop n)
  checkDiagram σ ks

theorem readBody_value (D : Diagram n) :
    readBody n (ranks D.initial ++ D.word.map Subtype.val) = some D := by
  have split (xs ys : List ℕ) :
      (xs ++ ys).take xs.length = xs ∧ (xs ++ ys).drop xs.length = ys := by simp
  have s := split (ranks D.initial) (D.word.map Subtype.val)
  rw [ranks_length] at s
  rw [readBody, s.1, s.2, readRanks_value, readWord_value]
  exact checkDiagram_value D

open Split.InputParser

def payloadNat : List Bool → ℕ
  | [] => 0
  | b :: bs => Nat.bit b (payloadNat bs)

theorem payloadNat_bits (x : ℕ) : payloadNat x.bits = x := by
  induction x using Nat.binaryRec' with
  | zero => simp [payloadNat]
  | bit b n hn ih => rw [Nat.bits_append_bit _ _ hn, payloadNat, ih]

/-- An absent header also represents failure. Require complete consumption. -/
def readFields (bits : List Bool) : List ℕ :=
  match (records readField bits bits).1 with
  | some (fields, []) => fields.map payloadNat
  | _ => []

theorem readFields_value (xs : List ℕ) : readFields (encodeFields xs) = xs := by
  rw [encodeFields_eq]
  have h := (vertices_value xs [] _ (Split.Encoded.Input.vertexFields_length xs)).1
  rw [List.append_nil] at h
  simp [readFields, h, List.map_map, Function.comp_def, payloadNat_bits]

abbrev AnyDiagram := Σ n, Diagram n

def candidate (m : ℕ) : List ℕ → Option AnyDiagram
  | [] => none
  | n :: xs =>
    if n ≤ m then (readBody n xs).map (fun D => ⟨n,D⟩)
    else none

def decodeDiagram (bits : List Bool) : Option AnyDiagram :=
  match candidate bits.length (readFields bits) with
  | some ⟨k,D⟩ => if diagramBits D = bits then some ⟨k,D⟩ else none
  | none => none

theorem decodeDiagram_value (D : Diagram n) :
    decodeDiagram (diagramBits D) = some ⟨n,D⟩ := by
  have c : candidate (diagramBits D).length (readFields (diagramBits D)) = some ⟨n,D⟩ := by
    have e : readFields (diagramBits D) =
        n :: (ranks D.initial ++ D.word.map Subtype.val) := readFields_value _
    rw [e, candidate, if_pos (diagram_lower D), readBody_value]
    rfl
  simp [decodeDiagram, c]

theorem decodeDiagram_iff (bits : List Bool) (D : Diagram n) :
    decodeDiagram bits = some ⟨n,D⟩ ↔ bits = diagramBits D := by
  constructor
  · unfold decodeDiagram
    split
    · rename_i k d _
      split
      · rename_i e
        intro h
        exact e.symm.trans (congrArg (fun a : AnyDiagram => diagramBits a.2) (Option.some.inj h))
      · simp
    · simp
  · rintro rfl
    exact decodeDiagram_value D

end MRCN.Incidence.Wiring
