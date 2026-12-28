import MRCN.StarBounds
import MRCN.ChargeBound

/-! # Reading a list of numbers with a charge

`numbers` recovers the fields of a coded list of numbers and rejects every
other bit list. Its declared cost is quadratic in the input length. -/
set_option autoImplicit false
namespace MRCN.Split.Sat
open StarOut DenseOut Incidence.Wiring Split.InputParser Split.ScorerRuntime Charge

/-- Parse, write the fields again and compare, and test each spelling. -/
def numbers (x : Bits) : Option (List Field) × ℕ :=
  let r := records readField x x
  match r.1 with
  | some (fs, []) =>
    let w := emitOrder fs
    let v := eqFields w.1 x
    let k := every canon fs
    (if v.1 && k.1 then some fs else none, r.2 + w.2 + v.2 + k.2)
  | _ => (none, r.2)

theorem bits_back {fs : List Field} (h : ∀ f ∈ fs, (payloadNat f).bits = f) :
    (fs.map payloadNat).map Nat.bits = fs := by
  rw [List.map_map]
  exact (List.map_congr_left fun f hf => h f hf).trans (List.map_id' _)

theorem nat_back (ks : List ℕ) : (ks.map Nat.bits).map payloadNat = ks := by
  rw [List.map_map]
  exact (List.map_congr_left fun k _ => payloadNat_bits k).trans (List.map_id' _)

theorem numbers_encode (ks : List ℕ) : (numbers (encodeFields ks)).1 = some (ks.map Nat.bits) := by
  have v := (vertices_value ks [] _ (Split.Encoded.Input.vertexFields_length _)).1
  rw [List.append_nil, ← encodeFields_eq] at v
  have a : (eqFields (emitOrder (ks.map Nat.bits)).1 (encodeFields ks)).1 = true := by
    rw [eqFields_spec, emitOrder_fields, emitOrder_value, encodeFields_eq]
  have b : (every canon (ks.map Nat.bits)).1 = true := by
    rw [every_spec]
    intro f hf
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hf
    rw [canon_spec, payloadNat_bits]
  simp only [numbers, v, a, b, Bool.and_self, if_true]

theorem numbers_some {x : Bits} {fs : List Field} (h : (numbers x).1 = some fs) :
    ∃ ks : List ℕ, x = encodeFields ks ∧ fs = ks.map Nat.bits := by
  unfold numbers at h
  dsimp only at h
  split at h
  · dsimp only at h
    split at h
    · rename_i ok
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, eqFields_spec, every_spec, canon_spec] at ok
      refine ⟨_, ?_, (bits_back ok.2).symm⟩
      rw [encodeFields_eq, ← emitOrder_value, ← emitOrder_fields, bits_back ok.2]
      exact ok.1.symm
    · contradiction
  · contradiction

/-- Bound for `numbers`, with V = 6n+1. -/
def numbersPoly : Bound :=
  let V := Bound.fixed 6*Bound.input + 1
  V + (Bound.fixed 6*V + 1) + Bound.fixed 8*(Bound.fixed 2*V + 2) + (V*(V+2) + 1)

theorem numbers_cost (x : Bits) : (numbers x).2 ≤ numbersPoly.eval x.length := by
  have r := reader_charge x x
  have e : numbersPoly.eval x.length = (6*x.length+1) + (6*(6*x.length+1)+1) + 8*(2*(6*x.length+1)+2) +
    ((6*x.length+1)*((6*x.length+1)+2)+1) := rfl
  rw [e]
  unfold numbers
  dsimp only
  split
  · rename_i fs h
    have f := reader_cells x x _ _ h
    have c : fieldCells fs ≤ 6*x.length+1 := by omega
    have w := emit_cost fs
    have v := eqFields_cost (emitOrder fs).1 x
    rw [emit_length] at v
    have k := every_cost canon fs (6*x.length+1+1) fun g hg => (canon_cost g).trans (Nat.succ_le_succ ((cells_mem hg).trans c))
    have k' := Nat.mul_le_mul_right (6*x.length+1+1+1) ((Nat.le_add_right _ _).trans c : fs.length ≤ _)
    dsimp only
    have : (6*x.length+1)*(6*x.length+1+1+1) = (6*x.length+1)*((6*x.length+1)+2) := rfl
    omega
  · dsimp only; omega

theorem bits_small {ks : List ℕ} {k : ℕ} (h : k ∈ ks) : k.bits.length ≤ (encodeFields ks).length := by
  rw [encodeFields_eq]
  induction ks with
  | nil => simp at h
  | cons a ks ih =>
    simp only [Split.Encoded.Input.vertexFields, Split.Encoded.Input.natField, List.length_cons, List.length_append,
      List.length_replicate]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

theorem count_small (ks : List ℕ) : ks.length ≤ (encodeFields ks).length := by
  rw [encodeFields_eq]; exact Split.Encoded.Input.vertexFields_length _

end MRCN.Split.Sat
