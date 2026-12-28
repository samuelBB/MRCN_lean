import MRCN.StarCharge
import MRCN.WiringReadCost
import MRCN.SerialSize

/-! # The assembled star reduction with its cost

The program reads a bit list, validates it, counts independent edge pairs and
writes the star graph with its threshold. Its output is `translate q`, and
both output length and declared cost are cubic in the input length. -/
set_option autoImplicit false
namespace MRCN.StarOut
open Split Split.InputParser Split.ScorerRuntime DenseOut Incidence.Wiring Incidence.Wiring.Header

/-! ## Validation -/

def pairUp : List Field → Option (List Edge) × ℕ
  | [] => (some [], 1)
  | [_] => (none, 1)
  | a :: b :: xs => let r := pairUp xs; (r.1.map ((a, b) :: ·), r.2 + 1)

def flatten : List Edge → List Field × ℕ
  | [] => ([], 1)
  | e :: es => let r := flatten es; (e.1 :: e.2 :: r.1, r.2 + 1)

theorem pairUp_some (xs : List Field) (es : List Edge) (h : (pairUp xs).1 = some es) :
    xs = (flatten es).1 ∧ es.length ≤ xs.length := by
  fun_induction pairUp xs generalizing es with
  | case1 => simp only [Option.some.injEq] at h; subst h; simp [flatten]
  | case2 => contradiction
  | case3 a b xs r ih =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨fs, hf, rfl⟩ := h
    obtain ⟨e, l⟩ := ih fs hf
    refine ⟨by simp only [flatten]; rw [← e], ?_⟩
    simp only [List.length_cons]
    omega

theorem pairUp_flatten (es : List Edge) : (pairUp (flatten es).1).1 = some es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [flatten, pairUp, ih]

theorem pairUp_cost (xs : List Field) : (pairUp xs).2 ≤ xs.length + 1 := by
  fun_induction pairUp xs with
  | case1 => simp
  | case2 => simp
  | case3 a b xs r ih => simp only [r, List.length_cons] at ih ⊢; omega

theorem flatten_spell (es : List (ℕ × ℕ)) : (flatten (es.map spell)).1 = (flat es).map Nat.bits := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [flatten, spell, ih]

theorem flatten_cost (es : List Edge) : (flatten es).2 = es.length + 1 := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [flatten, ih]

/-- Tests after the fields have been read. -/
def tests (x : List Bool) (N c : Field) (rest : List Field) : Option (Field × Field × List Edge) × ℕ :=
  let w := emitOrder (N :: c :: rest)
  let v := eqFields w.1 x
  let k := every canon (N :: c :: rest)
  let p := pairUp rest
  match p.1 with
  | none => (none, w.2 + v.2 + k.2 + p.2)
  | some es =>
    let a := every (sound N) es
    let b := freshAll es
    (if v.1 && k.1 && a.1 && b.1 then some (N, c, es) else none, w.2 + v.2 + k.2 + p.2 + a.2 + b.2)

def checked (x : List Bool) : Option (Field × Field × List Edge) × ℕ :=
  let r := records readField x x
  match r.1 with
  | some (N :: c :: rest, []) => let t := tests x N c rest; (t.1, r.2 + t.2)
  | _ => (none, r.2)

theorem plain_tests (N : ℕ) (es : List (ℕ × ℕ)) :
    ((every (sound N.bits) (es.map spell)).1 = true ∧ (freshAll (es.map spell)).1 = true) ↔ Plain N es := by
  have a : (every (sound N.bits) (es.map spell)).1 = true ↔ ∀ e ∈ es, (e.1 < N ∧ e.2 < N) ∧ e.1 ≠ e.2 := by
    simp only [every_spec, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, sound_bits]
  rw [a]
  constructor
  · rintro ⟨h, f⟩
    have := (fresh_all es fun e he => (h e he).2).mp f
    exact ⟨fun e he => (h e he).1, fun e he => (h e he).2, this.1, this.2⟩
  · rintro ⟨lt, ne, nd, sw⟩
    exact ⟨fun e he => ⟨lt e he, ne e he⟩, (fresh_all es ne).mpr ⟨nd, sw⟩⟩

def unspell (e : Edge) : ℕ × ℕ := (payloadNat e.1, payloadNat e.2)

theorem mem_flatten {es : List Edge} {e : Edge} (h : e ∈ es) : e.1 ∈ (flatten es).1 ∧ e.2 ∈ (flatten es).1 := by
  induction es with
  | nil => simp at h
  | cons f es ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp [flatten]
    · have := ih h
      simp [flatten, this]

theorem tests_some {x : List Bool} {N c : Field} {rest : List Field} {o : Field × Field × List Edge}
    (h : (tests x N c rest).1 = some o) :
    ∃ N' c' es', graphBits N' c' es' = x ∧ Plain N' es' ∧ o = (N'.bits, c'.bits, es'.map spell) := by
  unfold tests at h
  cases hp : (pairUp rest).1 with
  | none => simp [hp] at h
  | some es =>
    simp only [hp] at h
    split at h
    · rename_i ok
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, eqFields_spec, every_spec, canon_spec] at ok
      obtain ⟨⟨⟨v, k⟩, a⟩, b⟩ := ok
      obtain ⟨rfl, -⟩ := pairUp_some rest es hp
      have n : N = (payloadNat N).bits := (k N (by simp)).symm
      have c' : c = (payloadNat c).bits := (k c (by simp)).symm
      have s : es = (es.map unspell).map spell := by
        rw [List.map_map]
        refine (List.map_id es).symm.trans (List.map_congr_left fun e he => ?_)
        have m := mem_flatten he
        exact Prod.ext (k e.1 (by simp [m.1])).symm (k e.2 (by simp [m.2])).symm
      refine ⟨payloadNat N, payloadNat c, es.map unspell, ?_, ?_, ?_⟩
      · rw [← v, graphBits, encodeFields_eq, ← emitOrder_value, ← emitOrder_fields, List.map_cons, List.map_cons,
          ← flatten_spell, ← s, ← n, ← c']
      · refine (plain_tests _ _).mp ?_
        rw [← s, ← n, every_spec]
        exact ⟨a, b⟩
      · rw [← s, ← n, ← c']
    · contradiction

theorem tests_value {N c : ℕ} {es : List (ℕ × ℕ)} (h : Plain N es) :
    (tests (graphBits N c es) N.bits c.bits ((flat es).map Nat.bits)).1 = some (N.bits, c.bits, es.map spell) := by
  have p : (pairUp ((flat es).map Nat.bits)).1 = some (es.map spell) := by
    rw [← flatten_spell]; exact pairUp_flatten _
  have w : (emitOrder (N.bits :: c.bits :: (flat es).map Nat.bits)).1 = graphBits N c es := by
    rw [graphBits, encodeFields_eq, ← emitOrder_value, ← emitOrder_fields, List.map_cons, List.map_cons]
  have k : (every canon (N.bits :: c.bits :: (flat es).map Nat.bits)).1 = true := by
    rw [every_spec, ← List.map_cons, ← List.map_cons]
    intro f hf
    obtain ⟨n, -, rfl⟩ := List.mem_map.mp hf
    rw [canon_spec, payloadNat_bits]
  have t := (plain_tests N es).mpr h
  have v := (eqFields_spec (graphBits N c es) (graphBits N c es)).mpr rfl
  simp only [tests, p, w, k, t.1, t.2, v]
  rfl

theorem checked_spec (x : List Bool) :
    (checked x).1 = (decode x).map fun p => (p.1.bits, p.2.1.bits, p.2.2.map spell) := by
  have back {N c : ℕ} {es : List (ℕ × ℕ)} (e : graphBits N c es = x) (h : Plain N es) :
      (checked x).1 = some (N.bits, c.bits, es.map spell) := by
    subst e
    have v := (vertices_value (N :: c :: flat es) [] _ (Split.Encoded.Input.vertexFields_length _)).1
    rw [List.append_nil, ← encodeFields_eq] at v
    change (records readField (graphBits N c es) (graphBits N c es)).1 = _ at v
    simp only [checked, v, List.map_cons]
    exact tests_value h
  cases hd : decode x with
  | some p =>
    obtain ⟨N, c, es⟩ := p
    obtain ⟨e, h⟩ := (decode_iff x N c es).mp hd
    exact back e h
  | none =>
    rw [Option.map_none]
    by_contra ne
    obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.mp ne
    have : ∃ N c es, graphBits N c es = x ∧ Plain N es := by
      unfold checked at ho
      dsimp only at ho
      split at ho
      · obtain ⟨N, c, es, e, h, -⟩ := tests_some ho
        exact ⟨N, c, es, e, h⟩
      · contradiction
    obtain ⟨N, c, es, e, h⟩ := this
    rw [(decode_iff x N c es).mpr ⟨e, h⟩] at hd
    contradiction

/-! ## Writing the star -/

/-- Spoke fields and the first unused label. Copies are charged. -/
def spokesC (N : Field) : Field → List Unit → (List Field × Field) × ℕ
  | a, [] => (([], a), 1)
  | a, _ :: ts =>
    let b := inc a
    let r := spokesC N b.1 ts
    ((N :: a :: r.1.1, r.1.2), b.2 + N.length + a.length + r.2 + 1)

/-- Add c once per ticket. -/
def sumC (c : Field) : List Unit → Field × ℕ
  | [] => ([], 1)
  | _ :: ts => let r := sumC c ts; let a := add false c r.1; (a.1, a.2 + r.2 + 1)

theorem spokes_bits (N m : ℕ) (ts : List Unit) :
    (spokesC N.bits m.bits ts).1 =
      ((flat ((List.range ts.length).map fun j => (N, m + j))).map Nat.bits, (m + ts.length).bits) := by
  induction ts generalizing m with
  | nil => rfl
  | cons u ts ih =>
    simp only [spokesC, inc_bits, ih, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      flat_cons, Nat.add_zero]
    have f : ((fun j => (N, m + j)) ∘ Nat.succ) = fun j => (N, m + 1 + j) :=
      funext fun j => Prod.ext rfl (by simp only [Function.comp]; omega)
    rw [f, show m + 1 + ts.length = m + (ts.length + 1) by omega]

theorem sum_bits (c : ℕ) (ts : List Unit) : (sumC c.bits ts).1 = (ts.length * c).bits := by
  induction ts with
  | nil => simp [sumC]
  | cons u ts ih =>
    simp only [sumC, ih, add_bits, List.length_cons]
    congr 1
    simp only [Bool.toNat_false]
    ring

/-- q units for each ticket and q more. -/
def tickets (q : ℕ) (l : List Unit) : List Unit × ℕ :=
  gather (fun _ => (List.replicate q (), q + 1)) (() :: l)

theorem tickets_length (q : ℕ) (l : List Unit) : (tickets q l).1.length = q * (l.length + 1) := by
  rw [tickets, gather_length]
  simp [Nat.mul_comm, Nat.mul_add, Nat.add_comm]

def program (q : ℕ) : Charge.Map := fun x =>
  let d := checked x
  match d.1 with
  | none => (noBits, d.2 + noBits.length)
  | some (N, c, es) =>
    let l := looseAll es
    let t := tickets q l.1
    let a := inc N
    let s := spokesC N a.1 t.1
    let k := sumC c t.1
    let f := flatten es
    let w := emitOrder (s.1.2 :: k.1 :: (f.1 ++ s.1.1))
    (w.1, d.2 + l.2 + t.2 + a.2 + s.2 + k.2 + f.2 + f.1.length + w.2)

theorem program_value (q : ℕ) (x : List Bool) : (program q x).1 = translate q x := by
  have h := checked_spec x
  cases hd : decode x with
  | none =>
    rw [hd] at h
    simp only [program, h, Option.map_none, translate, hd]
  | some p =>
    obtain ⟨N, c, es⟩ := p
    rw [hd] at h
    simp only [Option.map_some] at h
    have t : (tickets q (looseAll (es.map spell)).1).1.length = leaves q es := by
      rw [tickets_length, loose_all]; rfl
    simp only [program, h, translate, hd, inc_bits, spokes_bits, sum_bits, t, flatten_spell]
    rw [← List.map_append, ← List.map_cons, ← List.map_cons, emitOrder_fields, emitOrder_value, ← encodeFields_eq]
    unfold starBits graphBits starList spokeList
    rw [flat_append]
    have f : (fun j => (N, N + 1 + j)) = fun j => (N, N + (1 + j)) := funext fun j => by rw [Nat.add_assoc]
    rw [f, Nat.add_assoc]

end MRCN.StarOut
