import MRCN.FieldOrder

/-! Header guard for the C.3 decoder. The first field is compared with the
input length m without allocating by its value: a binary counter reaches m
at amortized charge below 2m, and one low-bit-first pass compares the two
binary spellings. An absent header fails; an empty payload is the value 0.
Charges are declared counters. `HeaderMachine` gives the machine. -/
set_option autoImplicit false
namespace MRCN.Incidence.Wiring.Header
open Split.InputParser

private theorem pn_nil : payloadNat [] = 0 := rfl

private theorem pn_cons (b : Bool) (bs : List Bool) :
    payloadNat (b :: bs) = 2 * payloadNat bs + b.toNat := Nat.bit_val _ _

/-- Increment a low-bit-first numeral. The charge is one more than the
number of leading ones (the carry chain). -/
def inc : List Bool → List Bool × ℕ
  | [] => ([true], 1)
  | false :: bs => (true :: bs, 1)
  | true :: bs => let r := inc bs; (false :: r.1, r.2 + 1)

theorem inc_value (bs : List Bool) : payloadNat (inc bs).1 = payloadNat bs + 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · simp only [inc, pn_cons]; simp
    · simp only [inc, pn_cons, ih]; simp; omega

/-- Amortization: charge plus remaining ones grows by exactly two. -/
theorem inc_potential (bs : List Bool) :
    (inc bs).2 + (inc bs).1.count true = bs.count true + 2 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [inc] at ih ⊢ <;> omega

theorem inc_bits (n : ℕ) : (inc n.bits).1 = (n+1).bits := by
  induction n using Nat.binaryRec' with
  | zero => simp [inc, Nat.one_bits]
  | bit b n hn ih =>
    rw [Nat.bits_append_bit _ _ hn]
    cases b with
    | false =>
      simp only [inc]
      rw [Nat.bit_val, Bool.toNat_false, Nat.add_zero, Nat.bit1_bits]
    | true =>
      simp only [inc, ih]
      rw [Nat.bit_val, Bool.toNat_true, show 2*n+1+1 = 2*(n+1) by omega,
        Nat.bit0_bits _ (by omega)]

/-- Count to m from the empty numeral, one increment per input symbol. -/
def countUp : ℕ → List Bool × ℕ
  | 0 => ([], 0)
  | k+1 => let r := countUp k; let s := inc r.1; (s.1, r.2 + s.2)

theorem countUp_bits (m : ℕ) : (countUp m).1 = m.bits := by
  induction m with
  | zero => simp [countUp]
  | succ k ih => simp [countUp, ih, inc_bits]

theorem countUp_exact (m : ℕ) : (countUp m).2 + m.bits.count true = 2*m := by
  induction m with
  | zero => simp [countUp]
  | succ k ih =>
    have p := inc_potential k.bits
    rw [inc_bits] at p
    simp only [countUp, countUp_bits, inc_bits]
    omega

theorem countUp_charge (m : ℕ) : (countUp m).2 ≤ 2*m := by
  have := countUp_exact m
  omega

theorem bits_length_le (m : ℕ) : m.bits.length ≤ m := by
  induction m using Nat.binaryRec' with
  | zero => simp
  | bit b n hn ih =>
    rw [Nat.bits_append_bit _ _ hn, List.length_cons, Nat.bit_val]
    cases b <;> simp at hn ⊢ <;> omega

/-- Low-bit-first comparison. acc records whether the lower bits of the
left numeral are at most those of the right one. Missing bits are zeros,
so neither spelling need be canonical. -/
def leq : Bool → List Bool → List Bool → Bool × ℕ
  | acc, [], [] => (acc, 1)
  | acc, a :: as, [] => let r := leq (acc && !a) as []; (r.1, r.2 + 1)
  | acc, [], b :: bs => let r := leq (acc || b) [] bs; (r.1, r.2 + 1)
  | acc, a :: as, b :: bs => let r := leq (if a = b then acc else b) as bs; (r.1, r.2 + 1)

/-- With acc = false the lower bits must be strictly smaller: a one is added. -/
theorem leq_spec (acc : Bool) (as bs : List Bool) :
    (leq acc as bs).1 = true ↔ payloadNat as + (!acc).toNat ≤ payloadNat bs := by
  induction as generalizing acc bs with
  | nil =>
    induction bs generalizing acc with
    | nil => cases acc <;> simp [leq, pn_nil]
    | cons b bs ih =>
      simp only [leq]
      rw [ih, pn_cons, pn_nil]
      cases b <;> cases acc <;> simp; omega
  | cons a as ih =>
    cases bs with
    | nil =>
      simp only [leq]
      rw [ih, pn_cons, pn_nil]
      cases a <;> cases acc <;> simp
    | cons b bs =>
      simp only [leq]
      rw [ih, pn_cons, pn_cons]
      cases a <;> cases b <;> cases acc <;> simp <;> omega

theorem leq_charge (acc : Bool) (as bs : List Bool) :
    (leq acc as bs).2 = max as.length bs.length + 1 := by
  fun_induction leq acc as bs with
  | case1 => simp
  | case2 _ _ _ _ ih => simp at ih ⊢; omega
  | case3 _ _ _ _ ih => simp at ih ⊢; omega
  | case4 _ _ _ _ _ r _ => simp only [r, List.length_cons]; omega

theorem leq_iff (as bs : List Bool) :
    (leq true as bs).1 = true ↔ payloadNat as ≤ payloadNat bs := by
  rw [leq_spec]
  simp

/-- The guard. The value of the header is never used to size any work. -/
def guard (m : ℕ) : List Field → Option (ℕ × List Field) × ℕ
  | [] => (none, 1)
  | f :: rest =>
    let c := countUp m
    let r := leq true f c.1
    (if r.1 then some (payloadNat f, rest) else none, c.2 + r.2 + 1)

theorem guard_absent (m : ℕ) : guard m [] = (none, 1) := rfl

theorem guard_empty_payload (m : ℕ) (rest : List Field) :
    (guard m ([] :: rest)).1 = some (0, rest) := by
  have : (leq true [] (countUp m).1).1 = true := by
    rw [leq_iff]; exact Nat.zero_le _
  simp [guard, this, payloadNat]

theorem guard_spec (m : ℕ) (fs : List Field) :
    (guard m fs).1 = match fs with
      | [] => none
      | f :: rest => if payloadNat f ≤ m then some (payloadNat f, rest) else none := by
  cases fs with
  | nil => rfl
  | cons f rest =>
    have e : (leq true f (countUp m).1).1 = decide (payloadNat f ≤ m) := by
      rw [Bool.eq_iff_iff, leq_iff, countUp_bits, payloadNat_bits]; simp
    simp only [guard, e]
    split <;> simp_all

/-- Exact declared charge on a present header. -/
theorem guard_charge (m : ℕ) (f : Field) (rest : List Field) :
    (guard m (f :: rest)).2 = (countUp m).2 + max f.length m.bits.length + 2 := by
  simp only [guard, leq_charge, countUp_bits]
  omega

/-- On a header no longer than the input, the charge is at most 3m+2. -/
theorem guard_linear (m : ℕ) (fs : List Field) (h : ∀ f ∈ fs.head?, f.length ≤ m) :
    (guard m fs).2 ≤ 3*m + 2 := by
  cases fs with
  | nil => simp [guard_absent]
  | cons f rest =>
    have hf := h f rfl
    have hs := bits_length_le m
    rw [guard_charge]
    have := countUp_charge m
    omega

/-- The counter holds the canonical binary spelling of m: logarithmic storage. -/
theorem counter_storage (m : ℕ) : (countUp m).1 = m.bits ∧ m.bits.length ≤ m :=
  ⟨countUp_bits m, bits_length_le m⟩

/-- candidate factors through the guard. -/
theorem candidate_guard (m : ℕ) (fs : List Field) :
    candidate m (fs.map payloadNat) = match (guard m fs).1 with
      | none => none
      | some (n, rest) => (readBody n (rest.map payloadNat)).map (fun D => ⟨n,D⟩) := by
  rw [guard_spec]
  cases fs with
  | nil => rfl
  | cons f rest =>
    simp only [List.map_cons, candidate]
    split <;> rfl

theorem readFields_ordered (bits : List Bool) :
    readFields bits = match FieldMachine.orderedFields bits with
      | some (fs, _) => fs.map payloadNat
      | none => [] := by
  rw [FieldMachine.orderedFields_eq, FieldMachine.fields_eq, readFields]
  split <;> simp_all

/-- decodeDiagram reads the ordered field stack, then the guard, before any
work sized by the header. -/
theorem decodeDiagram_guarded (bits : List Bool) :
    decodeDiagram bits = match FieldMachine.orderedFields bits with
      | none => none
      | some (fs, _) => match (guard bits.length fs).1 with
        | none => none
        | some (n, rest) => match readBody n (rest.map payloadNat) with
          | none => none
          | some D => if diagramBits D = bits then some ⟨n,D⟩ else none := by
  unfold decodeDiagram
  rw [readFields_ordered]
  rcases FieldMachine.orderedFields bits with _ | ⟨fs, _⟩
  · rfl
  · dsimp only
    rw [candidate_guard]
    rcases (guard bits.length fs).1 with _ | ⟨n, rest⟩
    · rfl
    · dsimp only
      rcases readBody n (rest.map payloadNat) with _ | D <;> rfl

end MRCN.Incidence.Wiring.Header
