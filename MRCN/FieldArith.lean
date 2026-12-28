import MRCN.StarBounds

/-! # Multiplication and subtraction on bit fields

Counted low-bit-first routines. On canonical spellings the results are the
canonical spellings of product and truncated difference. -/
set_option autoImplicit false
namespace MRCN.FieldArith
open Split.InputParser Split.ScorerRuntime Incidence.Wiring Incidence.Wiring.Header StarOut

def twice : Field → Field
  | [] => []
  | b :: bs => false :: b :: bs

theorem twice_bits (n : ℕ) : twice n.bits = (2*n).bits := by
  by_cases h : n = 0
  · subst h; simp [twice]
  · rw [Nat.bit0_bits _ h, bit_split n h, twice]

def mul : Field → Field → Field × ℕ
  | [], _ => ([], 1)
  | x :: xs, ys =>
    let r := mul xs ys
    if x then let a := add false ys (twice r.1); (a.1, r.2 + a.2 + 2) else (twice r.1, r.2 + 2)

theorem mul_bits (a b : ℕ) : (mul a.bits b.bits).1 = (a * b).bits := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    by_cases ha : a = 0
    · subst ha; simp [mul]
    rw [bit_split a ha]
    have h := ih (a/2) (by omega)
    rcases Nat.mod_two_eq_zero_or_one a with x | x
    · have e : a * b = 2 * (a/2*b) := by
        conv_lhs => rw [show a = 2*(a/2) by omega]
        ring
      simp [mul, x, h, twice_bits, e]
    · have e : a * b = b + 2 * (a/2*b) := by
        conv_lhs => rw [show a = 2*(a/2)+1 by omega]
        ring
      simp [mul, x, h, twice_bits, add_bits, e]

theorem mul_cost (a b : ℕ) :
    (mul a.bits b.bits).2 ≤ a.bits.length * (a.bits.length + 2*b.bits.length + 5) + 1 := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    by_cases ha : a = 0
    · subst ha; simp [mul]
    have h := ih (a/2) (by omega)
    have w := bits_mul 2 (a/2*b)
    have w' := bits_mul (a/2) b
    have two : (2:ℕ).bits.length ≤ 2 := Arrangement.Serial.bits_length_le 2 2 (by decide)
    have c := add_cost false b.bits (2*(a/2*b)).bits
    have v := mul_bits (a/2) b
    rw [bit_split a ha]
    simp only [mul, v, twice_bits, List.length_cons]
    generalize (a/2).bits.length = A at *
    split <;> dsimp only <;> nlinarith

/-- Digits of a difference with a borrow. -/
def dif : Bool → Field → Field → Field × ℕ
  | _, [], _ => ([], 1)
  | c, x :: xs, [] => let r := dif (c && !x) xs []; ((x ^^ c) :: r.1, r.2 + 1)
  | c, x :: xs, y :: ys =>
    let r := dif (!x && (y || c) || x && y && c) xs ys
    ((x ^^ y ^^ c) :: r.1, r.2 + 1)

theorem payload_cons (b : Bool) (bs : Field) : payloadNat (b :: bs) = 2 * payloadNat bs + b.toNat := Nat.bit_val _ _

theorem dif_value (c : Bool) (as bs : Field) (h : payloadNat bs + c.toNat ≤ payloadNat as) :
    payloadNat (dif c as bs).1 + payloadNat bs + c.toNat = payloadNat as := by
  induction as generalizing c bs with
  | nil => simp only [dif, payloadNat] at h ⊢; omega
  | cons x xs ih =>
    cases bs with
    | nil =>
      have := ih (c && !x) []
      simp only [dif, payload_cons, show payloadNat [] = 0 from rfl] at this h ⊢
      cases x <;> cases c <;> simp at this h ⊢ <;> omega
    | cons y ys =>
      have := ih (!x && (y || c) || x && y && c) ys
      simp only [dif, payload_cons] at h ⊢
      cases x <;> cases y <;> cases c <;> simp at this h ⊢ <;> omega

theorem dif_cost (c : Bool) (as bs : Field) : (dif c as bs).2 = as.length + 1 ∧ (dif c as bs).1.length = as.length := by
  induction as generalizing c bs with
  | nil => simp [dif]
  | cons x xs ih => cases bs <;> simp [dif, ih]

/-- Attach a low digit, keeping the spelling canonical. -/
def place : Bool → Field → Field
  | false, [] => []
  | true, [] => [true]
  | b, c :: cs => b :: c :: cs

/-- Remove zeros at the high end. -/
def trim : Field → Field × ℕ
  | [] => ([], 1)
  | b :: bs => let r := trim bs; (place b r.1, r.2 + 1)

theorem trim_value (f : Field) : (trim f).1 = (payloadNat f).bits := by
  induction f with
  | nil => simp [trim, payloadNat]
  | cons b bs ih =>
    simp only [trim, ih, payload_cons]
    by_cases z : payloadNat bs = 0
    · rw [z]; cases b <;> simp [place]
    · have s := bit_split _ z
      rw [s]
      rw [place, ← s]
      cases b
      · simp [Nat.bit0_bits _ z]
      · simp [Nat.bit1_bits]

theorem trim_cost (f : Field) : (trim f).2 = f.length + 1 := by
  induction f with
  | nil => rfl
  | cons b bs ih => simp [trim, ih]

/-- Truncated subtraction. -/
def sub (a b : Field) : Field × ℕ :=
  let t := leq true b a
  if t.1 then let d := dif false a b; let r := trim d.1; (r.1, t.2 + d.2 + r.2 + 1) else ([], t.2 + 1)

theorem sub_bits (a b : ℕ) : (sub a.bits b.bits).1 = (a - b).bits := by
  have l := leq_iff b.bits a.bits
  rw [payloadNat_bits, payloadNat_bits] at l
  unfold sub
  by_cases h : b ≤ a
  · have v := dif_value false a.bits b.bits (by simpa [payloadNat_bits] using h)
    simp only [payloadNat_bits, Bool.toNat_false, Nat.add_zero] at v
    simp only [l.mpr h, if_true, trim_value]
    congr 1
    omega
  · have : (leq true b.bits a.bits).1 = false := by rw [← Bool.not_eq_true, l]; exact h
    simp only [this, Bool.false_eq_true, if_false]
    rw [Nat.sub_eq_zero_of_le (by omega), Nat.zero_bits]

theorem sub_cost (a b : Field) : (sub a b).2 ≤ 3*a.length + b.length + 4 := by
  have t := leq_charge true b a
  have d := dif_cost false a b
  have r := trim_cost (dif false a b).1
  unfold sub
  dsimp only
  split <;> dsimp only <;> omega

/-- Halving drops the low digit. -/
theorem half_bits (a : ℕ) : a.bits.tail = (a/2).bits := by
  by_cases h : a = 0
  · subst h; simp
  · rw [bit_split a h, List.tail_cons]

end MRCN.FieldArith
