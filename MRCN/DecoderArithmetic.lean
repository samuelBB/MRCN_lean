import MRCN.BitScorer

set_option autoImplicit false
namespace MRCN.Split.DecoderArithmetic

open FairBits BitScorer

theorem value_lt (w : ℕ) (x : Word w) : value w x < 2^w := by
  induction w with
  | zero => simp [value]
  | succ w ih =>
    have a := ih x.2
    have b := x.1.isLt
    rw [value, pow_succ]
    omega

/-- Ripple subtraction, retaining both the low word and the borrow bit. -/
def subCells : (w : ℕ) → Word w → Word w → Bool → (Word w × Bool) × ℕ
  | 0, _, _, borrow => (((),borrow),1)
  | w+1, x, y, borrow =>
    let take := y.1.val+borrow.toNat
    let tail := subCells w x.2 y.2 (decide (x.1.val < take))
    let low : Fin 2 := ⟨(x.1.val+2-take)%2, Nat.mod_lt _ (by decide)⟩
    (((low,tail.1.1),tail.1.2),tail.2+8)

theorem subCells_spec (w : ℕ) (x y : Word w) (borrow : Bool) :
    value w x + (if (subCells w x y borrow).1.2 then 2^w else 0) =
      value w y + borrow.toNat + value w (subCells w x y borrow).1.1 := by
  induction w generalizing borrow with
  | zero => cases borrow <;> simp [subCells,value]
  | succ w ih =>
    let take := y.1.val+borrow.toNat
    let b := decide (x.1.val < take)
    let r := subCells w x.2 y.2 b
    have tail := ih x.2 y.2 b
    have hx := x.1.isLt
    have hy := y.1.isLt
    have hb : borrow.toNat ≤ 1 := by cases borrow <;> decide
    have low : x.1.val + 2*b.toNat = take + (x.1.val+2-take)%2 := by
      by_cases h : x.1.val < take
      · simp [b,h]
        dsimp [take] at h ⊢
        omega
      · simp [b,h]
        dsimp [take] at h ⊢
        omega
    change value w x.2 + (if r.1.2 then 2^w else 0) = value w y.2 + b.toNat + value w r.1.1 at tail
    change x.1.val + 2*value w x.2 + (if r.1.2 then 2^(w+1) else 0) =
      y.1.val + 2*value w y.2 + borrow.toNat + ((x.1.val+2-take)%2 + 2*value w r.1.1)
    rw [pow_succ]
    dsimp [take] at low ⊢
    cases h : r.1.2 <;> simp only [h, Bool.false_eq_true, if_false, if_true] at tail ⊢ <;> omega

theorem subCells_cost (w : ℕ) (x y : Word w) (borrow : Bool) :
    (subCells w x y borrow).2 = 8*w+1 := by
  induction w generalizing borrow with
  | zero => rfl
  | succ w ih => simp [subCells, ih, Nat.mul_add]

theorem sub_value (w : ℕ) (x y : Word w) (h : value w y ≤ value w x) :
    value w (subCells w x y false).1.1 = value w x-value w y := by
  have e := subCells_spec w x y false
  have b := value_lt w (subCells w x y false).1.1
  cases he : (subCells w x y false).1.2 <;> simp [he] at e <;> omega

/-- Shift in a low bit. Discard the high bit if the result exceeds the width. -/
def shiftIn : (w : ℕ) → Fin 2 → Word w → Word w
  | 0, _, _ => ()
  | w+1, bit, x => (bit, shiftIn w x.1 x.2)

theorem shiftIn_value (w : ℕ) (bit : Fin 2) (x : Word w)
    (room : 2*value w x + bit.val < 2^w) :
    value w (shiftIn w bit x) = 2*value w x + bit.val := by
  induction w generalizing bit with
  | zero => simp [value] at room ⊢; omega
  | succ w ih =>
    have h : 2*value w x.2+x.1.val < 2^w := by
      rw [value,pow_succ] at room
      omega
    simp only [shiftIn,value,ih _ _ h]
    omega

/-- Restore one division digit. The charge includes the shift, comparison,
and the ripple subtraction on the branch that uses it. -/
def divDigit (w : ℕ) (divisor remainder : Word w) (bit : Fin 2) : (Fin 2 × Word w) × ℕ :=
  let shifted := shiftIn w bit remainder
  let cmp := compareCells w shifted divisor
  if cmp.lt then ((0,shifted),w+cmp.cost+2)
  else
    let difference := subCells w shifted divisor false
    ((1,difference.1.1),w+cmp.cost+difference.2+2)

theorem divDigit_spec (w : ℕ) (d r : Word w) (bit : Fin 2)
    (hr : value w r < value w d) (hd : 2*value w d ≤ 2^w) :
    let out := (divDigit w d r bit).1
    2*value w r + bit.val = value w d * out.1.val + value w out.2 ∧
      value w out.2 < value w d := by
  have hb := bit.isLt
  have sh := shiftIn_value w bit r (by omega)
  have test := (compare_spec w (shiftIn w bit r) d).1
  by_cases h : 2*value w r+bit.val < value w d
  · have t := test.mpr (by rwa [sh])
    simp [divDigit,t,sh,h]
  · have t : (compareCells w (shiftIn w bit r) d).lt ≠ true := by
      intro e
      exact h (by simpa [sh] using test.mp e)
    have sub := sub_value w (shiftIn w bit r) d (by rw [sh]; omega)
    simp [divDigit,t,sub,sh]
    omega

theorem divDigit_cost (w : ℕ) (d r : Word w) (bit : Fin 2) :
    (divDigit w d r bit).2 ≤ 17*w+3 := by
  cases h : (compareCells w (shiftIn w bit r) d).lt <;>
    simp [divDigit,h,compare_cost,subCells_cost] <;> omega

/-- Most-significant-first long division, with the quotient returned in the
same little-endian layout as the dividend. -/
def divide (w : ℕ) (d : Word w) : (n : ℕ) → Word n → (Word n × Word w) × ℕ
  | 0, _ => (((),encode w 0), w+1)
  | n+1, bits =>
    let tail := divide w d n bits.2
    let digit := divDigit w d tail.1.2 bits.1
    (((digit.1.1,tail.1.1),digit.1.2), tail.2+digit.2+1)

theorem divide_spec (w : ℕ) (d : Word w) (n : ℕ) (bits : Word n)
    (pos : 0 < value w d) (room : 2*value w d ≤ 2^w) :
    value n bits = value w d * value n (divide w d n bits).1.1 +
      value w (divide w d n bits).1.2 ∧ value w (divide w d n bits).1.2 < value w d := by
  induction n with
  | zero => simp [divide,value,value_encode w 0 (by positivity),pos]
  | succ n ih =>
    have step := divDigit_spec w d (divide w d n bits.2).1.2 bits.1 (ih bits.2).2 room
    have e := (ih bits.2).1
    refine ⟨?_,step.2⟩
    simp only [divide,value,Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (value w d) 2]
    rw [e]
    simp only [Nat.mul_add, Nat.mul_assoc]
    omega

theorem divide_cost (w : ℕ) (d : Word w) (n : ℕ) (bits : Word n) :
    (divide w d n bits).2 ≤ w+1+n*(17*w+4) := by
  induction n with
  | zero => simp [divide]
  | succ n ih =>
    have e := divDigit_cost w d (divide w d n bits.2).1.2 bits.1
    have h := ih bits.2
    simp [divide,Nat.add_mul]
    omega

theorem divide_values (w : ℕ) (d : Word w) (n : ℕ) (bits : Word n)
    (pos : 0 < value w d) (room : 2*value w d ≤ 2^w) :
    value n (divide w d n bits).1.1 = value n bits/value w d ∧
    value w (divide w d n bits).1.2 = value n bits%value w d := by
  obtain ⟨e,h⟩ := divide_spec w d n bits pos room
  constructor
  · rw [e, Nat.mul_add_div pos, Nat.div_eq_of_lt h, Nat.add_zero]
  · rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt h]

/-- Append one most significant cell. -/
def appendHigh : (n : ℕ) → Word n → Fin 2 → Word (n+1)
  | 0, _, high => (high,())
  | n+1, w, high => (w.1,appendHigh n w.2 high)

theorem appendHigh_value (n : ℕ) (w : Word n) (high : Fin 2) :
    value (n+1) (appendHigh n w high) = value n w + 2^n*high.val := by
  induction n with
  | zero => simp [appendHigh,value]
  | succ n ih =>
    change w.1.val + 2*value (n+1) (appendHigh n w.2 high) =
      w.1.val + 2*value n w.2 + 2^(n+1)*high.val
    rw [ih,pow_succ]
    ring

def reverseWord : (n : ℕ) → Word n → Word n
  | 0, _ => ()
  | n+1, w => appendHigh n (reverseWord n w.2) w.1

theorem reverseWord_value (n : ℕ) (bits : Word n) :
    value n (reverseWord n bits) = (wordIndex n bits).val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [reverseWord, appendHigh_value, ih]
    rfl

/-- A charged reversal, equivalent to append-at-the-end on each smaller word. -/
def reverseCharge : ℕ → ℕ
  | 0 => 1
  | n+1 => reverseCharge n + n + 2

theorem reverseCharge_bound (n : ℕ) : reverseCharge n ≤ (n+1)^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [reverseCharge]
    nlinarith

def highOne : (n : ℕ) → Word (n+1)
  | 0 => (1,())
  | n+1 => (0,highOne n)

theorem highOne_value (n : ℕ) : value (n+1) (highOne n) = 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 0 + 2*value (n+1) (highOne n) = 2^(n+1)
    rw [ih,pow_succ]
    omega

theorem decode_index (D K : ℕ) (i : Fin D) :
    (FairBits.decode D K i).map Fin.val = if i.val < D-D%K then some (i.val%K) else none := by
  let e := blockIndex D K
  have back := congrArg Fin.val (e.apply_symm_apply i)
  have size : D-D%K = K*(D/K) := by have h := Nat.div_add_mod D K; omega
  change (match e.symm i with | .inl p => some p.2 | .inr _ => none).map Fin.val = _
  cases h : e.symm i with
  | inl p =>
    rw [h] at back
    change p.2.val+K*p.1.val = i.val at back
    have z := Nat.mul_le_mul_left K (Nat.succ_le_of_lt p.1.isLt)
    rw [Nat.mul_succ] at z
    have lt : i.val < D-D%K := by have b := p.2.isLt; omega
    have rem : i.val%K = p.2.val := by
      rw [← back,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p.2.isLt]
    simp [lt,rem]
  | inr p =>
    rw [h] at back
    change D/K*K+p.val = i.val at back
    have le : D-D%K ≤ i.val := by rw [size,Nat.mul_comm]; omega
    simp [Nat.not_lt.mpr le]

/-- Use the same word index and the same accepted prefix as FairBits.decode. The
divisor is supplied as a fixed-width word, and is computed by the caller. -/
def decodeWord (n : ℕ) (divisor : Word (n+2)) (bits : Word n) : Option (Word (n+2)) × ℕ :=
  let input := reverseWord n bits
  let size := appendHigh (n+1) (highOne n) 0
  let padded := appendHigh (n+1) (appendHigh n input 0) 0
  let block := divide (n+2) divisor (n+2) size
  let threshold := subCells (n+2) size block.1.2 false
  let comparison := compareCells (n+2) padded threshold.1.1
  let cost := reverseCharge n + 4*(n+2) + block.2 + threshold.2 + comparison.cost + 2
  if comparison.lt then
    let residue := divide (n+2) divisor n input
    (some residue.1.2, cost + residue.2)
  else (none,cost)

theorem decodeWord_value (n : ℕ) (d : Word (n+2)) (bits : Word n)
    (pos : 0 < value (n+2) d) (cap : value (n+2) d ≤ 2^n) :
    (decodeWord n d bits).1.map (value (n+2)) =
      (FairBits.decode (2^n) (value (n+2) d) (wordIndex n bits)).map Fin.val := by
  let k := value (n+2) d
  let size := appendHigh (n+1) (highOne n) 0
  let input := reverseWord n bits
  let padded := appendHigh (n+1) (appendHigh n input 0) 0
  have hs : value (n+2) size = 2^n := by simp [size, appendHigh_value, highOne_value]
  have hi : value (n+2) padded = (wordIndex n bits).val := by
    simp [padded,input,appendHigh_value,reverseWord_value]
  have hd : 2*k ≤ 2^(n+2) := by rw [pow_add]; norm_num; omega
  let b := divide (n+2) d (n+2) size
  have rem := (divide_values (n+2) d (n+2) size pos hd).2
  change value (n+2) b.1.2 = value (n+2) size % k at rem
  rw [hs] at rem
  have ht := sub_value (n+2) size b.1.2 (by rw [rem,hs]; exact Nat.mod_le _ _)
  rw [hs,rem] at ht
  have c := (compare_spec (n+2) padded (subCells (n+2) size b.1.2 false).1.1).1
  rw [hi,ht] at c
  have r := (divide_values (n+2) d n input pos hd).2
  change value (n+2) (divide (n+2) d n input).1.2 = value n input % k at r
  rw [show value n input = (wordIndex n bits).val from reverseWord_value n bits] at r
  rw [decode_index]
  change (if (compareCells (n+2) padded (subCells (n+2) size b.1.2 false).1.1).lt
    then (some (divide (n+2) d n input).1.2, _) else (none, _)).1.map (value (n+2)) =
      if (wordIndex n bits).val < 2^n - 2^n % k then some ((wordIndex n bits).val % k) else none
  by_cases h : (wordIndex n bits).val < 2^n - 2^n % k
  · have t := c.mpr h
    simp only [t,if_true,if_pos h,Option.map_some,r]
  · have t : (compareCells (n+2) padded (subCells (n+2) size b.1.2 false).1.1).lt ≠ true :=
      fun e => h (c.mp e)
    simp [t,h]

theorem decodeWord_cost (n : ℕ) (d : Word (n+2)) (bits : Word n) :
    (decodeWord n d bits).2 ≤ 60*(n+2)^2 := by
  let w := n+2
  let size := appendHigh (n+1) (highOne n) 0
  let b := divide w d w size
  have a := divide_cost w d w size
  have z := divide_cost w d n (reverseWord n bits)
  have rev := reverseCharge_bound n
  unfold decodeWord
  dsimp only
  split <;> simp only [subCells_cost,compare_cost] <;>
    dsimp [w,size] at a z ⊢ <;> nlinarith only [a,z,rev,Nat.zero_le n,Nat.zero_le (n^2)]

end MRCN.Split.DecoderArithmetic
