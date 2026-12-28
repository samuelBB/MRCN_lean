import MRCN.DecoderArithmetic

set_option autoImplicit false
namespace MRCN.Split.PermutationRuntime

open FairBits BitScorer DecoderArithmetic

/-- Ripple addition with a bounded carry, used for the factorial table. -/
def addCells : (w : ℕ) → Word w → Word w → Bool → (Word w × Bool) × ℕ
  | 0, _, _, carry => (((),carry),1)
  | w+1, x, y, carry =>
    let total := x.1.val + y.1.val + carry.toNat
    let tail := addCells w x.2 y.2 (decide (2 ≤ total))
    let low : Fin 2 := ⟨total%2,Nat.mod_lt _ (by decide)⟩
    (((low,tail.1.1),tail.1.2),tail.2+8)

theorem addCells_spec (w : ℕ) (x y : Word w) (carry : Bool) :
    value w (addCells w x y carry).1.1 +
      (if (addCells w x y carry).1.2 then 2^w else 0) =
      value w x + value w y + carry.toNat := by
  induction w generalizing carry with
  | zero => cases carry <;> simp [addCells,value]
  | succ w ih =>
    let t := x.1.val + y.1.val + carry.toNat
    let c := decide (2 ≤ t)
    let next := addCells w x.2 y.2 c
    have tail := ih x.2 y.2 c
    have hx := x.1.isLt
    have hy := y.1.isLt
    have hn : carry.toNat ≤ 1 := by cases carry <;> decide
    have lo : t%2 + 2*c.toNat = t := by
      by_cases hc : 2 ≤ t <;> simp [c,hc] <;> dsimp [t] at * <;> omega
    change value w next.1.1 + (if next.1.2 then 2^w else 0) =
      value w x.2 + value w y.2 + c.toNat at tail
    change t%2 + 2*value w next.1.1 + (if next.1.2 then 2^(w+1) else 0) =
      x.1.val + 2*value w x.2 + (y.1.val + 2*value w y.2) + carry.toNat
    rw [pow_succ]
    dsimp [t] at lo ⊢
    cases he : next.1.2 <;> simp only [he, Bool.false_eq_true, if_false, if_true] at tail ⊢ <;> omega

theorem add_value (w : ℕ) (x y : Word w) (room : value w x + value w y < 2^w) :
    value w (addCells w x y false).1.1 = value w x + value w y := by
  have e := addCells_spec w x y false
  cases h : (addCells w x y false).1.2 <;> simp [h] at e <;> omega

theorem addCells_cost (w : ℕ) (x y : Word w) (carry : Bool) :
    (addCells w x y carry).2 = 8*w+1 := by
  induction w generalizing carry with
  | zero => rfl
  | succ w ih => simp [addCells,ih,Nat.mul_add]

/-- Multiplication by a structural count, used only for factors at most the
explicit vertex count. This avoids any assumption about a multiply primitive. -/
def repeatAdd (w : ℕ) (x : Word w) : ℕ → Word w × ℕ
  | 0 => (encode w 0,w+1)
  | n+1 =>
    let tail := repeatAdd w x n
    let next := addCells w x tail.1 false
    (next.1.1,next.2+tail.2+1)

theorem repeatAdd_value (w : ℕ) (x : Word w) (n : ℕ) (room : n*value w x < 2^w) :
    value w (repeatAdd w x n).1 = n*value w x := by
  induction n with
  | zero => simp [repeatAdd,value_encode w 0 (by positivity)]
  | succ n ih =>
    rw [Nat.succ_mul] at room
    have z := ih (by omega)
    simp [repeatAdd, add_value w x _ (by rw [z]; omega), z, Nat.succ_mul, Nat.add_comm]

theorem repeatAdd_cost (w : ℕ) (x : Word w) (n : ℕ) :
    (repeatAdd w x n).2 = w+1+n*(8*w+2) := by
  induction n with
  | zero => simp [repeatAdd]
  | succ n ih => simp [repeatAdd, addCells_cost, ih, Nat.add_mul]; omega

def factorialWord (w : ℕ) : ℕ → Word w × ℕ
  | 0 => (encode w 1,w+1)
  | n+1 =>
    let prior := factorialWord w n
    let product := repeatAdd w prior.1 (n+1)
    (product.1,prior.2+product.2+1)

theorem factorialWord_value (w n : ℕ) (room : n.factorial < 2^w) :
    value w (factorialWord w n).1 = n.factorial := by
  induction n with
  | zero => exact value_encode _ _ room
  | succ n ih =>
    have h := ih ((Nat.factorial_le (Nat.le_succ n)).trans_lt room)
    change value w (repeatAdd w (factorialWord w n).1 (n+1)).1 = _
    rw [repeatAdd_value, h, Nat.factorial_succ]
    rwa [h, ← Nat.factorial_succ]

theorem factorialWord_cost (w n : ℕ) :
    (factorialWord w n).2 ≤ (n+1)^2*(10*w+4) := by
  induction n with
  | zero => simp [factorialWord]; omega
  | succ n ih =>
    simp only [factorialWord,repeatAdd_cost]
    nlinarith only [ih,Nat.zero_le n,Nat.zero_le w,Nat.zero_le (n*w)]

/-- Number of significant cells, counted on the spine of the word. -/
def significant : (w : ℕ) → Word w → ℕ
  | 0, _ => 0
  | w+1, x =>
    let t := significant w x.2
    if t = 0 then x.1.val else t+1

theorem significant_spec (w : ℕ) (x : Word w) :
    let d := significant w x
    (d = 0 ↔ value w x = 0) ∧ (0 < d → 2^(d-1) ≤ value w x ∧ value w x < 2^d) := by
  induction w with
  | zero => simp [significant,value]
  | succ w ih =>
    let d := significant w x.2
    have h := ih x.2
    change (d = 0 ↔ value w x.2 = 0) ∧
      (0 < d → 2^(d-1) ≤ value w x.2 ∧ value w x.2 < 2^d) at h
    have hx := x.1.isLt
    by_cases z : d = 0
    · have e := h.1.mp z
      change ((if d = 0 then x.1.val else d+1) = 0 ↔ x.1.val+2*value w x.2 = 0) ∧
        (0 < (if d = 0 then x.1.val else d+1) →
          2^((if d = 0 then x.1.val else d+1)-1) ≤ x.1.val+2*value w x.2 ∧
          x.1.val+2*value w x.2 < 2^(if d = 0 then x.1.val else d+1))
      have q : x.1.val = 0 ∨ x.1.val = 1 := by omega
      rcases q with a | a <;> simp [z,a,e,significant,value,d] at *
    · have p := h.2 (Nat.pos_of_ne_zero z)
      have eq : (d - 1)+1 = d := by omega
      change ((if d = 0 then x.1.val else d+1) = 0 ↔ x.1.val+2*value w x.2 = 0) ∧
        (0 < (if d = 0 then x.1.val else d+1) →
          2^((if d = 0 then x.1.val else d+1)-1) ≤ x.1.val+2*value w x.2 ∧
          x.1.val+2*value w x.2 < 2^(if d = 0 then x.1.val else d+1))
      rw [if_neg z]
      constructor
      · have nz : value w x.2 ≠ 0 := fun hz => z (h.1.mpr hz)
        omega
      ·
        intro _
        have lower : 2^d ≤ x.1.val+2*value w x.2 := by
          calc
            2^d = 2^((d-1)+1) := congrArg (fun k => 2^k) eq.symm
            _ ≤ _ := by rw [pow_succ]; omega
        simp only [Nat.add_sub_cancel,pow_succ]
        exact ⟨lower, by omega⟩

theorem significant_log (w : ℕ) (x : Word w) (pos : 0 < value w x) :
    significant w x = Nat.log 2 (value w x)+1 := by
  have s := significant_spec w x
  have h : 0 < significant w x := Nat.pos_of_ne_zero (fun e => pos.ne' (s.1.mp e))
  obtain ⟨lo,hi⟩ := s.2 h
  have eq : (significant w x - 1)+1 = significant w x := by omega
  have lg := Nat.log_eq_of_pow_le_of_lt_pow lo (by rwa [eq])
  omega

def factorialWidth (n : ℕ) := n^2+2

theorem factorial_room (n : ℕ) : 2*n.factorial ≤ 2^factorialWidth n := by
  have h : n.factorial ≤ 2^(n^2) := by
    calc
      _ ≤ n^n := Nat.factorial_le_pow n
      _ ≤ (2^n)^n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = _ := by rw [← pow_mul,pow_two]
  unfold factorialWidth
  rw [pow_add]
  norm_num
  omega

def samplerWidth (n : ℕ) : ℕ × ℕ :=
  let w := factorialWidth n
  let k := factorialWord w n
  (significant w k.1 + 15, k.2 + 2*w + 16)

theorem samplerWidth_value (n : ℕ) : (samplerWidth n).1 = FairBits.width n.factorial := by
  have pos := Nat.factorial_pos n
  have eq := factorialWord_value (factorialWidth n) n (by have h := factorial_room n; omega)
  have h := significant_log (factorialWidth n) _ (by rw [eq]; exact pos)
  simp [samplerWidth,h,eq,FairBits.width,Nat.succ_eq_add_one]

theorem samplerWidth_cost (n : ℕ) :
    (samplerWidth n).2 ≤ (n+1)^2*(10*factorialWidth n+4)+2*factorialWidth n+16 := by
  exact Nat.add_le_add_right (Nat.add_le_add_right (factorialWord_cost _ _) _) _

def choiceDigits : (n : ℕ) → ShuffleChoices n → List ℕ
  | 0, _ => []
  | n+1, c => c.1.val :: choiceDigits n c.2

private theorem choiceIndex_digits (n : ℕ) (i : Fin (n+1).factorial) :
    choiceDigits (n+1) (choiceIndex (n+1) i) =
      i.val/n.factorial :: choiceDigits n (choiceIndex n ⟨i.val%n.factorial,
        Nat.mod_lt _ (Nat.factorial_pos _)⟩) := rfl

/-- Unrank by the same mixed-radix digits as choiceIndex. The factorial divisor
at each level is built by ripple additions in the working word width. -/
def unrank (w : ℕ) : ℕ → Word w → List (Word w) × ℕ
  | 0, _ => ([],1)
  | n+1, i =>
    let factorial := factorialWord w n
    let qr := divide w factorial.1 w i
    let next := unrank w n qr.1.2
    (qr.1.1 :: next.1, factorial.2+qr.2+next.2+2)

theorem unrank_value (w n : ℕ) (i : Word w)
    (hi : value w i < n.factorial) (room : 2*n.factorial ≤ 2^w) :
    (unrank w n i).1.map (value w) = choiceDigits n (choiceIndex n ⟨value w i,hi⟩) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have hn := Nat.factorial_le (Nat.le_succ n)
    have space := (Nat.mul_le_mul_left 2 hn).trans room
    have f := factorialWord_value w n (by have h := Nat.factorial_pos n; omega)
    let qr := divide w (factorialWord w n).1 w i
    have vals := divide_values w (factorialWord w n).1 w i
      (by rw [f]; exact Nat.factorial_pos _) (by rw [f]; exact space)
    rw [f] at vals
    change value w qr.1.1 = value w i/n.factorial ∧ value w qr.1.2 = value w i%n.factorial at vals
    have lt : value w qr.1.2 < n.factorial := by rw [vals.2]; exact Nat.mod_lt _ (Nat.factorial_pos _)
    rw [choiceIndex_digits]
    change value w qr.1.1 :: (unrank w n qr.1.2).1.map (value w) = _
    rw [vals.1, ih _ lt space]
    congr 3 <;> exact Fin.ext vals.2

theorem unrank_cost (w n : ℕ) (i : Word w) :
    (unrank w n i).2 ≤ (n+1)*((n+1)^2*(10*w+4) + w+1 + w*(17*w+4)+3) := by
  let per := fun k : ℕ => (k+1)^2*(10*w+4) + w+1 + w*(17*w+4)+3
  change (unrank w n i).2 ≤ (n+1)*per n
  induction n generalizing i with
  | zero => simp [unrank,per]
  | succ n ih =>
    let d := factorialWord w n
    let q := divide w d.1 w i
    have ha := factorialWord_cost w n
    have hb := divide_cost w d.1 w i
    have hc := ih q.1.2
    have hper : per n ≤ per (n+1) := by dsimp [per]; gcongr; omega
    change d.2 + q.2 + (unrank w n q.1.2).2 + 2 ≤ (n+1+1)*per (n+1)
    calc
      _ ≤ (n+1+1)*per n := by
        change d.2 ≤ (n+1)^2*(10*w+4) at ha
        change q.2 ≤ w+1+w*(17*w+4) at hb
        rw [Nat.add_mul, Nat.one_mul]
        unfold per at *
        omega
      _ ≤ _ := Nat.mul_le_mul_left _ hper

/-- Compute the factorial divisor at the drawn word's width, decode that word
with the existing cap, and unrank an accepted residue. -/
def drawDigits (n s : ℕ) (bits : Word s) : Option (List (Word (s+2))) × ℕ :=
  let factorial := factorialWord (s+2) n
  let decoded := decodeWord s factorial.1 bits
  match decoded.1 with
  | none => (none,factorial.2+decoded.2+1)
  | some i =>
    let digits := unrank (s+2) n i
    (some digits.1,factorial.2+decoded.2+digits.2+1)

theorem drawDigits_value (n s : ℕ) (bits : Word s) (cap : n.factorial ≤ 2^s) :
    (drawDigits n s bits).1.map (List.map (value (s+2))) =
      (FairBits.decode (2^s) n.factorial (wordIndex s bits)).map
        (fun i => choiceDigits n (choiceIndex n i)) := by
  let d := factorialWord (s+2) n
  have space : 2*n.factorial ≤ 2^(s+2) := by rw [pow_add]; norm_num; omega
  have f := factorialWord_value (s+2) n (by have h := Nat.factorial_pos n; omega)
  have dec := decodeWord_value s d.1 bits
    (by change 0 < value (s+2) (factorialWord (s+2) n).1; rw [f]; exact Nat.factorial_pos _)
    (by change value (s+2) (factorialWord (s+2) n).1 ≤ 2^s; rwa [f])
  change (decodeWord s d.1 bits).1.map (value (s+2)) =
    (FairBits.decode (2^s) (value (s+2) (factorialWord (s+2) n).1) (wordIndex s bits)).map Fin.val at dec
  rw [f] at dec
  cases h : (FairBits.decode (2^s) n.factorial (wordIndex s bits)) with
  | none =>
    have un : (decodeWord s d.1 bits).1 = none := by simpa only [h,Option.map_none,Option.map_eq_none_iff] using dec
    simp [drawDigits,d,un]
  | some i =>
    cases e : (decodeWord s d.1 bits).1 with
    | none => simp [h,e] at dec
    | some x =>
      have ex : value (s+2) x = i.val := by simpa [h,e] using dec
      have lt : value (s+2) x < n.factorial := ex ▸ i.isLt
      have cast : (⟨value (s+2) x,lt⟩ : Fin n.factorial) = i := Fin.ext ex
      simp only [drawDigits, show (decodeWord s (factorialWord (s+2) n).1 bits).1 = some x from e,
        Option.map_some, unrank_value (s+2) n x lt space, cast]

theorem drawDigits_cost (n s : ℕ) (bits : Word s) :
    (drawDigits n s bits).2 ≤ (n+1)^2*(10*(s+2)+4)+60*(s+2)^2+
      (n+1)*((n+1)^2*(10*(s+2)+4)+(s+2)+1 + (s+2)*(17*(s+2)+4)+3)+1 := by
  have a := factorialWord_cost (s+2) n
  have b := decodeWord_cost s (factorialWord (s+2) n).1 bits
  unfold drawDigits
  dsimp only
  split
  · omega
  · rename_i i _
    have c := unrank_cost (s+2) n i
    omega

theorem drawDigits_capped (n : ℕ) (bits : Word (FairBits.width n.factorial)) :
    (drawDigits n (FairBits.width n.factorial) bits).1.map
      (List.map (value (FairBits.width n.factorial+2))) =
      (FairBits.decode (2^(FairBits.width n.factorial)) n.factorial
        (wordIndex (FairBits.width n.factorial) bits)).map
          (fun i => choiceDigits n (choiceIndex n i)) := by
  apply drawDigits_value
  have h := width_enough n.factorial
  omega

end MRCN.Split.PermutationRuntime
