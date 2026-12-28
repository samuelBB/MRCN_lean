import MRCN.ChargeBound
import Mathlib.Algebra.BigOperators.Fin

/-! # A small language of numerical programs

A program computes numbers from a store of seven lists of naturals. It has
constants, bound variables, list lengths and entries, arithmetic, comparison
and bounded sums. `Emit` lists numbers by the same rules. `Exp.fine` is a
syntactic test: every loop limit is built from lengths, loop indices and
constants, so it is polynomially bounded. List entries may be exponentially
large; they may be used in arithmetic and comparisons but not as limits.
`Exp.wide` bounds every value of a fine program, by structural recursion and
with no further hypothesis. -/
set_option autoImplicit false
namespace MRCN.Num
open Finset Charge

namespace Bd
@[simp] theorem add (a b : Bound) (n : ℕ) : (a+b).eval n = a.eval n + b.eval n := rfl
@[simp] theorem mul (a b : Bound) (n : ℕ) : (a*b).eval n = a.eval n * b.eval n := rfl
@[simp] theorem fixed (k n : ℕ) : (Bound.fixed k).eval n = k := rfl
@[simp] theorem input (n : ℕ) : Bound.input.eval n = n := rfl
@[simp] theorem one (n : ℕ) : (1 : Bound).eval n = 1 := rfl
@[simp] theorem after (a b : Bound) (n : ℕ) : (a.after b).eval n = a.eval (b.eval n) := rfl
end Bd

abbrev Slot := Fin 7
abbrev Store := Slot → List ℕ

inductive Exp where
  | num (c : ℕ)
  | var (i : ℕ)
  | len (r : Slot)
  | get (r : Slot) (i : Exp)
  | add (a b : Exp)
  | mul (a b : Exp)
  | sub (a b : Exp)
  | half (a : Exp)
  | less (a b x y : Exp)
  | sum (n b : Exp)

namespace Exp

/-- Values. The list s holds the bound variables, innermost first. -/
def val (D : Store) : Exp → List ℕ → ℕ
  | num c, _ => c
  | var i, s => s.getD i 0
  | len r, _ => (D r).length
  | get r i, s => (D r).getD (i.val D s) 0
  | add a b, s => a.val D s + b.val D s
  | mul a b, s => a.val D s * b.val D s
  | sub a b, s => a.val D s - b.val D s
  | half a, s => a.val D s / 2
  | less a b x y, s => if a.val D s < b.val D s then x.val D s else y.val D s
  | sum n b, s => ∑ i ∈ range (n.val D s), b.val D (i :: s)

/-- No list entry contributes to the value except through a comparison. -/
def small : Exp → Bool
  | num _ | var _ | len _ => true
  | get _ _ => false
  | add a b | mul a b => a.small && b.small
  | sub a _ | half a => a.small
  | less _ _ x y => x.small && y.small
  | sum n b => n.small && b.small

/-- Every loop limit is small. -/
def fine : Exp → Bool
  | num _ | var _ | len _ => true
  | get _ i => i.fine
  | add a b | mul a b | sub a b => a.fine && b.fine
  | half a => a.fine
  | less a b x y => a.fine && b.fine && x.fine && y.fine
  | sum n b => n.small && n.fine && b.fine

/-- A bound for a small value and for the bit length of any value, when the
bound variables are at most q. -/
def wide : Exp → Bound → Bound
  | num c, _ => .fixed c
  | var _, q => q
  | len _, _ => .input
  | get _ i, q => i.wide q + .input
  | add a b, q => a.wide q + b.wide q + 1
  | mul a b, q => a.wide q * b.wide q + a.wide q + b.wide q + 1
  | sub a b, q => a.wide q + b.wide q
  | half a, q => a.wide q
  | less a b x y, q => a.wide q + b.wide q + x.wide q + y.wide q
  | sum n b, q => n.wide q * b.wide (q + n.wide q) + n.wide q + b.wide (q + n.wide q) + q + 1

end Exp

/-- Lengths are at most n and entries have at most n bits. -/
def Fits (n : ℕ) (D : Store) : Prop := ∀ r, (D r).length ≤ n ∧ ∀ x ∈ D r, x < 2^n

theorem Fits.mono {n m : ℕ} {D : Store} (h : Fits n D) (le : n ≤ m) : Fits m D :=
  fun r => ⟨(h r).1.trans le, fun x hx => ((h r).2 x hx).trans_le (Nat.pow_le_pow_right (by decide) le)⟩

theorem Fits.set {n : ℕ} {D : Store} (h : Fits n D) {r : Slot} {l : List ℕ} (a : l.length ≤ n)
    (b : ∀ x ∈ l, x < 2^n) : Fits n (Function.update D r l) := by
  intro i
  by_cases e : i = r
  · subst e; simpa using ⟨a, b⟩
  · simpa [e] using h i

theorem getD_lt {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x < B) (pos : 0 < B) (i : ℕ) : l.getD i 0 < B := by
  rw [List.getD_eq_getElem?_getD]
  cases e : l[i]? with
  | none => exact pos
  | some x => exact h x (List.mem_of_getElem? e)

theorem pow_lt {a b x : ℕ} (h : x < 2^a) (le : a ≤ b) : x < 2^b := h.trans_le (Nat.pow_le_pow_right (by decide) le)

/-- Bound variables are at most q. -/
def Env (q : Bound) (n : ℕ) (s : List ℕ) : Prop := ∀ x ∈ s, x ≤ q.eval n

theorem Env.cons {q p : Bound} {n i : ℕ} {s : List ℕ} (h : Env q n s) (hi : i ≤ p.eval n) : Env (q+p) n (i :: s) := by
  intro x hx
  rw [Bd.add]
  rcases List.mem_cons.mp hx with rfl | hx
  · omega
  · have := h x hx; omega

theorem sum_lt {N B : ℕ} {f : ℕ → ℕ} {a b : ℕ} (hN : N < 2^a) (h : ∀ i < N, f i < 2^b) (hB : a + b ≤ B) :
    ∑ i ∈ range N, f i < 2^B := by
  have s : ∑ i ∈ range N, f i ≤ N * 2^b := by
    refine (sum_le_card_nsmul _ _ (2^b) fun i hi => (h i (mem_range.mp hi)).le).trans ?_
    simp
  refine pow_lt (a := a+b) (s.trans_lt ?_) hB
  rw [pow_add]
  exact Nat.mul_lt_mul_of_pos_right hN (by positivity)

/-- Every value of a fine program is polynomially bounded in length, and
every small value is polynomially bounded. -/
theorem Exp.bound {n : ℕ} {D : Store} (hD : Fits n D) (e : Exp) : ∀ {q : Bound} {s : List ℕ}, e.fine = true →
    Env q n s → e.val D s < 2^(e.wide q).eval n ∧ (e.small = true → e.val D s ≤ (e.wide q).eval n) := by
  have up {x B : ℕ} (h : x ≤ B) : x < 2^B := h.trans_lt Nat.lt_two_pow_self
  induction e with
  | num c => intro q s _ _; exact ⟨up le_rfl, fun _ => le_rfl⟩
  | var i =>
    intro q s _ hs
    have h : s.getD i 0 ≤ q.eval n := Nat.lt_succ_iff.mp (getD_lt (fun x hx => Nat.lt_succ_of_le (hs x hx)) (Nat.succ_pos _) i)
    exact ⟨up h, fun _ => h⟩
  | len r => intro q s _ _; exact ⟨up (hD r).1, fun _ => (hD r).1⟩
  | get r i ih =>
    intro q s _ _
    exact ⟨pow_lt (getD_lt (hD r).2 (by positivity) _) (Nat.le_add_left _ _), fun h => absurd h (by simp [small])⟩
  | add a b iha ihb =>
    intro q s f hs
    simp only [fine, small, Bool.and_eq_true] at f ⊢
    obtain ⟨a1, a2⟩ := iha f.1 hs
    obtain ⟨b1, b2⟩ := ihb f.2 hs
    simp only [val, wide, Bd.add, Bd.one]
    refine ⟨?_, fun h => by have := a2 h.1; have := b2 h.2; omega⟩
    have p := pow_lt a1 (Nat.le_add_right _ ((b.wide q).eval n))
    have p' := pow_lt b1 (Nat.le_add_left _ ((a.wide q).eval n))
    rw [pow_succ]; omega
  | mul a b iha ihb =>
    intro q s f hs
    simp only [fine, small, Bool.and_eq_true] at f ⊢
    obtain ⟨a1, a2⟩ := iha f.1 hs
    obtain ⟨b1, b2⟩ := ihb f.2 hs
    simp only [val, wide, Bd.add, Bd.mul, Bd.one]
    refine ⟨pow_lt (a := (a.wide q).eval n + (b.wide q).eval n) ?_ (by omega), fun h => ?_⟩
    · rw [pow_add]; exact Nat.mul_lt_mul'' a1 b1
    · have := Nat.mul_le_mul (a2 h.1) (b2 h.2); omega
  | sub a b iha ihb =>
    intro q s f hs
    simp only [fine, small, Bool.and_eq_true] at f ⊢
    obtain ⟨a1, a2⟩ := iha f.1 hs
    simp only [val, wide, Bd.add]
    exact ⟨pow_lt ((Nat.sub_le _ _).trans_lt a1) (Nat.le_add_right _ _), fun h => by have := a2 h; omega⟩
  | half a iha =>
    intro q s f hs
    obtain ⟨a1, a2⟩ := iha f hs
    exact ⟨(Nat.div_le_self _ _).trans_lt a1, fun h => (Nat.div_le_self _ _).trans (a2 h)⟩
  | less a b x y _ _ ihx ihy =>
    intro q s f hs
    simp only [fine, small, Bool.and_eq_true] at f ⊢
    obtain ⟨x1, x2⟩ := ihx f.1.2 hs
    obtain ⟨y1, y2⟩ := ihy f.2 hs
    simp only [val, wide, Bd.add]
    split
    · exact ⟨pow_lt x1 (by omega), fun h => by have := x2 h.1; omega⟩
    · exact ⟨pow_lt y1 (by omega), fun h => by have := y2 h.2; omega⟩
  | sum m b ihm ihb =>
    intro q s f hs
    simp only [fine, small, Bool.and_eq_true] at f ⊢
    obtain ⟨m1, m2⟩ := ihm f.1.2 hs
    have mb := m2 f.1.1
    have body (i : ℕ) (hi : i < m.val D s) := ihb f.2 (hs.cons (i := i) (p := m.wide q) (by omega))
    simp only [val, wide, Bd.add, Bd.mul, Bd.one]
    refine ⟨sum_lt m1 (fun i hi => (body i hi).1) (by omega), fun h => ?_⟩
    refine (sum_le_card_nsmul _ _ _ fun i hi => (body i (mem_range.mp hi)).2 h.2).trans ?_
    rw [card_range, smul_eq_mul]
    have := Nat.mul_le_mul_right ((b.wide (q + m.wide q)).eval n) mb
    omega

/-! ## Programs that list numbers -/

inductive Emit where
  | nil
  | one (e : Exp)
  | app (a b : Emit)
  | each (n : Exp) (b : Emit)

namespace Emit

def out (D : Store) : Emit → List ℕ → List ℕ
  | nil, _ => []
  | one e, s => [e.val D s]
  | app a b, s => a.out D s ++ b.out D s
  | each n b, s => (List.range (n.val D s)).flatMap fun i => b.out D (i :: s)

def fine : Emit → Bool
  | nil => true
  | one e => e.fine
  | app a b => a.fine && b.fine
  | each n b => n.small && n.fine && b.fine

/-- A bound for the number of entries and for their bit lengths. -/
def wide : Emit → Bound → Bound
  | nil, _ => 1
  | one e, q => e.wide q + 1
  | app a b, q => a.wide q + b.wide q
  | each n b, q => n.wide q * b.wide (q + n.wide q) + n.wide q + b.wide (q + n.wide q) + q + 1

theorem bound {n : ℕ} {D : Store} (hD : Fits n D) (e : Emit) : ∀ {q : Bound} {s : List ℕ}, e.fine = true →
    Env q n s → (e.out D s).length ≤ (e.wide q).eval n ∧ ∀ x ∈ e.out D s, x < 2^(e.wide q).eval n := by
  induction e with
  | nil => intro q s _ _; exact ⟨Nat.zero_le _, fun x h => absurd h List.not_mem_nil⟩
  | one e =>
    intro q s f hs
    refine ⟨Nat.le_add_left _ _, fun x h => ?_⟩
    rw [List.mem_singleton.mp h]
    exact pow_lt (e.bound hD f hs).1 (Nat.le_add_right _ _)
  | app a b iha ihb =>
    intro q s f hs
    simp only [fine, Bool.and_eq_true] at f
    obtain ⟨a1, a2⟩ := iha f.1 hs
    obtain ⟨b1, b2⟩ := ihb f.2 hs
    simp only [out, wide, Bd.add, List.length_append, List.mem_append]
    refine ⟨by omega, ?_⟩
    rintro x (h | h)
    · exact pow_lt (a2 x h) (by omega)
    · exact pow_lt (b2 x h) (by omega)
  | each m b ihb =>
    intro q s f hs
    simp only [fine, Bool.and_eq_true] at f
    have mb := (m.bound hD f.1.2 hs).2 f.1.1
    have body (i : ℕ) (hi : i < m.val D s) := ihb f.2 (hs.cons (i := i) (p := m.wide q) (by omega))
    simp only [out, wide, Bd.add, Bd.mul, Bd.one]
    constructor
    · have h : ((List.range (m.val D s)).flatMap fun i => b.out D (i :: s)).length ≤
          m.val D s * (b.wide (q + m.wide q)).eval n := by
        rw [List.length_flatMap]
        refine (List.sum_le_card_nsmul _ ((b.wide (q + m.wide q)).eval n) ?_).trans (by simp)
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        exact (body i (List.mem_range.mp hi)).1
      have := Nat.mul_le_mul_right ((b.wide (q + m.wide q)).eval n) mb
      omega
    · intro x hx
      obtain ⟨i, hi, hx⟩ := List.mem_flatMap.mp hx
      exact pow_lt ((body i (List.mem_range.mp hi)).2 x hx) (by omega)

end Emit
end MRCN.Num
