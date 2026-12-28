import MRCN.NumberNP
import MRCN.StarTape
import MRCN.IncidenceBits

/-! # Lists of triples in the numerical language

An input with two leading numbers and a list of triples is used for weighted
graphs and for sign specifications. `tripleShape` tests that the first list of
the store has this form, and `t1`, `t2`, `t3` read the three entries. -/
set_option autoImplicit false
namespace MRCN.Num
open Finset (range sum_congr)
open Split hiding no
open Exp Incidence.Wiring

/-- Number of triples after two leading numbers. -/
def nTriples : Exp := .sum (len 0) (lt (mul (num 3) (var 0)) (sub (len 0) (num 2)))
def t1 (i : Exp) : Exp := get 0 (add (mul (num 3) i) (num 2))
def t2 (i : Exp) : Exp := get 0 (add (mul (num 3) i) (num 3))
def t3 (i : Exp) : Exp := get 0 (add (mul (num 3) i) (num 4))
def tripleShape : Exp := .and (lt (num 1) (len 0)) (eq (mul (num 3) nTriples) (sub (len 0) (num 2)))

theorem triple_at (ts : List (ℕ × ℕ × ℕ)) (i : ℕ) :
    (pack id ts).getD (3*i) 0 = (ts.getD i (0,0,0)).1 ∧ (pack id ts).getD (3*i+1) 0 = (ts.getD i (0,0,0)).2.1 ∧
      (pack id ts).getD (3*i+2) 0 = (ts.getD i (0,0,0)).2.2 := by
  induction ts generalizing i with
  | nil => simp [pack]
  | cons t ts ih =>
    have e : pack id (t :: ts) = t.1 :: t.2.1 :: t.2.2 :: pack id ts := rfl
    rw [e]
    cases i with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ i =>
      obtain ⟨a, b, c⟩ := ih i
      exact ⟨a, b, c⟩

theorem as_triples : ∀ (l : List ℕ) (m : ℕ), l.length = 3*m → ∃ ts, l = pack id ts
  | [], _, _ => ⟨[], rfl⟩
  | [_], _, h => by simp at h; omega
  | [_, _], _, h => by simp at h; omega
  | a :: b :: c :: l, m, h => by
    simp only [List.length_cons] at h
    obtain ⟨ts, e⟩ := as_triples l (m-1) (by omega)
    exact ⟨(a, b, c) :: ts, by rw [e]; rfl⟩

theorem count_thirds (n m : ℕ) (h : m ≤ n) : (∑ i ∈ range n, if 3*i < 3*m then 1 else 0) = m := by
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have : (range n).filter (fun i => 3*i < 3*m) = range m := by ext i; simp; omega
  rw [this, Finset.card_range]

section
variable {M : Store} {a b : ℕ} {ts : List (ℕ × ℕ × ℕ)}

theorem triples_val (h : M 0 = a :: b :: pack id ts) (s : List ℕ) : nTriples.val M s = ts.length := by
  have l : (M 0).length - 2 = 3*ts.length := by rw [h]; simp [pack_length]; omega
  have l' : ts.length ≤ (M 0).length := by omega
  simp only [nTriples, lt, val, List.getD_cons_zero, l]
  exact count_thirds _ _ l'

theorem t1_val (h : M 0 = a :: b :: pack id ts) (i : Exp) (s : List ℕ) : (t1 i).val M s = (ts.getD (i.val M s) (0,0,0)).1 := by
  rw [← (triple_at ts _).1]; simp [t1, val, h]
theorem t2_val (h : M 0 = a :: b :: pack id ts) (i : Exp) (s : List ℕ) : (t2 i).val M s = (ts.getD (i.val M s) (0,0,0)).2.1 := by
  rw [← (triple_at ts _).2.1]; simp [t2, val, h]
theorem t3_val (h : M 0 = a :: b :: pack id ts) (i : Exp) (s : List ℕ) : (t3 i).val M s = (ts.getD (i.val M s) (0,0,0)).2.2 := by
  rw [← (triple_at ts _).2.2]; simp [t3, val, h]

theorem triple_shape {s : List ℕ} : tripleShape.Tr M s ↔ ∃ a b ts, M 0 = a :: b :: pack id ts := by
  constructor
  · intro h
    simp only [tripleShape, tr_and, tr_lt, tr_eq] at h
    obtain ⟨h1, h2⟩ := h
    simp only [val] at h1 h2
    rcases e : M 0 with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp [e] at h1
    · simp [e] at h1
    · obtain ⟨ts, r⟩ := as_triples l (nTriples.val M s) (by rw [h2, e]; simp)
      exact ⟨a, b, ts, by rw [r]⟩
  · rintro ⟨a, b, ts, h⟩
    simp only [tripleShape, tr_and, tr_lt, tr_eq]
    refine ⟨by simp [val, h], ?_⟩
    simp only [val]
    rw [triples_val h, h]
    simp [pack_length]; omega
end

theorem tripleShape_fine : tripleShape.fine = true := by decide

end MRCN.Num
