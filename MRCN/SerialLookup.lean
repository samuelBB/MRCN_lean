import MRCN.SerialCost

/-! A single recursive descent for the charged lookup used by the wiring compiler.
The count includes a visit to the empty list on a miss. -/
set_option autoImplicit false
namespace MRCN.Arrangement.Serial

variable {α : Type}

/-- Keep both components of the recursive result from one call. -/
def getShared : List α → ℕ → Option α × ℕ
  | [], _ => (none, 1)
  | x :: _, 0 => (some x, 1)
  | _ :: xs, i + 1 =>
    let (item, cost) := getShared xs i
    (item, cost + 1)

theorem getShared_eq (xs : List α) (i : ℕ) : getShared xs i = getC xs i := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      cases h : getC xs i
      simp only [getShared, getC, ih, h]

theorem getShared_spec (xs : List α) (i : ℕ) :
    getShared xs i = (xs[i]?, min i xs.length + 1) := by
  induction xs generalizing i with
  | nil => simp [getShared]
  | cons x xs ih =>
    cases i with
    | zero => simp [getShared]
    | succ i =>
      simp only [getShared, ih, List.getElem?_cons_succ, List.length_cons, Prod.mk.injEq]
      exact ⟨trivial, by omega⟩

end MRCN.Arrangement.Serial
