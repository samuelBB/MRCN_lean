import MRCN.PermutationRuntime
import Mathlib.Data.Nat.ModEq

/-! Fixed-width shift-and-add multiplication. Doubling uses the ordinary
ripple adder. Both additions are charged at each multiplier position. -/
set_option autoImplicit false
namespace MRCN.Split.WordProduct
open FairBits BitScorer DecoderArithmetic PermutationRuntime

theorem add_mod (w : ℕ) (x y : Word w) :
    value w (addCells w x y false).1.1 ≡ value w x + value w y [MOD 2^w] := by
  have h := addCells_spec w x y false
  cases he : (addCells w x y false).1.2 <;> simp [he] at h
  · rw [h]
  · rw [← h]
    exact (Nat.add_mod_right _ _).symm

def product (w : ℕ) (x : Word w) : (k : ℕ) → Word k → Word w × ℕ
  | 0, _ => (encode w 0, w+1)
  | k+1, y =>
    let tail := product w x k y.2
    let dbl := addCells w tail.1 tail.1 false
    let low := if y.1.val = 0 then encode w 0 else x
    let acc := addCells w low dbl.1.1 false
    (acc.1.1, tail.2 + dbl.2 + acc.2 + w + 3)

theorem product_cost (w : ℕ) (x : Word w) (k : ℕ) (y : Word k) :
    (product w x k y).2 = w+1 + k*(17*w+5) := by
  induction k with
  | zero => simp [product]
  | succ k ih =>
    simp only [product, addCells_cost, ih]
    ring

theorem product_mod (w : ℕ) (x : Word w) (k : ℕ) (y : Word k) :
    value w (product w x k y).1 ≡ value w x * value k y [MOD 2^w] := by
  induction k with
  | zero =>
    simp only [product, value_encode w 0 (by positivity), value, mul_zero]
    exact Nat.ModEq.refl _
  | succ k ih =>
    let z := (product w x k y.2).1
    let d := (addCells w z z false).1.1
    let l := if y.1.val = 0 then encode w 0 else x
    have lo : value w l = value w x * y.1.val := by
      dsimp [l]
      split
      · rename_i h
        rw [h, mul_zero, value_encode _ _ (by positivity)]
      · rename_i h
        rw [show y.1.val = 1 by omega, mul_one]
    have hi : value w d ≡ value w x * value k y.2 + value w x * value k y.2 [MOD 2^w] :=
      (add_mod w z z).trans ((ih y.2).add (ih y.2))
    refine (add_mod w l d).trans ?_
    rw [lo, value, mul_add, ← mul_assoc, mul_comm (value w x) 2, mul_assoc, two_mul]
    exact hi.add_left _

theorem product_value (w : ℕ) (x : Word w) (k : ℕ) (y : Word k)
    (h : value w x * value k y < 2^w) :
    value w (product w x k y).1 = value w x * value k y :=
  (product_mod w x k y).eq_of_lt_of_lt (value_lt _ _) h

/-- Truncated predecessor uses the final borrow, including at zero. -/
def prior (w : ℕ) (x : Word w) : Word w × ℕ :=
  let zero := encode w 0
  let p := subCells w x zero true
  (if p.1.2 then zero else p.1.1, p.2 + w + 1)

theorem prior_spec (w : ℕ) (x : Word w) :
    value w (prior w x).1 = value w x - 1 ∧ (prior w x).2 = 9*w+2 := by
  have h := subCells_spec w x (encode w 0) true
  have a := value_lt w (subCells w x (encode w 0) true).1.1
  have e := value_encode w 0 (by positivity)
  cases b : (subCells w x (encode w 0) true).1.2 <;>
    simp [prior, b, e, subCells_cost] at h ⊢ <;> omega

end MRCN.Split.WordProduct
