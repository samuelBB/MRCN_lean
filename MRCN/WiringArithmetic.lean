import MRCN.WiringLanguage
import MRCN.WordFormula

/-! Word computation of the heavy weight and doubled threshold from the
row count and total reader count. No oracle for large-integer multiplication. -/
set_option autoImplicit false
namespace MRCN.Incidence.Wiring
open Compute Split Split.FairBits Split.BitScorer Split.WordFormula
open Arrangement.Sweep.Raw

private def twoF := plus one one
private def threeF := plus twoF one
private def massF := plus (times (plus twoF twoF) right) (times threeF left)
def weightF := plus (times massF massF) one
def cutoffF :=
  plus (times (times left prev) (times weightF weightF))
    (times (times twoF weightF)
      (plus (plus right left) (times prev (plus (times threeF right) (times twoF left)))))

theorem weightF_eval (rs : List (List Sign)) :
    weightF.eval rs.length (weightSum rs) = coreWeight rs := by
  rw [coreWeight, pow_two]
  rfl

theorem cutoffF_eval (rs : List (List Sign)) :
    cutoffF.eval rs.length (weightSum rs) =
      twiceThreshold rs.length (weightSum rs) (coreWeight rs) := by
  rw [twiceThreshold, pow_two, ← weightF_eval]
  rfl

def arithmetic (w : ℕ) (r s : Word w) : (Word w × Word w) × ℕ :=
  let a := weightF.run w r s
  let b := cutoffF.run w r s
  ((a.1,b.1),a.2+b.2)

def arithmeticBudget (w : ℕ) := (weightF.nodes + cutoffF.nodes) * nodeBudget w

theorem arithmetic_cost (w : ℕ) (r s : Word w) :
    (arithmetic w r s).2 ≤ arithmeticBudget w := by
  rw [arithmeticBudget, add_mul]
  exact Nat.add_le_add (cost w r s weightF) (cost w r s cutoffF)

theorem count_room (d : Input) (k : ℕ) (h : volume d < 2^k) :
    (table d).length < 2^fieldWidth k ∧ weightSum (table d) < 2^fieldWidth k ∧
      coreWeight (table d) < 2^fieldWidth k := by
  let c := 2^(k+13)
  have a : c = 2^k * 8192 := by unfold c; rw [pow_add]; rfl
  have b : c^2 < 2^fieldWidth k := by
    unfold c
    rw [← pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    unfold fieldWidth
    omega
  have hc : 0 < c := by unfold c; positivity
  have m := table_count d
  rw [test_count] at m
  have s := table_signs_le d
  unfold volume at h
  have small : 4*weightSum (table d)+3*(table d).length < c := by omega
  have le : c ≤ c^2 := by nlinarith
  refine ⟨by omega, by omega, lt_of_le_of_lt ?_ b⟩
  unfold coreWeight
  nlinarith

theorem arithmetic_value (d : Input) (k : ℕ) (h : volume d < 2^k)
    (hb : (compile d).Bounded) (r s : Word (fieldWidth k))
    (hr : value (fieldWidth k) r = (table d).length)
    (hs : value (fieldWidth k) s = weightSum (table d)) :
    let w := fieldWidth k
    let out := arithmetic w r s
    value w out.1.1 = coreWeight (table d) ∧ value w out.1.2 = (compile d).twiceCutoff ∧
      out.2 ≤ arithmeticBudget w := by
  have hw : 0 < fieldWidth k := by unfold fieldWidth; omega
  have a : weightF.eval (value (fieldWidth k) r) (value (fieldWidth k) s) =
      coreWeight (table d) := by rw [hr,hs,weightF_eval]
  have b : cutoffF.eval (value (fieldWidth k) r) (value (fieldWidth k) s) =
      (compile d).twiceCutoff := by rw [hr,hs,cutoffF_eval]; rfl
  have ha := (count_room d k h).2.2
  have hk := (output_fields d hb k h).2.1
  exact ⟨(result _ hw r s weightF (a.trans_lt ha)).trans a,
    (result _ hw r s cutoffF (b.trans_lt hk)).trans b, arithmetic_cost _ _ _⟩

end MRCN.Incidence.Wiring
