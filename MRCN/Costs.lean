import MRCN.Height
import MRCN.Dense
set_option autoImplicit false
noncomputable section
open Finset
namespace MRCN.Bypass

def price : ℕ → ℕ → ℕ
  | 0,_ => 1
  | h+1,v => if v = 0 ∨ v = last (h+1) then 2^(h+1)
    else if v ≤ last h + 1 then price h (v-1) else price h (v-(last h+2))

theorem leftPrice {h i : ℕ} (hi : i ≤ last h) : price (h+1) (L i) = price h i := by
  rw [price,if_neg (by unfold L; rw [last]; omega),if_pos (by unfold L; omega)]
  rw [show L i - 1 = i by unfold L; omega]

theorem rightPrice {h i : ℕ} (hi : i ≤ last h) : price (h+1) (R h i) = price h i := by
  rw [price,if_neg (by unfold R; rw [last]; omega),if_neg (by unfold R; omega)]
  rw [show R h i - (last h+2) = i by unfold R; omega]

theorem positive {h i : ℕ} : 0 < price h i := by
  induction h generalizing i with
  | zero => simp [price]
  | succ h ih => rw [price]; split_ifs <;> first | positivity | exact ih

theorem decompose {A : Type} [AddCommMonoid A] (h : ℕ) (w : ℕ → ℕ → A) :
    (∑ v ∈ range (last (h+1)+1), w v (price (h+1) v)) =
      w 0 (2^(h+1)) + w (last (h+1)) (2^(h+1)) +
      (∑ i ∈ range (last h+1), w (L i) (price h i)) +
      (∑ i ∈ range (last h+1), w (R h i) (price h i)) := by
  let f := fun v => w v (price (h+1) v)
  have e : last (h+1) = (last h+1+1)+(last h+1) := by rw [last]; omega
  have sp : (∑ v ∈ range (last (h+1)), f v) =
      (∑ v ∈ range (last h+1+1), f v) + ∑ v ∈ range (last h+1), f (R h v) := by
    rw [e,sum_range_add]; rfl
  have left : (∑ i ∈ range (last h+1), f (i+1)) =
      ∑ i ∈ range (last h+1), w (L i) (price h i) := by
    refine sum_congr rfl fun i hi => ?_
    dsimp only [f]
    rw [show i+1 = L i from Nat.add_comm _ _,leftPrice (Nat.le_of_lt_succ (mem_range.mp hi))]
  have right : (∑ i ∈ range (last h+1), f (R h i)) =
      ∑ i ∈ range (last h+1), w (R h i) (price h i) := by
    refine sum_congr rfl fun i hi => ?_
    dsimp only [f]; rw [rightPrice (Nat.le_of_lt_succ (mem_range.mp hi))]
  change (∑ v ∈ range (last (h+1)+1), f v) = _
  rw [sum_range_succ,sp,sum_range_succ' f,left,right]
  have a : f 0 = w 0 (2^(h+1)) := by simp [f,price]
  have b : f (last (h+1)) = w (last (h+1)) (2^(h+1)) := by simp [f,price]
  rw [a,b]
  ac_rfl

theorem sum_charge (h : ℕ) (w : ℕ → ℕ → ℕ) :
    (∑ v ∈ range (last h+1), w v (price h v)) = charge h w := by
  induction h generalizing w with
  | zero => norm_num [last,price,charge,sum_range_succ]
  | succ h ih =>
    rw [decompose,charge,← ih,← ih]
    
theorem sqrt_price (h : ℕ) :
    (∑ v ∈ range (last h+1), Real.sqrt (price h v)) = sqrtCost h := by
  induction h with
  | zero => norm_num [last,price,sqrtCost,sum_range_succ]
  | succ h ih =>
    rw [decompose h (fun _ s => Real.sqrt s),sqrtCost]
    simp only [Nat.cast_pow,Nat.cast_ofNat,ih]
    ring
end MRCN.Bypass
