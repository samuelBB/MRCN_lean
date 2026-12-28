import MRCN.Row
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace MRCN

variable {V : Type} (T : Row V) (z : V → Pt)
def core (a b : Pt) := ∑ i, ∑ j, cr a b (T.A i) (T.B j)
def side (a b c : Pt) := mark (0 < det a b c)
theorem sideOK (a b c : Pt) : 0 ≤ side a b c ∧ side a b c ≤ 1 :=
  ⟨mark_nn _,mark_le _⟩

theorem separates (a b c d : Pt) :
    cr a b c d ≤ side a b c * (1-side a b d) + (1-side a b c)*side a b d := by
  by_cases h : Cross a b c d
  · rcases diffSide h.1 with hh|hh
    · simp [cr,h,mark,side,hh.1,not_lt_of_ge hh.2.le]
    · simp [cr,h,mark,side,hh.2,not_lt_of_ge hh.1.le]
  · have h₁ := sideOK a b c
    have h₂ := sideOK a b d
    rw [cr,mark,if_neg h]
    exact add_nonneg (mul_nonneg h₁.1 (sub_nonneg.mpr h₂.2))
      (mul_nonneg (sub_nonneg.mpr h₁.2) h₂.1)

theorem halfplane (a b : Pt) :
    let x := ∑ i, side a b (T.A i)
    let y := ∑ j, (1 - side a b (T.B j))
    q T.k * (x+y) - 2*x*y ≤ (q T.k)^2 - core T a b := by
  intro x y
  have e := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ)
    (fun j _ => separates a b (T.A i) (T.B j)))
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at e
  have ca : ∑ i, (1-side a b (T.A i)) = q T.k - x := by simp [x,q,sum_sub_distrib,add_comm]
  have cb : ∑ j, side a b (T.B j) = q T.k - y := by simp [y,q,sum_sub_distrib]; ring
  rw [ca] at e
  change core T a b ≤ x*y + (q T.k - x)*(∑ j, side a b (T.B j)) at e
  rw [cb] at e
  linarith

theorem core_le (a b : Pt) : core T a b ≤ q T.k ^ 2 := by
  calc
    _ ≤ ∑ _ : Ix T.k, ∑ _ : Ix T.k, (1:ℝ) := sum_le_sum fun i _ =>
      sum_le_sum fun j _ => mark_le _
    _ = _ := by simp [q]; ring

theorem double_cost (a b : Pt) (v : V)
    (ha : Cross a b (z v) (T.A (port T v))) (hb : Cross a b (z v) (T.B (port T v))) :
    q T.k ≤ 2*(q T.k ^ 2 - core T a b) := by
  let i := port T v
  let A := fun j => side a b (T.A j)
  let B := fun j => side a b (T.B j)
  let x := ∑ j, A j
  let y := ∑ j, (1 - B j)
  have same : A i = B i := by
    have hp := strict_same ha.1 hb.1
    rcases mul_pos_iff.mp hp with s|s
    · simp [A,B,i,side,mark,s.1,s.2]
    · simp [A,B,i,side,mark,not_lt_of_ge s.1.le,not_lt_of_ge s.2.le]
  have ax : A i ≤ x := summand A (fun j => (sideOK _ _ _).1) (mem_univ i)
  have by' : 1 - B i ≤ y := summand (fun j => 1 - B j)
    (fun j => sub_nonneg.mpr (sideOK _ _ _).2) (mem_univ i)
  have ax' : 1 - A i ≤ q T.k - x := by
    have e := summand (fun j => 1-A j)
      (fun j => sub_nonneg.mpr (sideOK _ _ _).2) (mem_univ i)
    simpa [q,x,sum_sub_distrib,add_comm] using e
  have by'' : B i ≤ q T.k - y := by
    have e := summand B (fun j => (sideOK _ _ _).1) (mem_univ i)
    simpa [y,q,sum_sub_distrib,add_comm] using e
  have lower : 0 ≤ x+y-1 := by linarith
  have upper : 0 ≤ 2*q T.k - x-y-1 := by linarith
  have hp : 1 ≤ q T.k := by unfold q; linarith [Nat.cast_nonneg (α:=ℝ) T.k]
  have hh : q T.k * (x+y) - 2*x*y ≤ (q T.k)^2 - core T a b := halfplane T a b
  linarith only [hh,hp,mul_nonneg lower upper,sq_nonneg (x-y)]

theorem one_pair (a b : Pt) (v : V) :
    legs T z a b v ≤ 1 + 2 / q T.k * (q T.k ^ 2 - core T a b) := by
  have hq := qpos T.k
  have hn := mul_nonneg (div_nonneg (by norm_num : (0:ℝ) ≤ 2) hq.le)
    (sub_nonneg.mpr (core_le T a b))
  by_cases x : Cross a b (z v) (T.A (port T v))
  · by_cases y : Cross a b (z v) (T.B (port T v))
    · have ee := double_cost T z a b v x y
      have e : 1 ≤ 2 / q T.k * (q T.k ^ 2 - core T a b) := by
        rw [div_mul_eq_mul_div,le_div_iff₀ hq,one_mul]; exact ee
      simp only [legs,cr,mark,if_pos x,if_pos y]
      exact add_le_add le_rfl e
    · simp only [legs,cr,mark,if_pos x,if_neg y]; linarith
  · unfold legs
    have h : cr a b (z v) (T.B (port T v)) ≤ 1 := mark_le _
    rw [cr,mark,if_neg x]
    linarith

/-- An entire row's reader allowance against one arbitrary foreign edge. -/
theorem reader_foreign (a b : Pt) :
    (∑ v ∈ T.R, legs T z a b v) ≤
    T.R.card + 2*(T.R.card:ℝ)/q T.k * (q T.k ^ 2 - core T a b) := by
  refine (sum_le_sum (s:=T.R) (fun v _ => one_pair T z a b v)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  ring
end MRCN
