import MRCN.Four
set_option autoImplicit false
noncomputable section
namespace MRCN.Weighted
open Finset
open scoped Classical
variable {V : Type} (T : Row V) (z : V → Pt) (c : Pt) (p : Bool → Pt) (a b : Pt)

def patrol := cr a b (p false) (p true) +
  (((T.R.card:ℝ)+1) * (cr a b c (p false) + cr a b c (p true))) +
  ∑ v ∈ T.R, (cr a b (z v) c + cr a b (z v) (p (T.pos v)))

def outer := 3*(T.R.card:ℝ)+2
def inner := (T.R.card:ℝ)+1
def Pass := Cross a b (p false) (p true) ∧ ∀ v ∈ T.R, Cross a b (z v) (p (T.pos v))

theorem avoid {a b x y q : Pt} (h : Cross a b q x) (g : Cross a b q y) : ¬Cross a b x y :=
  fun e => (strict_same h.1 g.1).not_gt e.1

theorem leg {a b u x y : Pt} (k : Cross a b x y) : cr a b u x + cr a b u y ≤ 1 := by
  by_cases e : Cross a b u x
  · have n : ¬Cross a b u y := fun g => avoid e g k
    simp [cr,mark,e,n]
  · rw [show cr a b u x = 0 by simp [cr,mark,e],zero_add]
    exact mark_le _

theorem external : patrol T z c p a b ≤ outer T := by
  unfold patrol outer
  by_cases pair : ∀ s, Cross a b c (p s)
  · have u := sum_le_sum (s:=T.R) fun v _ => leg (u:=z v) (pair (T.pos v))
    simp only [sum_const,nsmul_eq_mul,mul_one] at u
    have no := avoid (pair false) (pair true)
    rw [show cr a b (p false) (p true) = 0 by simp [cr,mark,no],
        show cr a b c (p false) = 1 by simp [cr,mark,pair],
        show cr a b c (p true) = 1 by simp [cr,mark,pair]]
    linarith only [u]
  · have h : cr a b c (p false) + cr a b c (p true) ≤ 1 := by
      unfold cr mark
      split <;> split <;> norm_num1
      exact (pair (by intro s;cases s <;> assumption)).elim
    have u := sum_le_sum (s:=T.R) fun v _ =>
      add_le_add (show cr a b (z v) c ≤ 1 from mark_le _)
        (show cr a b (z v) (p (T.pos v)) ≤ 1 from mark_le _)
    simp only [sum_const,nsmul_eq_mul] at u
    linarith only [u,mul_le_mul_of_nonneg_left h (show 0 ≤ (T.R.card:ℝ)+1 by positivity),
      show cr a b (p false) (p true) ≤ 1 from mark_le _]

theorem own_score :
    patrol T z a p a b = cr a b (p false) (p true) +
      ∑ v ∈ T.R, cr a b (z v) (p (T.pos v)) := by
  simp [patrol,cr,mark,Cross]

theorem internal : patrol T z a p a b + (if Pass T z p a b then 0 else 1) ≤ inner T := by
  let f := fun v => 1 - cr a b (z v) (p (T.pos v))
  have nn (v) : 0 ≤ f v := sub_nonneg.mpr (mark_le _)
  have eq : (∑ v ∈ T.R, f v) = T.R.card - ∑ v ∈ T.R, cr a b (z v) (p (T.pos v)) := by
    simp [f,sum_sub_distrib]
  have u := sum_nonneg (s:=T.R) fun v _ => nn v
  have cap : cr a b (p false) (p true) ≤ 1 := mark_le _
  rw [own_score,inner]
  split
  · linarith only [cap,u,eq]
  · rename_i miss
    by_cases g : Cross a b (p false) (p true)
    · have n : ¬∀ v ∈ T.R, Cross a b (z v) (p (T.pos v)) := fun y => miss ⟨g,y⟩
      push_neg at n
      obtain ⟨v,hv,bad⟩ := n
      have e := summand f nn hv
      rw [show f v = 1 by simp [f,cr,mark,bad]] at e
      linarith only [e,eq,cap]
    · rw [show cr a b (p false) (p true) = 0 by simp [cr,mark,g]]
      linarith only [u,eq]

theorem read (g : Pass T z p a b) : Realized T z (oriented a b (p false)) := by
  intro v hv
  have u := g.2 v hv
  cases e : T.pos v
  · rw [e] at u
    change (oriented a b (p false)).val (z v) < 0
    rw [oriented_value,mul_comm];exact u.1
  · rw [e] at u
    exact reader_pos g.1 u
end MRCN.Weighted
