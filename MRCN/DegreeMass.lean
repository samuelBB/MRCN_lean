import MRCN.HubDefect
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace MRCN.Split.Mass
open Finset Graph Lattice
open scoped Classical
variable {X I : Type}
variable [Fintype I] (G : I → Pair X)

def hit (v : X) (e : Pair X) := mark (e.1 = v) + mark (e.2 = v)
def deg (v : X) := ∑ i, hit v (G i)
theorem deg_nonneg (v : X) : 0 ≤ deg G v := sum_nonneg fun _ _ => add_nonneg (mark_nn _) (mark_nn _)

variable [Fintype X]
theorem integrate (f : X → ℝ) :
    ∑ v, f v * deg G v = ∑ i, (f (G i).1 + f (G i).2) := by
  simp only [deg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by simp [hit,mark,mul_add,sum_add_distrib]

theorem handshake : ∑ v, deg G v = 2*(Fintype.card I:ℝ) := by
  simpa [two_mul] using integrate G (fun _ => 1)

omit [Fintype X] in
theorem one_pair (e f : Pair X) :
    1 ≤ mark (separate e f) + (hit e.1 f + hit e.2 f) := by
  by_cases h : separate e f
  · rw [show mark (separate e f) = 1 from if_pos h]
    exact le_add_of_nonneg_right (add_nonneg (add_nonneg (mark_nn _) (mark_nn _))
      (add_nonneg (mark_nn _) (mark_nn _)))
  · have r : f.1 = e.1 ∨ f.2 = e.1 ∨ f.1 = e.2 ∨ f.2 = e.2 := by
      by_contra! b
      exact h ⟨b.1.symm,b.2.1.symm,b.2.2.1.symm,b.2.2.2.symm⟩
    have step (a b c d : Prop) (w : a ∨ b ∨ c ∨ d) :
        1 ≤ mark a + mark b + (mark c + mark d) := by
      have v := mark_nn a
      have x := mark_nn b
      have y := mark_nn c
      have z := mark_nn d
      rcases w with t|t|t|t <;> simp only [mark,t,if_true] at * <;> linarith
    exact (step _ _ _ _ r).trans (le_add_of_nonneg_left (mark_nn _))

theorem square_budget : (Fintype.card I:ℝ)*Fintype.card I ≤ 2*(independent G:ℝ) +
    ∑ v, deg G v * deg G v := by
  rw [integrate,← Hub.counted_pairs]
  have z := sum_le_sum (s:=univ) fun i _ =>
    sum_le_sum (s:=univ) fun j _ => one_pair (G i) (G j)
  simpa only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,deg] using z
end MRCN.Split.Mass
