import MRCN.PartialStrip
set_option autoImplicit false
noncomputable section
namespace MRCN.Weighted
open Finset Strip
open scoped Classical
variable {I V : Type} (W : I → Row V) (skip : I → Bool)
def reduced (i : I) := relaxed (W i) (skip i)
variable (g : Guides (reduced W skip))
include g

theorem outside {i j : I} (ne : i ≠ j) :
    interaction W (drawing g) i j = outer (W j) := by
  let A := g.x i
  let B := longer (g.x i) (g.y i)
  have both (s) : Cross A B (g.x j) (g.r j s) := grow (g.bridges i j ne s)
  have no := avoid (both false) (both true)
  have q := sum_congr (s₁:=(W j).R) rfl (fun v _ => one g ne v ((W j).pos v))
  change patrol (W j) g.q (g.x j) (g.r j) A B = _
  rw [patrol,q,show cr A B (g.r j false) (g.r j true) = 0 by simp [cr,mark,no],
    show cr A B (g.x j) (g.r j false) = 1 by simp [cr,mark,both],
    show cr A B (g.x j) (g.r j true) = 1 by simp [cr,mark,both]]
  simp [outer];ring

theorem partial_entry (i j : I) :
    allowance W i j ≤ interaction W (drawing g) i j +
      (if j = i then (if skip i then ((W i).R.card:ℝ) else 0) else 0) := by
  by_cases e : i = j
  · subst j
    have ok := own_pass g i
    change allowance W i i ≤ patrol (W i) g.q (g.x i) (g.r i)
      (g.x i) (longer (g.x i) (g.y i)) + _
    rw [allowance,if_pos rfl,if_pos rfl,own_score,
      show cr (g.x i) (longer (g.x i) (g.y i)) (g.r i false) (g.r i true) = 1 by
        simp [cr,mark,ok.1],inner]
    cases s : skip i
    · have pass (v : V) (hv : v ∈ (W i).R) :
          cr (g.x i) (longer (g.x i) (g.y i)) (g.q v) (g.r i ((W i).pos v)) = 1 := by
        have q := ok.2 v (by simpa [reduced,relaxed,s] using hv)
        exact if_pos q
      rw [sum_congr rfl pass]
      simp [add_comm]
    · simp only [if_true]
      rw [add_comm ((W i).R.card:ℝ)]
      exact add_le_add (le_add_of_nonneg_right (sum_nonneg fun _ _ => mark_nn _)) le_rfl
  · rw [allowance,if_neg e,if_neg (Ne.symm e),outside W skip g e,add_zero]

variable [Fintype I] (w : I → ℕ)
def missing := ∑ i, (w i:ℝ)*(if skip i then ((W i).R.card:ℝ) else 0)

theorem partial_lower : reference W w ≤
    score (graph W) (weights W w) (drawing g) + missing W skip w := by
  have c : ∀ i j, i ≠ j → Cross (a (drawing g) i) (b (drawing g) i)
      (a (drawing g) j) (b (drawing g) j) :=
    fun i j ne => grow (swap (grow (swap (g.cores i j ne))))
  have bnd (i : I) := sum_le_sum (s:=univ) fun j _ => partial_entry W skip g i j
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true] at bnd
  have all := sum_le_sum (s:=univ) fun i _ =>
    mul_le_mul_of_nonneg_left (bnd i) (Nat.cast_nonneg (α:=ℝ) (w i))
  simp only [mul_add,sum_add_distrib] at all
  rw [reference,accounts,cores_eq w (Graph.draw hubs (drawing g)) c,missing]
  linarith only [all,(bounds (rate W) (Graph.draw (aux W) (drawing g))).1]
end MRCN.Weighted
