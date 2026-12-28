import MRCN.Copies
set_option autoImplicit false
noncomputable section
namespace MRCN.Copies
open Weighted Finset
open scoped Classical
variable {I V : Type} [Fintype I] (W : I → Row V) (r w : I → ℕ)

def price (c : Core r) := w c.1
theorem flatten (F : I → I → ℝ) :
    (∑ c : Core r, ∑ d : Core r, (w c.1:ℝ)*w d.1*F c.1 d.1) =
    ∑ i, ∑ j, (effective r w i:ℝ)*effective r w j*F i j := by
  simp only [mul_assoc,← mul_sum,packets]
  exact packets r w (fun i => ∑ j, (effective r w j:ℝ)*F i j)

theorem limit (d : X r V → Pt) :
    sumScore (price r w) (Graph.draw (heavy r) d) ≤ top (effective r w) := by
  let F := fun i j : I => if i = j then (0:ℝ) else 1
  have u := flatten r w F
  unfold sumScore top
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply le_trans _ (le_of_eq (u.trans (by simp [F,mul_ite])))
  apply sum_le_sum
  intro c _
  apply sum_le_sum
  intro t _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold F
  split
  · rename_i e
    simp [Graph.draw,heavy,hit,e,cr,mark,Cross]
  · exact mark_le _

def repeatDraw (d : Node I V → Pt) : X r V → Pt
  | .inl v => d v
  | .inr ⟨i,_⟩ => b d i

omit [Fintype I] in
theorem repeated (d : Node I V → Pt) (c : Core r) :
    Graph.draw (heavy r) (repeatDraw r d) c = Graph.draw hubs d c.1 := by
  rcases c with ⟨i,(_|_)⟩ <;> rfl

theorem lift_score (d : Node I V → Pt) :
    Weighted.score (edges W r) (wt W r w) (repeatDraw r d) =
    Weighted.score (Weighted.graph W) (weights W (effective r w)) d := by
  let e := Graph.draw hubs d
  let l := Graph.draw (aux W) d
  have eq : Graph.draw (edges W r) (repeatDraw r d) =
      Sum.elim (fun c : Core r => e c.1) l := by
    funext i
    cases i with
    | inl c => exact repeated r d c
    | inr j => rfl
  have eq' : Graph.draw (Weighted.graph W) d = Sum.elim e l := by
    funext i; cases i <;> rfl
  rw [asSum,asSum,eq,eq',wt,weights,split_score,split_score]
  have co : sumScore (fun i : Core r => w i.1) (fun i => e i.1) = sumScore (effective r w) e :=
    congrArg (fun x : ℝ => x/2) (flatten r w (fun i j => hit (e i) (e j)))
  rw [co,packets r w (fun i => against (rate W) l (e i))]
end MRCN.Copies
