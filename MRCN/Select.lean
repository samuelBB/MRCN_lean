import MRCN.Packets
set_option autoImplicit false
noncomputable section
namespace MRCN.Copies
open Weighted Finset Record
open scoped Classical
variable {I V : Type} [Fintype I] (W : I → Row V) (r w : I → ℕ)
    (d : X r V → Pt)

def select (f : ∀ i, Index r i) : Node I V → X r V
  | .inl v => .inl (.inl v)
  | .inr (i,.inl false) => .inl (.inr (i,.inl false))
  | .inr (i,.inl true) => leaf r i (f i)
  | .inr (i,.inr s) => .inl (.inr (i,.inr s))

omit [Fintype I] in
theorem untouched (f : ∀ i, Index r i) :
    Graph.draw (light W r) d = Graph.draw (aux W) (d ∘ select r f) := by
  funext e
  rcases e with ⟨i,(_|_)|⟨v,(_|_)⟩⟩ <;> rfl

/-- Choose one actual support per row to maximize its crossings against
all light edges. We bound the core-core part independently. -/
theorem project :
    ∃ y : Node I V → Pt, (∀ b, Grid d b → Grid y b) ∧
      Weighted.score (edges W r) (wt W r w) d +
      (∑ i, charge W (effective r w) y i) ≤ reference W (effective r w) + mass (rate W)^2 := by
  let e := Graph.draw (heavy r) d
  let l := Graph.draw (light W r) d
  let val := fun i (j : Index r i) => against (rate W) l (e ⟨i,j⟩)
  choose f _ best using fun i => exists_max_image univ (val i) univ_nonempty
  let y := d ∘ select r f
  have hitLight (i) : val i (f i) = ∑ j, interaction W y i j := by
    have eq : e ⟨i,f i⟩ = Graph.draw hubs y i := rfl
    dsimp only [val,l]
    rw [eq,untouched W r d f]
    change against (rate W) (Graph.draw (aux W) y) _ = _
    simp only [against,Light,Fintype.sum_sigma,row_account]
  refine ⟨y,fun _ g i => g (select r f i),?_⟩
  have meet : (∑ c : Core r, (w c.1:ℝ)*against (rate W) l (e c)) ≤
      ∑ i, (effective r w i:ℝ)*∑ j, interaction W y i j := by
    rw [← packets r w (fun i => ∑ j, interaction W y i j)]
    apply sum_le_sum
    rintro ⟨i,j⟩ _
    exact mul_le_mul_of_nonneg_left ((best i j (mem_univ _)).trans_eq (hitLight i)) (by positivity)
  have bills := sum_le_sum (s:=univ) fun i _ => row_budget W (effective r w) y i
  rw [sum_add_distrib] at bills
  have eq : Graph.draw (edges W r) d = Sum.elim e l := by funext i; cases i <;> rfl
  rw [asSum,eq,wt,split_score,reference]
  have h : sumScore (fun i : Core r => w i.1) e ≤ top (effective r w) := limit r w d
  linarith only [h,meet,bills,(bounds (rate W) l).2]

theorem attain [Fintype V] (src : Feasible W) :
    ∃ d, Graph.gp d ∧ reference W (effective r w) ≤
      Weighted.score (edges W r) (wt W r w) d := by
  obtain ⟨y,_,h⟩ := completeness W (effective r w) src
  obtain ⟨u,g,t⟩ := improve (edges W r) (wt W r w) (repeatDraw r y)
  rw [lift_score] at t
  exact ⟨u,g,h.trans t⟩
end MRCN.Copies
