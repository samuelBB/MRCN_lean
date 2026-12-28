import MRCN.Bonus
import MRCN.PairTally

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
noncomputable section
open Finset
namespace MRCN.Example
open Split

abbrev Node := Graph.Vertex fixed
abbrev Path := Σ i : I, ↥(used i)

def innerEdge (e : Graph.Core fixed) := Graph.ends fixed 0 1 (.inl e)
def outerEdge (e : Residual fixed) := Graph.ends fixed 0 1 (.inr e)

def leg (p : Path) (a : Bool) := outerEdge (some ⟨p.1,p.2,a⟩)

def pathLeg : Path × Bool ≃ ReaderLabel fixed where
  toFun p := ⟨p.1.1,p.1.2,p.2⟩
  invFun e := (⟨e.1,e.2.1⟩,e.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def demand (p q : Path) : ℕ :=
  if p.1 = q.1 then
    if pol p.1 p.2.val ≠ pol q.1 q.2.val then 2 else 0
  else if p.2.val ≠ q.2.val then 1 else 0

theorem demand_total : (∑ p : Path, ∑ q : Path, demand p q) = 2 * (other + same) := by
  decide +kernel

/-- The cross-row leg choices are existential. For opposite signs in one
row the two crossings occur at the two respective ends of that row. -/
structure ReaderWitness (R : Test Node) : Prop where
  between : ∀ p q : Path, p.1 ≠ q.1 → p.2.val ≠ q.2.val →
    ∃ a b, R (leg p a) (leg q b)
  within : ∀ p q : Path, p.1 = q.1 → pol p.1 p.2.val ≠ pol q.1 q.2.val →
    ∀ a, R (leg p a) (leg q a)

variable {R : Test Node}

theorem path_lower (w : ReaderWitness R) (p q : Path) :
    demand p q ≤ ∑ a, ∑ b, tick (R (leg p a) (leg q b)) := by
  unfold demand
  split
  · rename_i row
    split
    · rename_i diff
      simp only [Fintype.sum_bool,yes (w.within p q row diff true),
        yes (w.within p q row diff false)]
      omega
    · exact Nat.zero_le _
  · rename_i row
    split
    · rename_i diff
      obtain ⟨a,b,h⟩ := w.between p q row diff
      cases a <;> cases b <;> simp only [Fintype.sum_bool,yes h] <;> omega
    · exact Nat.zero_le _

theorem reader_lower (law : Law R) (w : ReaderWitness R) :
    other + same ≤ Split.score outerEdge R := by
  apply le_of_mul_le_mul_left _ (by decide : (0 : ℕ) < 2)
  rw [← demand_total,Split.double _ law]
  let t := fun e f => tick (R (outerEdge e) (outerEdge f))
  have reindex (f : Residual fixed → ℕ) :
      ∑ e, f e = f none + ∑ p : Path, ∑ a : Bool, f (some (pathLeg (p,a))) := by
    rw [Fintype.sum_option,← Equiv.sum_comp pathLeg (fun r => f (some r)),
      Fintype.sum_prod_type]
  change _ ≤ ∑ e, ∑ f, t e f
  rw [reindex]
  apply le_add_left
  refine sum_le_sum fun p _ => ?_
  calc
    _ ≤ ∑ q : Path, ∑ a, ∑ b, tick (R (leg p a) (leg q b)) :=
      sum_le_sum fun q _ => path_lower w p q
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun a _ => ?_
      rw [reindex]
      exact Nat.le_add_left _ _

def baseScore (R : Test Node) :=
  Split.score innerEdge R + mixed innerEdge outerEdge R

theorem score_split (law : Law R) :
    Split.score (Graph.ends fixed 0 1) R = baseScore R + Split.score outerEdge R := by
  have e : Graph.ends fixed 0 1 = Sum.elim innerEdge outerEdge := by
    funext i
    cases i <;> rfl
  rw [e,split_score _ _ law,baseScore]
  omega

theorem gap_of_readers (law : Law R) (w : ReaderWitness R)
    (core : 807658272 ≤ baseScore R) (d : Node → Pt) :
    Graph.properCount fixed 0 1 d + 104 ≤ (Split.score (Graph.ends fixed 0 1) R : ℝ) := by
  have readers := reader_lower law w
  rw [bonuses.1,bonuses.2] at readers
  have count : 807660041 ≤ Split.score (Graph.ends fixed 0 1) R := by
    rw [score_split law]
    omega
  have lifted : (807660041 : ℝ) ≤ Split.score (Graph.ends fixed 0 1) R := by exact_mod_cast count
  linarith only [lifted,actual_upper d]

end MRCN.Example
