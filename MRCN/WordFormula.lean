import MRCN.WordProduct

/-! Evaluate arithmetic formulas on two input words. The predecessor leaf
uses natural subtraction on the first input. Other nodes may wrap, since
congruence suffices when the final value fits. -/
set_option autoImplicit false
namespace MRCN.Split
open FairBits BitScorer DecoderArithmetic PermutationRuntime WordProduct

inductive WordFormula where
  | left | right | prev | one
  | plus (a b : WordFormula)
  | times (a b : WordFormula)

namespace WordFormula

def eval (r s : ℕ) : WordFormula → ℕ
  | left => r
  | right => s
  | prev => r-1
  | one => 1
  | plus a b => a.eval r s + b.eval r s
  | times a b => a.eval r s * b.eval r s

def run (w : ℕ) (x y : Word w) : WordFormula → Word w × ℕ
  | left => (x,w+1)
  | right => (y,w+1)
  | prev => prior w x
  | one => (encode w 1,w+1)
  | plus a b =>
    let p := a.run w x y
    let q := b.run w x y
    let z := addCells w p.1 q.1 false
    (z.1.1,p.2+q.2+z.2+1)
  | times a b =>
    let p := a.run w x y
    let q := b.run w x y
    let z := product w p.1 w q.1
    (z.1,p.2+q.2+z.2+1)

def nodes : WordFormula → ℕ
  | plus a b | times a b => a.nodes+b.nodes+1
  | _ => 1

def nodeBudget (w : ℕ) := 17*w*w+10*w+3

theorem cost (w : ℕ) (x y : Word w) (p : WordFormula) :
    (p.run w x y).2 ≤ p.nodes * nodeBudget w := by
  have a : 9*w+2 ≤ nodeBudget w := by unfold nodeBudget; omega
  have b : w+1+w*(17*w+5)+1 ≤ nodeBudget w := by unfold nodeBudget; nlinarith
  induction p with
  | left | right | one => simp only [run, nodes, one_mul]; omega
  | prev => simp only [run, nodes, one_mul, (prior_spec _ _).2]; omega
  | plus p q hp hq =>
    simp only [run, nodes, add_mul, one_mul, addCells_cost]
    omega
  | times p q hp hq =>
    simp only [run, nodes, add_mul, one_mul, product_cost]
    omega

theorem congruent (w : ℕ) (hw : 0 < w) (x y : Word w) (p : WordFormula) :
    value w (p.run w x y).1 ≡ p.eval (value w x) (value w y) [MOD 2^w] := by
  induction p with
  | left | right => exact Nat.ModEq.refl _
  | prev => rw [run, eval, (prior_spec _ _).1]
  | one =>
    have h : 1 < 2^w := by exact Nat.one_lt_two_pow hw.ne'
    rw [run, eval, value_encode w 1 h]
  | plus p q hp hq => exact (add_mod _ _ _).trans (hp.add hq)
  | times p q hp hq => exact (product_mod _ _ _ _).trans (hp.mul hq)

theorem result (w : ℕ) (hw : 0 < w) (x y : Word w) (p : WordFormula)
    (room : p.eval (value w x) (value w y) < 2^w) :
    value w (p.run w x y).1 = p.eval (value w x) (value w y) :=
  (congruent w hw x y p).eq_of_lt_of_lt (value_lt _ _) room

end WordFormula
end MRCN.Split
