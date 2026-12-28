import MRCN.SequentialRows
set_option autoImplicit false
namespace MRCN.Incidence.Wiring
open Compute Arrangement Arrangement.Sweep.Raw
variable {n : ℕ}

/-- The header, ranks and swap positions give one field per snapshot. -/
theorem count_bits (D : Diagram n) : count n ≤ (diagramBits D).length := by
  rw [diagramBits,encodeFields_eq]
  refine le_trans ?_ (Split.Encoded.Input.vertexFields_length _)
  simp [count,ranks_length,D.length]
  omega

theorem square_bits (D : Diagram n) : n*n ≤ 2*(diagramBits D).length := by
  have e := count_bits D
  rw [count,Nat.choose_two_right] at e
  cases n with
  | zero => simp
  | succ k =>
    rw [Nat.succ_sub_one] at e
    rw [Nat.mul_succ]
    omega

def testLimit (m : ℕ) := m*(m+1)
def squareLimit (m : ℕ) := (2*m)*((m+1)*(m+1))

theorem test_limits (D : Diagram n) :
    let m := (diagramBits D).length
    let t := (source D).lines + (source D).signs.length
    t ≤ testLimit m ∧ t*t ≤ squareLimit m := by
  have e : (source D).lines + (source D).signs.length = n*(count n+1) := by
    rw [source_length]
    change n + _ = _
    ring
  dsimp only
  rw [e]
  have hc := Nat.add_le_add_right (count_bits D) 1
  refine ⟨Nat.mul_le_mul (diagram_lower D) hc,?_⟩
  rw [mul_mul_mul_comm]
  exact Nat.mul_le_mul (square_bits D) (Nat.mul_le_mul hc hc)

def sweepWork (m : ℕ) :=
  2*m*m + (m+4*(m+m*m)+1) +
    (48*squareLimit m+12*testLimit m+30*(m+855*testLimit m+1))

theorem sweepWork_le (D : Diagram n) :
    (tableL D).2 + prepareBudget (source D) + sweepSteps (source D) ≤
      sweepWork (diagramBits D).length := by
  have hn := diagram_lower D
  have hc := count_bits D
  have hw := (tableL_length D).le.trans hc
  have hs : (source D).signs.length ≤ (diagramBits D).length * (diagramBits D).length := by
    rw [source_length]
    exact Nat.mul_le_mul hc hn
  have hv : (source D).witnesses ≤ (diagramBits D).length := hw
  have hl : (source D).lines ≤ (diagramBits D).length := hn
  obtain ⟨ht,hq⟩ := test_limits D
  refine (Nat.add_le_add (Nat.add_le_add (tableL_cost D).2 (le_refl _))
    (sweepSteps_le (source D))).trans ?_
  unfold prepareBudget sweepWork
  gcongr

def sweepLength (m : ℕ) :=
  (504*testLimit m*3+2)*(2*fieldWidth (3*m+2)+2)+1

theorem sweepLength_le (D : Diagram n) :
    (outputBits (reduce D).1).length ≤ sweepLength (diagramBits D).length := by
  have hv := volume_le D _ ((diagram_lower D).trans_lt Nat.lt_two_pow_self)
  have hb := (compile_reduction _ (source_wf D) (source_unique D)).1
  have ht := (test_limits D).1
  simp only [reduce_eq]
  refine (output_size (source D) hb _ (Nat.lt_trans (Nat.lt_succ_self _) hv)).trans ?_
  unfold sweepLength
  gcongr

end MRCN.Incidence.Wiring
