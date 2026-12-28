import MRCN.StackGadget
import MRCN.SequentialSize

/-! From the decoder's accepting registers to the price and publication
interface. The only premise is a bound on the word width in terms of m. -/
set_option autoImplicit false
namespace MRCN.Machines.Wire.Gadget
open Reg Prog Incidence.Compute Incidence.Wiring Arrangement.Sweep.Raw

def allowance (m : ℕ) := 100*(testLimit m + m + 1)

def capacity (m : ℕ) := 20*allowance m + 2*(918*testLimit m)^2

def stageCost (w m : ℕ) :=
  63*testLimit m + 53*m + 30 + cost w (4*testLimit m) (testLimit m)

def acceptedRows : Machine Unit := usesProg ;; rowsProg

private theorem fits {n : ℕ} (d : Diagram n) {i z y : ℕ}
    (hi : i ≤ allowance (diagramBits d).length) (hz : z ≤ allowance (diagramBits d).length)
    (hy : y ≤ allowance (diagramBits d).length) :
    need (source d) i z y ≤ capacity (diagramBits d).length := by
  let m := (diagramBits d).length
  let t := (tests (source d)).length
  have ht : t ≤ testLimit m := by unfold t; rw [test_count]; exact (test_limits d).1
  have hv : (source d).witnesses ≤ m := (tableL_length d).le.trans (count_bits d)
  have hn : (source d).lines ≤ m := diagram_lower d
  have hr : (table (source d)).length = 18*t := table_count _
  have hs := table_signs_le (source d)
  have hc : coreWeight (table (source d)) ≤ (918*testLimit m)^2 + 1 := by
    unfold coreWeight
    gcongr
    omega
  have hu : (uses (source d)).length = 4*t := use_count _
  unfold need amount counted baseCount capacity allowance
  dsimp only
  unfold allowance at hi hz hy
  unfold m t at *
  omega

theorem acceptedRows_does {n w : ℕ} (d : Diagram n) (hw : capacity (diagramBits d).length < 2^w) :
    Does w acceptedRows (checked n (ranks d.initial ++ d.word.map Subtype.val)) ()
      (finished (source d)) (stageCost w (diagramBits d).length) := by
  let m := (diagramBits d).length
  let V := (source d).witnesses
  have hv : V = n + n.choose 2 + 1 := by
    change (tableL d).1.length = _
    rw [tableL_length,Arrangement.count]; omega
  have hm : V ≤ m := (tableL_length d).le.trans (count_bits d)
  have hn : n ≤ m := diagram_lower d
  have mul : V*n ≤ testLimit m := Nat.mul_le_mul hm (by omega)
  have cap : allowance m < 2^w := by unfold capacity at hw; unfold m; omega
  obtain ⟨i,z,y,g,hi,hz,hy⟩ := usesProg_does d hv (by unfold allowance; omega) cap
  have j := rows_does d i z y ((fits d hi hz hy).trans_lt hw)
  refine Does.to (p := acceptedRows) (g.andThen j) rfl rfl ?_
  have ht : (tests (source d)).length ≤ testLimit m := by rw [test_count]; exact (test_limits d).1
  rw [use_count]
  unfold stageCost cost passCost
  unfold m at *
  gcongr

end MRCN.Machines.Wire.Gadget
