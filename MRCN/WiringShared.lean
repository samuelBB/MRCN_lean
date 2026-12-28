import MRCN.IncidenceHardness
import MRCN.SerialLookup

/-! Share the rank update, recursive event result, and both charged lookups
in the C.3 reduction. All comparisons below include the declared counter. -/
set_option autoImplicit false
namespace MRCN.Arrangement.Sweep.Raw
variable {n : ℕ}

def emitShared (r : List ℕ) : List (Pos n) → List (List Bool) × ℕ
  | [] => ([], 0)
  | k :: ks =>
    let next := r.map (swapNat k.val)
    let (rows, cost) := emitShared next ks
    (next.map (fun p => decide (p ≤ k.val)) :: rows, cost + 2 * r.length)

theorem emitShared_eq (r : List ℕ) (ks : List (Pos n)) :
    emitShared r ks = emitL r ks := by
  induction ks generalizing r with
  | nil => rfl
  | cons k ks ih =>
    cases h : emitL (r.map (swapNat k.val)) ks
    simp only [emitShared, emitL, ih, h]

def tableShared (D : Diagram n) : List (List Bool) × ℕ :=
  let r := ranks D.initial
  let (rows, cost) := emitShared r D.word
  (initialRows r n ++ rows, (n+1)*n + cost)

theorem tableShared_eq (D : Diagram n) : tableShared D = tableL D := by
  cases h : emitL (ranks D.initial) D.word
  simp only [tableShared, tableL, emitShared_eq, h, ranks_length]

theorem tableShared_cost (D : Diagram n) :
    (tableShared D).2 = n*(n+1) + 2*n*n.choose 2 ∧ (tableShared D).2 ≤ 2*n*count n := by
  rw [tableShared_eq]
  exact tableL_cost D

end MRCN.Arrangement.Sweep.Raw

namespace MRCN.Incidence.Compute
open Arrangement.Serial

def fiberShared (xs : List ℕ) (x : ℕ) : List ℕ → List ℕ × ℕ
  | [] => ([],0)
  | i :: rest =>
    let (found,steps) := getShared xs i
    let (ids,tailSteps) := fiberShared xs x rest
    (if found == some x then i :: ids else ids, steps + 2 + tailSteps)

theorem fiberShared_eq (xs : List ℕ) (x : ℕ) (cs : List ℕ) :
    fiberShared xs x cs = fiberScan xs x cs := by
  induction cs with
  | nil => rfl
  | cons i cs ih => simp only [fiberShared, fiberScan, getShared_eq, ih]

def neighborsShared (xs : List ℕ) (x i : ℕ) : (Bool × Option ℕ) × ℕ :=
  let (ids,scan) := fiberShared xs x (List.range xs.length)
  let (k,search) := rankScan i ids
  let (next,lookup) := getShared ids (k+1)
  ((k == 0,next),scan+search+lookup+1)

theorem neighborsShared_eq (xs : List ℕ) (x i : ℕ) :
    neighborsShared xs x i = neighborsWithCost xs x i := by
  simp only [neighborsShared, neighborsWithCost, fiberShared_eq, getShared_eq]

def compileShared (d : Input) : Output × ℕ :=
  let B := baseCount d
  let xs := uses d
  let blocks := xs.zipIdx.map fun (x,i) =>
    let (adj,cost) := neighborsShared xs x i
    (copyRowsFrom B x i adj,cost)
  let rs := blocks.flatMap Prod.fst ++ (List.range (tests d).length).flatMap (testRows B)
  let out := emit d rs
  (out,(blocks.map Prod.snd).sum + emissionBudget d rs out)

theorem compileShared_eq (d : Input) : compileShared d = compileCharged d := by
  simp only [compileShared, compileCharged, chargedTable, neighborsShared_eq]

end MRCN.Incidence.Compute

namespace MRCN.Incidence.Wiring
open Arrangement.Sweep.Raw Compute

def reduceShared {n : ℕ} (D : Diagram n) : Output × ℕ :=
  let (rows,cost) := tableShared D
  let d : Input := ⟨n,rows.length,entries rows⟩
  let (out,steps) := compileShared d
  (out,cost + prepareBudget d + steps)

theorem reduceShared_eq {n : ℕ} (D : Diagram n) : reduceShared D = reduce D := by
  simp only [reduceShared, reduce, tableShared_eq, compileShared_eq]

end MRCN.Incidence.Wiring
