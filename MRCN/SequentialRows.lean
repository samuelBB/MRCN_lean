import MRCN.SequentialNeighbor
import MRCN.WiringStream
set_option autoImplicit false
namespace MRCN.Incidence.Compute

/-- Two units per use for indexing and the outer visit, plus every
inner scan. Emission is charged separately, as in compileCharged. -/
def sweepCharge (u : ℕ) := 2*u + u*(3*u+1)

def sweepRows (d : Input) : List (List Sign) × ℕ :=
  let B := baseCount d
  let t := (uses d).zipIdx
  let blocks := t.map fun (x,i) =>
    let p := query x i t
    (copyRowsFrom B x i p.1,p.2)
  (blocks.flatMap Prod.fst ++ (List.range (tests d).length).flatMap (testRows B),
    2*t.length + (blocks.map Prod.snd).sum)

private theorem blocks_eq (B : ℕ) (xs : List ℕ) :
    (xs.zipIdx.map fun (x,i) =>
      let p := query x i xs.zipIdx
      (copyRowsFrom B x i p.1,p.2)) =
    xs.zipIdx.map fun (x,i) => (copyRows B xs x i,3*xs.length+1) := by
  apply List.map_congr_left
  rintro ⟨x,i⟩ h
  have hit := List.mk_mem_zipIdx_iff_getElem?.mp h
  simp only [query_value xs hit,query_cost,List.length_zipIdx,copyRows]

theorem sweepRows_eq (d : Input) :
    sweepRows d = (table d,sweepCharge (uses d).length) := by
  simp only [sweepRows,blocks_eq,List.flatMap_map,List.map_map,Function.comp_def,
    List.length_zipIdx,table,sweepCharge]
  simp [List.map_const']

def sweepSteps (d : Input) :=
  sweepCharge (uses d).length + emissionBudget d (table d) (compile d)

theorem sweepSteps_le (d : Input) :
    let t := d.lines+d.signs.length
    sweepSteps d ≤ 48*(t*t)+12*t+30*(d.witnesses+855*t+1) := by
  have price : sweepCharge (uses d).length =
      48*((d.lines+d.signs.length)*(d.lines+d.signs.length))+12*(d.lines+d.signs.length) := by
    rw [sweepCharge,use_count,test_count]
    ring
  have hs := table_signs_le d
  rw [table_count,test_count] at hs
  have he := edge_count_le d
  simp only [sweepSteps,price]
  simp only [emissionBudget,test_count,use_count,table_count,vertex_count]
  omega

end MRCN.Incidence.Compute

namespace MRCN.Incidence.Wiring
open Compute

def sweepStream (w : ℕ) (d : Input) : List Bool × ℕ :=
  let rows := sweepRows d
  let p := prices w rows.1
  let o := priced d rows.1 p.1
  let bits := writeFields w (fieldsOf o)
  (bits.1,(rows.2 + emissionBudget d rows.1 o) + (p.2 + bits.2))

theorem sweepStream_spec (d : Input) (k : ℕ) (h : volume d < 2^k) (hb : (compile d).Bounded) :
    (sweepStream (fieldWidth k) d).1 = outputBits (compile d) ∧
    (sweepStream (fieldWidth k) d).2 ≤ sweepSteps d +
      supplement (fieldWidth k) (d.lines+d.signs.length) := by
  obtain ⟨hp,cp⟩ := prices_spec d k h hb
  obtain ⟨hf,cf⟩ := fieldsOf_spec d k h hb
  simp only [sweepStream,sweepRows_eq,hp,priced_eq]
  exact ⟨hf,Nat.add_le_add (le_refl _) (Nat.add_le_add cp cf)⟩

end MRCN.Incidence.Wiring
