import MRCN.WiringFinish
import MRCN.WiringReadCost
import MRCN.IncidenceCharge

/-! Use the shared neighbor results once, then feed both computed prices
to the output constructor. The counter combines the earlier list allowance
and separate counter, word-arithmetic and writing charges. -/
set_option autoImplicit false
namespace MRCN.Incidence.Wiring
open Compute Arrangement.Sweep Arrangement.Sweep.Raw

def sharedRows (d : Input) : List (List Sign) × ℕ :=
  let B := baseCount d
  let xs := uses d
  let blocks := xs.zipIdx.map fun (x,i) =>
    let (adj,cost) := neighborsShared xs x i
    (copyRowsFrom B x i adj,cost)
  (blocks.flatMap Prod.fst ++ (List.range (tests d).length).flatMap (testRows B),
    (blocks.map Prod.snd).sum)

theorem sharedRows_eq (d : Input) : sharedRows d = (table d,scanSteps d) := by
  rw [← chargedTable_spec]
  simp only [sharedRows, chargedTable, neighborsShared_eq]

def priced (d : Input) (rs : List (List Sign)) (p : ℕ × ℕ) : Output :=
  let B := baseCount d + 9*(uses d).length
  ⟨B+4*rs.length,rs.zipIdx.flatMap (fun (r,i) => rowEdges B p.1 i r),p.2⟩

theorem priced_eq (d : Input) :
    priced d (table d) (coreWeight (table d),(compile d).twiceCutoff) = compile d := rfl

def stream (w : ℕ) (d : Input) : List Bool × ℕ :=
  let rows := sharedRows d
  let p := prices w rows.1
  let o := priced d rows.1 p.1
  let bits := writeFields w (fieldsOf o)
  (bits.1,(rows.2 + emissionBudget d rows.1 o) + (p.2 + bits.2))

def supplement (w t : ℕ) := priceBudget w t + ((504*t*3+2)*(12*w+8)+1)

theorem stream_spec (d : Input) (k : ℕ) (h : volume d < 2^k) (hb : (compile d).Bounded) :
    (stream (fieldWidth k) d).1 = outputBits (compile d) ∧
    (stream (fieldWidth k) d).2 ≤ steps d + supplement (fieldWidth k) (d.lines+d.signs.length) := by
  obtain ⟨hp,cp⟩ := prices_spec d k h hb
  obtain ⟨hf,cf⟩ := fieldsOf_spec d k h hb
  simp only [stream, sharedRows_eq, hp, priced_eq]
  exact ⟨hf,Nat.add_le_add (le_refl _) (Nat.add_le_add cp cf)⟩

def produce {n : ℕ} (m : ℕ) (D : Diagram n) : List Bool × ℕ :=
  let rows := tableShared D
  let d : Input := ⟨n,rows.1.length,entries rows.1⟩
  let p := stream (fieldWidth (3*m+2)) d
  (p.1,rows.2 + prepareBudget d + p.2)

def produceBound (m : ℕ) :=
  workBound m + supplement (fieldWidth (3*m+2)) (m+signsBound m)

private theorem supplement_mono (w a b : ℕ) (h : a ≤ b) :
    supplement w a ≤ supplement w b := by
  unfold supplement priceBudget
  gcongr

private theorem source_count {n : ℕ} (m : ℕ) (D : Diagram n) (hn : n ≤ m) :
    (source D).lines + (source D).signs.length ≤ m+signsBound m := by
  have hc : Arrangement.count n ≤ cellsBound m := (ETR.count_le n).trans (by unfold cellsBound; gcongr)
  have hs : (source D).signs.length ≤ signsBound m := by
    rw [source_length,signsBound]
    gcongr
  exact Nat.add_le_add hn hs

private theorem produce_eq {n : ℕ} (m : ℕ) (D : Diagram n) :
    produce m D = ((stream (fieldWidth (3*m+2)) (source D)).1,
      (tableL D).2 + prepareBudget (source D) + (stream (fieldWidth (3*m+2)) (source D)).2) := by
  simp only [produce,tableShared_eq,source]

private theorem combine (x a b c u v : ℕ) (h : x ≤ a+b) (hw : c+a ≤ u) (hs : b ≤ v) :
    c+x ≤ u+v := by omega

private theorem stream_source {n : ℕ} (m : ℕ) (D : Diagram n) (hn : n ≤ m) :
    let d := source D
    let w := fieldWidth (3*m+2)
    (stream w d).1 = outputBits (compile d) ∧
    (stream w d).2 ≤ steps d + supplement w (d.lines+d.signs.length) := by
  have hv := volume_le D m (hn.trans_lt Nat.lt_two_pow_self)
  exact stream_spec (source D) (3*m+2) (Nat.lt_trans (Nat.lt_succ_self _) hv)
    (compile_reduction _ (source_wf D) (source_unique D)).1

theorem produce_spec {n : ℕ} (m : ℕ) (D : Diagram n) (hn : n ≤ m) :
    (produce m D).1 = outputBits (reduce D).1 ∧ (produce m D).2 ≤ produceBound m := by
  have hw := work_le D m hn
  simp only [reduce_eq] at hw
  simp only [produce_eq,reduce_eq,produceBound]
  have a := stream_source m D hn
  exact ⟨a.1, combine _ _ _ _ _ _ a.2 hw (supplement_mono _ _ _ (source_count m D hn))⟩

end MRCN.Incidence.Wiring
