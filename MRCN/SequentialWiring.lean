import MRCN.SequentialSize
import MRCN.FieldBridge
set_option autoImplicit false
namespace MRCN.Incidence.Wiring
open Compute Arrangement.Sweep.Raw

def sweepProduce {n : ℕ} (m : ℕ) (D : Diagram n) : List Bool × ℕ :=
  let rows := tableShared D
  let d : Input := ⟨n,rows.1.length,entries rows.1⟩
  let p := sweepStream (fieldWidth (3*m+2)) d
  (p.1,rows.2 + prepareBudget d + p.2)

def sweepLimit (m : ℕ) := sweepWork m + supplement (fieldWidth (3*m+2)) (testLimit m)

private theorem grow (w a b : ℕ) (h : a ≤ b) : supplement w a ≤ supplement w b := by
  unfold supplement priceBudget
  gcongr

private theorem combine_sweep (x a b c u v : ℕ) (h : x ≤ a+b) (hw : c+a ≤ u) (hs : b ≤ v) :
    c+x ≤ u+v := by omega

private theorem produce_pair {n : ℕ} (D : Diagram n) (m : ℕ) :
    sweepProduce m D = ((sweepStream (fieldWidth (3*m+2)) (source D)).1,
      (tableL D).2 + prepareBudget (source D) + (sweepStream (fieldWidth (3*m+2)) (source D)).2) := by
  simp only [sweepProduce,tableShared_eq,source]

theorem sweepProduce_spec {n : ℕ} (D : Diagram n) :
    let m := (diagramBits D).length
    (sweepProduce m D).1 = outputBits (reduce D).1 ∧ (sweepProduce m D).2 ≤ sweepLimit m := by
  have h := volume_le D _ ((diagram_lower D).trans_lt Nat.lt_two_pow_self)
  have a := sweepStream_spec (source D) _ (Nat.lt_trans (Nat.lt_succ_self _) h)
    (compile_reduction _ (source_wf D) (source_unique D)).1
  simp only [produce_pair,reduce_eq,sweepLimit]
  exact ⟨a.1,combine_sweep _ _ _ _ _ _ a.2 (sweepWork_le D) (grow _ _ _ (test_limits D).1)⟩

def sweepDispatch (m : ℕ) : Option AnyDiagram → List Bool × ℕ
  | none => dispatch m none
  | some ⟨_,D⟩ => sweepProduce m D

theorem sweepDispatch_spec (x : List Bool) :
    let a := sweepDispatch x.length (decodeDiagram x)
    a.1 = translate x ∧ a.1.length ≤ sweepLength x.length + 7 ∧ a.2 ≤ sweepLimit x.length + 7 := by
  cases h : decodeDiagram x with
  | none =>
    have len : (outputBits rejectGraph).length = 7 := by
      rw [← show (dispatch 0 none).1 = outputBits rejectGraph by rw [dispatch_none]]
      rfl
    simp only [sweepDispatch,dispatch_none,translate,onInput,h,len]
    exact ⟨trivial,Nat.le_add_left _ _,Nat.le_add_left _ _⟩
  | some p =>
    obtain ⟨n,D⟩ := p
    have e := (decodeDiagram_iff x D).mp h
    subst x
    have a := sweepProduce_spec D
    simp only [sweepDispatch,a.1,translate,onInput_value]
    exact ⟨trivial,(sweepLength_le D).trans (Nat.le_add_right _ _),
      a.2.trans (Nat.le_add_right _ _)⟩

/-- Combine the field machine clock with the sequential writer's declared
charge. Interpreting the stack and validating the diagram are uncharged. -/
def sequential (x : List Bool) : List Bool × ℕ :=
  let r := FieldMachine.fields x
  let a := sweepDispatch x.length (validate x r)
  (a.1,FieldMachine.time x + a.2)

theorem sequential_spec (x : List Bool) :
    (sequential x).1 = (binary x).1 ∧
    (sequential x).1.length ≤ sweepLength x.length + 7 ∧
    (sequential x).2 ≤ 6*x.length+2 + (sweepLimit x.length + 7) := by
  have a := sweepDispatch_spec x
  simp only [sequential,FieldMachine.validate_fields,(binary_spec x).1]
  exact ⟨a.1,a.2.1,Nat.add_le_add_left a.2.2 _⟩

end MRCN.Incidence.Wiring
