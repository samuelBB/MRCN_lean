import MRCN.StackArith
import MRCN.StackWriter

/-! The two endings of the output stage. An accepted run holds the vertex
count, the doubled cutoff and the edge list in registers and writes the
bits of that output. A rejected run writes the fixed NO instance. The
third work stack holds the result, first bit on top. -/
set_option autoImplicit false
namespace MRCN.Machines.Wire
open Prog Incidence.Wiring Incidence.Compute
open Reg

variable {w : ℕ} {v : Regs Reg}

/-- Put the two header fields in front of the edge fields and encode. -/
def publish : Machine Unit := flip E F ;; mv U F ;; mv O F ;; flip F E ;; serial (.inl E) (.inr 0) (.inr 1) (.inr 2)

theorem publish_runs {o : Output} (hF : v F = []) (hU : v U = [o.twiceCutoff]) (hO : v O = [o.vertices])
    (hE : v E = (pack id o.edges).reverse) (small : ∀ x ∈ o.vertices :: o.twiceCutoff :: pack id o.edges, x < 2^w) :
    Runs publish (enc v) ()
      (Function.update (enc (Function.update (Function.update (Function.update v E []) U []) O [])) (.inr 2) ((outputBits o).map some))
      ((18*o.edges.length + 12) * unit w + 7*(outputBits o).length + 3) := by
  have pl : (pack id o.edges).length = 3*o.edges.length := by
    simp [pack, List.length_flatMap, Nat.mul_comm]
  have a := flip_does (w := w) (v := v) (a := E) (b := F) (by decide) _ hE
    (fun x hx => small x (by simp [List.mem_reverse.mp hx]))
  have b : Does w (mv U F) (Function.update (Function.update v E []) F ((pack id o.edges).reverse.reverse ++ v F)) ()
      (Function.update (Function.update (Function.update v E []) U []) F (o.twiceCutoff :: pack id o.edges)) 1 :=
    (mv_does (by decide) (x := o.twiceCutoff) (l := []) (by simp [hU]) (small _ (by simp))).to rfl
      (by funext k; cases k <;> simp [hF]) le_rfl
  have c : Does w (mv O F) (Function.update (Function.update (Function.update v E []) U []) F (o.twiceCutoff :: pack id o.edges)) ()
      (Function.update (Function.update (Function.update (Function.update v E []) U []) O []) F (o.vertices :: o.twiceCutoff :: pack id o.edges)) 1 :=
    (mv_does (by decide) (x := o.vertices) (l := []) (by simp [hO]) (small _ (by simp))).to rfl
      (by funext k; cases k <;> simp) le_rfl
  have d : Does w (flip F E) (Function.update (Function.update (Function.update (Function.update v E []) U []) O []) F
        (o.vertices :: o.twiceCutoff :: pack id o.edges)) ()
      (Function.update (Function.update (Function.update (Function.update v E []) U []) O []) E
        (o.vertices :: o.twiceCutoff :: pack id o.edges).reverse) (9*o.edges.length + 8) :=
    (flip_does (a := F) (b := E) (by decide) _ (by simp) small).to rfl
      (by funext k; cases k <;> simp [hF]) (by simp [pl]; omega)
  have e := serial_runs (K := Work Reg) (a := .inl E) (t := .inr 0) (u := .inr 1) (o := .inr 2) (by decide)
    (o.vertices :: o.twiceCutoff :: pack id o.edges).reverse
    (enc (Function.update (Function.update (Function.update (Function.update v E []) U []) O []) E
      (o.vertices :: o.twiceCutoff :: pack id o.edges).reverse)) (by simp [enc]) rfl rfl rfl
  rw [List.reverse_reverse, show encodeFields (o.vertices :: o.twiceCutoff :: pack id o.edges) = outputBits o from rfl] at e
  refine Runs.to (p := publish) (a.run.andThen (b.run.andThen (c.run.andThen (d.run.andThen e)))) rfl ?_ ?_
  · rw [show ([] : List Cell) = row [] from rfl, enc_set]
    congr 2
    funext k; cases k <;> simp
  · rw [List.length_reverse, pl]
    generalize unit w = u
    ring_nf
    omega

def say : List Bool → Machine Unit
  | [] => ret ()
  | b :: l => say l ;; push (.inr 2) (some b)

theorem say_runs (l : List Bool) (s : Stacks (Work Reg) Cell) :
    Runs (say l) s () (Function.update s (.inr 2) (l.map some ++ s (.inr 2))) l.length := by
  induction l with
  | nil => exact Runs.to (Runs.ret _ _) rfl (by simp) le_rfl
  | cons b l ih => exact Runs.to (ih.andThen (Runs.push _ _ _)) rfl (by simp) le_rfl

/-- Write the fixed NO instance. -/
def refuse : Machine Unit := say (outputBits rejectGraph)

theorem refuse_runs (s : Stacks (Work Reg) Cell) (h : s (.inr 2) = []) :
    Runs refuse s () (Function.update s (.inr 2) ((outputBits rejectGraph).map some)) 7 := by
  refine Runs.to (say_runs _ s) rfl (by rw [h, List.append_nil]) ?_
  simp [outputBits, rejectGraph, pack, encodeFields_eq, Split.Encoded.Input.vertexFields, Split.Encoded.Input.natField]

end MRCN.Machines.Wire
