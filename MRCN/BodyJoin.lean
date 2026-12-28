import MRCN.Compose
import MRCN.HeaderPipeline
import MRCN.BodyMachine

/-! The body range machine composed after framing, the input copy and the
header guard. When the guard accepts, one relabelling transition hands its
field stack to the body machine, its scratch stack (the header, high bit on
top) to the body's trail, and carries the input copy as an idle stack. The
body machine then copies the header onto its counter and runs as before. -/
set_option autoImplicit false
namespace MRCN.Incidence.Wiring.Header.Join
open Split.InputParser Machines
open Machine (enc enc_length)

def pipe : Mach := ⟨Pipeline.Whole, Pipeline.wstep, Pipeline.wspace⟩
def bodyM : Mach := ⟨Body.Cfg, Body.step, Body.space⟩
def body : Mach := Mach.withStack bodyM

/-- Fire on the guard's accepting configuration only. -/
def hand : Pipeline.Whole → Option (Body.Cfg × List Bool)
  | .guard g => if g.state = .accept then some (⟨.cp2, g.fields, [], [], [], g.tmp, []⟩, g.seen) else none
  | .frame _ => none

def machine : Mach := Mach.seq pipe body hand

def Accepts : machine.Cfg → Prop
  | .inl _ => False
  | .inr p => p.1.state = .accept

theorem hand_fix : ∀ a b, hand a = some b → pipe.step a = a := by
  intro a b e
  cases a with
  | frame p => simp [hand] at e
  | guard g =>
    by_cases s : g.state = .accept
    · obtain ⟨st, f, o, se, ct, tm⟩ := g
      simp only at s
      subst s
      rfl
    · simp [hand, s] at e

theorem flat_length (l : List Field) : (l.flatMap enc).length = 2*(l.map List.length).sum + l.length := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    simp only [List.flatMap_cons, List.length_append, enc_length, ih, List.map_cons, List.sum_cons,
      List.length_cons]
    omega

/-- The pipeline's accepting configuration on a framed list with header f. -/
theorem pipe_accepts (bits : List Bool) (f : Field) (rest : List Field)
    (e : FieldMachine.orderedFields bits = some (f :: rest, [])) (p : payloadNat f ≤ bits.length) :
    ∃ n, Pipeline.wstep^[n] (Pipeline.init bits) =
      .guard ⟨.accept, rest.flatMap enc, [], bits, [], f.reverse⟩ := by
  obtain ⟨T, -, -, w⟩ := Pipeline.whole_accept bits (f :: rest) e
  have r := (Machine.run_present bits.reverse f rest).run
  simp only [List.length_reverse, List.reverse_reverse, p, ↓reduceIte] at r
  exact ⟨Machine.presentTime bits.length f + (T+1),
    by rw [Function.iterate_add_apply, w, Pipeline.guards, r]⟩

/-- Field budget: the ordered field stack holds at most 7m+2 cells. -/
def K (m : ℕ) : ℕ := 7*m + 2

def clock (m : ℕ) : ℕ := 31*m + 10 + 1 + (2*K m*K m + 23*K m + 9)

/-- On every bit list of length m the composed machine halts within
31m+10+1+(2K²+23K+9) transitions for K = 7m+2, holds at most 9m+2 cells at
every time index, and accepts exactly when the fields frame, the header is
at most m and the body range step succeeds. -/
theorem join (bits : List Bool) :
    ∃ c, Halts machine (.inl (Pipeline.init bits)) c (clock bits.length) (9*bits.length + 2) ∧
      (Accepts c ↔ ∃ f rest, FieldMachine.orderedFields bits = some (f :: rest, []) ∧
        payloadNat f ≤ bits.length ∧ (bodyRange f rest).1 = true) := by
  obtain ⟨c0, n0, r0, fx0, nb, acc0, sp0⟩ := Pipeline.whole bits
  have HA : Halts pipe (Pipeline.init bits) c0 (31*bits.length+10) (9*bits.length+2) :=
    ⟨⟨n0, nb, r0⟩, fx0, sp0⟩
  cases ec : hand c0 with
  | none =>
    refine ⟨_, (Mach.seq_stays hand_fix HA ec).mono (by unfold clock; omega) le_rfl, ?_⟩
    simp only [Accepts, false_iff, not_exists, not_and]
    intro f rest e p _
    obtain ⟨n1, r1⟩ := pipe_accepts bits f rest e p
    have := fixed_unique (M := pipe) r0 fx0 r1 rfl
    rw [this] at ec
    simp [hand] at ec
  | some b =>
    obtain ⟨g, rfl, ga⟩ : ∃ g, c0 = .guard g ∧ g.state = .accept := by
      cases c0 with
      | frame p => simp [hand] at ec
      | guard g =>
        by_cases s : g.state = .accept
        · exact ⟨g, rfl, s⟩
        · simp [hand, s] at ec
    obtain ⟨fs, e, gs⟩ := acc0.mp ga
    rw [guard_spec] at gs
    obtain ⟨f, rest, rfl, p⟩ : ∃ f rest, fs = f :: rest ∧ payloadNat f ≤ bits.length := by
      cases fs with
      | nil => simp at gs
      | cons f rest => exact ⟨f, rest, rfl, by by_contra q; simp [q] at gs⟩
    obtain ⟨n1, r1⟩ := pipe_accepts bits f rest e p
    have eq := fixed_unique (M := pipe) r0 fx0 r1 rfl
    injection eq with eq
    subst eq
    simp only [hand, ↓reduceIte, Option.some.injEq] at ec
    subst ec
    have L := Machine.stack_length bits (f :: rest) e
    rw [flat_length] at L
    simp only [List.map_cons, List.sum_cons, List.length_cons] at L
    have R := flat_length rest
    have hf : f.length ≤ K bits.length := by unfold K; omega
    have hr : rest.length ≤ K bits.length := by unfold K; omega
    have hs : (rest.map List.length).sum ≤ K bits.length := by unfold K; omega
    obtain ⟨d, t, rr, fx, ac, tb, sp⟩ := Body.body_run f rest (K bits.length) hf hr hs
    have HB0 : Halts bodyM (Body.bstart f rest) d _ _ := ⟨⟨t, tb, rr.run⟩, fx, sp⟩
    have HB1 := HB0.tail (f.length + 1)
    have cp := (Body.cp1_run (rest.flatMap enc) [] f [] [] []).run
    simp only [List.append_nil] at cp
    rw [show bodyM.step^[f.length+1] (Body.bstart f rest) =
      ⟨.cp2, rest.flatMap enc, [], [], [], f.reverse, []⟩ from cp] at HB1
    have HB := (Mach.withStack_halts HB1 bits).mono le_rfl
      (show _ ≤ 9*bits.length + 2 by omega)
    refine ⟨_, (Mach.seq_halts hand_fix HA rfl HB).mono (by unfold clock; omega) le_rfl, ?_⟩
    simp only [Accepts]
    rw [ac]
    constructor
    · intro q
      exact ⟨f, rest, e, p, q⟩
    · rintro ⟨f', rest', e', -, q⟩
      rw [e] at e'
      simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at e'
      obtain ⟨⟨rfl, rfl⟩, -⟩ := e'
      exact q

end MRCN.Incidence.Wiring.Header.Join
