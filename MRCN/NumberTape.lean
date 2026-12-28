import MRCN.NumberPlan
import MRCN.StackBinary
import MRCN.StackTape

/-! # Polynomial time on a multitape Turing machine

`PolyTime f` says that one finite-control machine with a fixed number of
two-way infinite tapes maps every bit list x to f x within a polynomial
number of steps. `StackTime.plan` is the general theorem: a map given by a
fine plan on lists of naturals is computed this way. The machine parses and
validates the input and writes the output itself. `StackTime.comp` is
composition. -/
set_option autoImplicit false
namespace MRCN.Num
open Charge Machines Machines.Prog Machines.Wire Incidence.Wiring
open Machines.Wire.Reg (F D E R S Z O Y)

/-- One structured program with a polynomial clock. -/
def StackTime (f : Bits → Bits) : Prop := ∃ (p : Machine Unit) (t : Bound), ∀ x,
  ∃ s, Runs p (input x) () s (t.eval x.length) ∧ s (.inr 2) = word (f x)

/-- Computation by a deterministic multitape Turing machine in polynomial
time. The input starts on one tape, from the head to the right, and the
other tapes are blank. At the end the output is on the same tape. -/
def PolyTime (f : Bits → Bits) : Prop := ∃ (K A : Type) (_ : DecidableEq K) (_ : Finite K) (_ : Finite A)
  (t : Tapes.Machine K A Unit) (io : K) (code : Bool → A) (_ : Function.Injective code) (c d : ℕ), ∀ x : Bits,
  ∃ s : K → Tapes.Tape A,
    t.step^[c*(x.length+1)^d] (t.start, fun k => Tapes.load (if k = io then x.map code else [])) = (.inr (), s) ∧
      s io = Tapes.load ((f x).map code)

theorem StackTime.polyTime {f : Bits → Bits} (h : StackTime f) : PolyTime f := by
  obtain ⟨p, t, h⟩ := h
  refine ⟨Work Reg, Cell, inferInstance, inferInstance, inferInstance, Tapes.simulate p, .inr 2, some, Option.some_injective _,
    2*t.coeff, t.degree, fun x => ?_⟩
  obtain ⟨s, r, e⟩ := h x
  refine ⟨Tapes.load ∘ s, ?_, congrArg Tapes.load e⟩
  have g := Tapes.halts _ (r.mono (t.le x.length))
  rw [Nat.mul_assoc]
  have i : (fun k => Tapes.load (if k = (.inr 2 : Work Reg) then x.map some else [])) = Tapes.load ∘ input x := by
    funext k
    by_cases h : k = .inr 2
    · subst h; simp [input, word]
    · simp only [if_neg h, Function.comp_apply, input, Function.update_of_ne h]
      rcases k with k | k <;> rfl
  rw [i]
  exact g

/-! ## Composition -/

theorem input_cells (x : Bits) : Prog.cells (input x) = x.length := by
  have he (k : Work Reg) : (input x k).length = if k = .inr 2 then x.length else 0 := by
    by_cases h : k = .inr 2
    · subst k; simp [input, word]
    · simp [input, h]
      cases k <;> rfl
  simp [Prog.cells, he]

theorem cell_le (s : Stacks (Work Reg) Cell) (k : Work Reg) : (s k).length ≤ Prog.cells s :=
  Finset.single_le_sum (f := fun i => (s i).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)

/-- Empty the stacks of a list. -/
def sweep : List (Work Reg) → Machine Unit
  | [] => ret ()
  | k :: l => wipe k ;; sweep l

open scoped Classical in
theorem sweep_runs (l : List (Work Reg)) (s : Stacks (Work Reg) Cell) {B : ℕ} (h : ∀ k, (s k).length ≤ B) :
    Runs (sweep l) s () (fun k => if k ∈ l then [] else s k) ((2*B+2)*l.length) := by
  induction l generalizing s with
  | nil => exact (Runs.ret _ _).to rfl (by simp) (Nat.zero_le _)
  | cons a l ih =>
    have q := ih (Function.update s a []) (fun k => by
      by_cases e : k = a
      · subst e; simp
      · simpa [e] using h k)
    refine ((wipe_runs (a := a) (s a) s rfl).andThen q).to rfl ?_ ?_
    · funext k
      by_cases e : k = a
      · subst e; simp
      · simp [e]
    · have := h a
      simp only [List.length_cons]
      ring_nf
      omega

/-- All stacks except the input and output stack. -/
noncomputable def others : List (Work Reg) := (Finset.univ.erase (.inr 2)).toList

open scoped Classical in
theorem StackTime.comp {f g : Bits → Bits} (hf : StackTime f) (hg : StackTime g) : StackTime (g ∘ f) := by
  obtain ⟨p, t, hp⟩ := hf
  obtain ⟨q, u, hq⟩ := hg
  let B : Bound := .input + t
  refine ⟨p ;; sweep others ;; q, t + (((.fixed 2*B + .fixed 2)*.fixed others.length) + u.after B), fun x => ?_⟩
  obtain ⟨s, r, e⟩ := hp x
  obtain ⟨z, r', e'⟩ := hq (f x)
  have small (k : Work Reg) : (s k).length ≤ B.eval x.length := by
    have b := r.storage (t.eval x.length)
    rw [r.halted, input_cells] at b
    exact (cell_le s k).trans b
  have c := sweep_runs others s small
  have i : (fun k => if k ∈ others then [] else s k) = input (f x) := by
    funext k
    by_cases h : k = .inr 2
    · subst h; simp [others, input, e]
    · simp only [others, Finset.mem_toList, Finset.mem_erase, Finset.mem_univ, h, ne_eq, not_false_eq_true, and_self, if_true,
        input, Function.update_of_ne h]
      rcases k with k | k <;> rfl
  rw [i] at c
  have l : (f x).length ≤ B.eval x.length := by
    have := small (.inr 2)
    rw [e] at this
    simpa [word] using this
  exact ⟨z, r.andThen (c.andThen (r'.mono (u.mono l))), e'⟩

/-! ## Numerical plans -/

/-- The store with one list. -/
def single (xs : List ℕ) : Store := Function.update (fun _ => []) 0 xs

theorem single_fill (xs : List ℕ) : Function.update blank D xs = fill blank (single xs) := by
  funext k; cases k <;> rfl

theorem single_fits (xs : List ℕ) : Fits (encodeFields xs).length (single xs) := by
  have e : Fits (encodeFields xs).length fun _ => [] := fun _ => ⟨Nat.zero_le _, fun x h => absurd h List.not_mem_nil⟩
  refine e.set ?_ fun x h => (lt_pow_bits x).trans_le (Nat.pow_le_pow_right (by decide) (field_small h))
  rw [encodeFields_eq]; exact Split.Encoded.Input.vertexFields_length xs

/-- Read the input, run the plan and write list r of the store, or write a
fixed answer if the input is not the encoding of a list. -/
def solve (p : Plan) (r : Slot) (no : Bits) : Machine Unit := reader.bind fun ok =>
  if ok = true then flip F D ;; p.code ;; flip (loc r) F ;; serial (.inl F) (.inr 0) (.inr 1) (.inr 2)
  else drain ;; say no

/-- Bits needed for a list of m numbers of m bits. -/
theorem encode_le {m : ℕ} {xs : List ℕ} (h : xs.length ≤ m) (hx : ∀ x ∈ xs, x < 2^m) :
    (encodeFields xs).length ≤ m*(2*m+2) + 1 := by
  rw [encodeFields_eq]
  exact (Arrangement.Serial.vertexFields_le m xs hx).trans (by gcongr)

/-- The general theorem, with a bound g for the stores that occur. -/
theorem StackTime.plan {f : Bits → Bits} (p : Plan) (r : Slot) (no : Bits) (g : Bound) (fine : p.fine = true)
    (safe : ∀ xs, p.Safe (g.eval (encodeFields xs).length) (single xs) ∧ Fits (g.eval (encodeFields xs).length) (p.run (single xs)))
    (yes : ∀ xs, f (encodeFields xs) = encodeFields (p.run (single xs) r))
    (other : ∀ x, (∀ xs, x ≠ encodeFields xs) → f x = no) : StackTime f := by
  let W : Bound := .input + g + p.wide.after g
  let unitB : Bound := .fixed 40*(W+1)
  let rd : Bound := .fixed 13*.input + .fixed 14
  refine ⟨solve p r no, rd + ((.fixed 3*.input + .fixed 2)*unitB + (p.time.after W*unitB + ((.fixed 3*W + .fixed 2)*unitB +
    (.fixed 7*(g*(.fixed 2*g + .fixed 2) + 1) + .fixed 3))) + (.fixed 2*(.input + rd) + .fixed 2 + .fixed no.length)), fun x => ?_⟩
  rw [input_eq]
  rcases reader_runs x with ⟨xs, rfl, h⟩ | ⟨bad, s, h⟩
  · obtain ⟨n, hn⟩ : ∃ n, n = (encodeFields xs).length := ⟨_, rfl⟩
    obtain ⟨s1, s2⟩ := safe xs
    rw [← hn] at s1 s2 h ⊢
    have w1 : n ≤ W.eval n := by simp only [W, Bd.add, Bd.input]; omega
    have w2 : g.eval n ≤ W.eval n := by simp only [W, Bd.add, Bd.input]; omega
    have w3 : p.wide.eval (g.eval n) ≤ W.eval n := by simp only [W, Bd.add, Bd.after]; omega
    have f0 : Fits n (single xs) := hn ▸ single_fits xs
    have lx : xs.length ≤ n := (f0 0).1
    rw [rd_loaded] at h
    have h1 : Does (W.eval n) (flip F D) (Function.update blank F xs.reverse) () (fill blank (single xs)) (3*n+2) := by
      refine (flip_does (by decide) xs.reverse (by simp) fun x hx => pow_lt ((f0 0).2 x (List.mem_reverse.mp hx)) w1).to rfl ?_ (by simpa using lx)
      rw [← single_fill]
      funext k; cases k <;> simp [blank]
    have h2 := p.runs w2 (v := blank) fine s1 w3 rfl rfl rfl
    obtain ⟨l1, l2⟩ := s2 r
    have h3 : Does (W.eval n) (flip (loc r) F) (fill blank (p.run (single xs))) () _ _ :=
      flip_does (loc_ne r).1 (p.run (single xs) r) (fill_loc _ _ _) fun x hx => pow_lt (l2 x hx) w2
    have h4 := serial_runs (K := Work Reg) (a := .inl F) (t := .inr 0) (u := .inr 1) (o := .inr 2) (by decide)
      (p.run (single xs) r).reverse (enc (Function.update (Function.update (fill blank (p.run (single xs))) (loc r) []) F
        ((p.run (single xs) r).reverse ++ fill blank (p.run (single xs)) F))) (by simp [fill, blank]) rfl rfl rfl
    rw [List.reverse_reverse, ← yes] at h4
    refine ⟨_, Runs.mono (h.bind (q := fun ok => if ok = true then flip F D ;; p.code ;; flip (loc r) F ;; serial (.inl F) (.inr 0) (.inr 1) (.inr 2)
      else drain ;; say no) (h1.run.andThen (h2.run.andThen (h3.run.andThen h4)))) ?_, by simp [word]⟩
    have len := encode_le l1 l2
    rw [← yes] at len
    have lr : (3*(p.run (single xs) r).length + 2)*unit (W.eval n) ≤ (3*W.eval n + 2)*unit (W.eval n) :=
      Nat.mul_le_mul_right _ (by have := l1.trans w2; omega)
    simp only [rd, unitB, Bd.add, Bd.mul, Bd.fixed, Bd.input, Bd.after, Bd.one]
    unfold unit at *
    omega
  · rw [other x bad]
    have b := h.storage (13*x.length+14)
    rw [h.halted, ← input_eq, input_cells] at b
    obtain ⟨u, k, e⟩ := drain_runs s
    refine ⟨_, Runs.mono (h.bind (q := fun ok => if ok = true then flip F D ;; p.code ;; flip (loc r) F ;; serial (.inl F) (.inr 0) (.inr 1) (.inr 2)
      else drain ;; say no) (k.andThen (say_runs no u))) ?_, by simp [e, word]⟩
    have l := (cell_le s (.inr 2)).trans b
    simp only [rd, Bd.add, Bd.mul, Bd.fixed, Bd.input, Bd.after, Bd.one]
    omega

/-- The general theorem for straight plans. No size hypothesis is needed. -/
theorem StackTime.straight {f : Bits → Bits} (p : Plan) (r : Slot) (no : Bits) (s : p.straight = true) (fine : p.fine = true)
    (yes : ∀ xs, f (encodeFields xs) = encodeFields (p.run (single xs) r))
    (other : ∀ x, (∀ xs, x ≠ encodeFields xs) → f x = no) : StackTime f :=
  .plan p r no p.grow fine (fun xs => p.safe_straight s fine (single_fits xs)) yes other

end MRCN.Num
