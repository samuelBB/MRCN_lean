import MRCN.HeaderMachine

/-! One machine for ordered framing followed by the header guard. During
framing, each transition that pops an input bit also pushes it onto a copy
stack, so at acceptance the copy holds the input reversed. When the ordered
reader is done (accept, empty output) control passes to the guard, whose
count phase reads the copy. The handoff only relabels stacks. -/
set_option autoImplicit false
namespace MRCN.Incidence.Wiring.Header.Pipeline
open Split.InputParser

/-- Push the input bit consumed by this framing transition, if any. -/
def copyStep (c : FieldMachine.Config) (cp : List Bool) : List Bool :=
  match c.state, c.input with
  | .marker, b :: _ => b :: cp
  | .unary, b :: _ => b :: cp
  | .copy, b :: _ => b :: cp
  | _, _ => cp

def pairStep (p : FieldMachine.Config × List Bool) : FieldMachine.Config × List Bool :=
  (FieldMachine.orderStep p.1, copyStep p.1 p.2)

/-- Framing is done when the ordered reader has accepted and transferred. -/
def Done (c : FieldMachine.Config) : Prop := c.state = .accept ∧ c.output = []

instance (c : FieldMachine.Config) : Decidable (Done c) := by unfold Done; infer_instance

inductive Whole where
  | frame (p : FieldMachine.Config × List Bool)
  | guard (g : Machine.Cfg)

def wstep : Whole → Whole
  | .frame p => if Done p.1 then .guard ⟨.count, p.1.input, p.2, [], [], []⟩ else .frame (pairStep p)
  | .guard g => .guard (Machine.step g)

def wspace : Whole → ℕ
  | .frame p => FieldMachine.space p.1 + p.2.length
  | .guard g => Machine.space g

def init (bits : List Bool) : Whole := .frame (FieldMachine.start bits, [])

def Accepts : Whole → Prop
  | .frame _ => False
  | .guard g => g.state = .accept

/-! The copy invariant. -/

def unread (c : FieldMachine.Config) : List Bool :=
  if c.state = .accept then [] else c.input

theorem copy_step (c : FieldMachine.Config) (cp : List Bool) :
    (copyStep c cp).reverse ++ unread (FieldMachine.orderStep c) = cp.reverse ++ unread c := by
  obtain ⟨s, i, t, o⟩ := c
  cases s <;> rcases i with _ | ⟨b, i⟩ <;> (try cases b) <;> rcases t with _ | ⟨u, t⟩ <;>
    rcases o with _ | ⟨x, o⟩ <;>
    simp [FieldMachine.orderStep, FieldMachine.step, copyStep, unread]

theorem pair_fst (bits : List Bool) (k : ℕ) :
    (pairStep^[k] (FieldMachine.start bits, [])).1 = FieldMachine.orderStep^[k] (FieldMachine.start bits) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl

theorem copy_inv (bits : List Bool) (k : ℕ) :
    let p := pairStep^[k] (FieldMachine.start bits, [])
    p.2.reverse ++ unread p.1 = bits := by
  induction k with
  | zero => simp [unread, FieldMachine.start]
  | succ k ih =>
    simp only [Function.iterate_succ_apply'] at ih ⊢
    exact (copy_step _ _).trans ih

theorem copy_length (bits : List Bool) (k : ℕ) :
    (pairStep^[k] (FieldMachine.start bits, [])).2.length ≤ bits.length := by
  have h := congrArg List.length (copy_inv bits k)
  simp only [List.length_append, List.length_reverse] at h
  omega

/-! The ordered reader settles into a fixed point. -/

theorem run_rejects (bits : List Bool) (h : (FieldMachine.run bits).state ≠ .accept) :
    (FieldMachine.run bits).state = .reject := by
  have r := FieldMachine.run_spec bits
  rcases e : (records readField bits bits).1 with _ | ⟨fs, _ | ⟨b, s⟩⟩ <;>
    simp only [e] at r <;> first | exact r | (rw [r] at h; simp at h)

theorem ordered_halts (bits : List Bool) :
    (FieldMachine.ordered bits).state = .accept ∨ (FieldMachine.ordered bits).state = .reject := by
  rw [FieldMachine.ordered_eq]
  split
  · exact Or.inl rfl
  · rename_i h
    exact Or.inr (run_rejects bits h)

theorem ordered_fixed (bits : List Bool) :
    FieldMachine.orderStep (FieldMachine.ordered bits) = FieldMachine.ordered bits := by
  rw [FieldMachine.ordered_eq]
  split
  · rfl
  · rename_i h
    have rej := run_rejects bits h
    generalize FieldMachine.run bits = c at rej ⊢
    obtain ⟨s, i, t, o⟩ := c
    change s = _ at rej
    subst rej
    rfl

theorem iterate_stable {α : Type} (f : α → α) (x : α) {j k : ℕ} (h : f (f^[j] x) = f^[j] x)
    (le : j ≤ k) : f^[k] x = f^[j] x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_fixed h]

/-- A done configuration is the ordered reader's final configuration. -/
theorem done_ordered (bits : List Bool) (j : ℕ)
    (h : Done (FieldMachine.orderStep^[j] (FieldMachine.start bits))) :
    FieldMachine.orderStep^[j] (FieldMachine.start bits) = FieldMachine.ordered bits := by
  have fj : FieldMachine.orderStep (FieldMachine.orderStep^[j] (FieldMachine.start bits)) =
      FieldMachine.orderStep^[j] (FieldMachine.start bits) := by
    generalize FieldMachine.orderStep^[j] (FieldMachine.start bits) = c at h ⊢
    obtain ⟨s, i, t, o⟩ := c
    obtain ⟨hs, ho⟩ := h
    change s = _ at hs
    change o = [] at ho
    subst hs ho
    rfl
  have fk : FieldMachine.orderStep (FieldMachine.orderStep^[FieldMachine.orderedTime bits]
      (FieldMachine.start bits)) = FieldMachine.orderStep^[FieldMachine.orderedTime bits]
      (FieldMachine.start bits) := ordered_fixed bits
  have a := iterate_stable _ _ fj (le_max_left j (FieldMachine.orderedTime bits))
  have b := iterate_stable _ _ fk (le_max_right j (FieldMachine.orderedTime bits))
  exact a.symm.trans b

/-! Running the framing phase inside the whole machine. -/

theorem frames (bits : List Bool) (k : ℕ)
    (h : ∀ j < k, ¬ Done (FieldMachine.orderStep^[j] (FieldMachine.start bits))) :
    wstep^[k] (init bits) = .frame (pairStep^[k] (FieldMachine.start bits, [])) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (fun j hj => h j (by omega)),
      Function.iterate_succ_apply']
    have nd := h k (by omega)
    rw [← pair_fst] at nd
    simp [wstep, nd]

theorem guards (g : Machine.Cfg) (k : ℕ) : wstep^[k] (.guard g) = .guard (Machine.step^[k] g) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; rfl

/-- Framing rejected: the whole machine stays in the framing phase and
halts in the framer's rejection within 13m+4 transitions. -/
theorem whole_reject (bits : List Bool) (h : FieldMachine.orderedFields bits = none) :
    (∀ k, wstep^[k] (init bits) = .frame (pairStep^[k] (FieldMachine.start bits, []))) ∧
    wstep (wstep^[FieldMachine.orderedTime bits] (init bits)) =
      wstep^[FieldMachine.orderedTime bits] (init bits) := by
  have never : ∀ j, ¬ Done (FieldMachine.orderStep^[j] (FieldMachine.start bits)) := by
    intro j d
    have e := done_ordered bits j d
    rw [e] at d
    simp [FieldMachine.orderedFields, d.1] at h
  have all := fun k => frames bits k (fun j _ => never j)
  refine ⟨all, ?_⟩
  rw [all]
  have nd := never (FieldMachine.orderedTime bits)
  rw [← pair_fst] at nd
  simp only [wstep, nd, if_false, Whole.frame.injEq]
  have fx := ordered_fixed bits
  have copy_fixed : copyStep (FieldMachine.ordered bits)
      (pairStep^[FieldMachine.orderedTime bits] (FieldMachine.start bits, [])).2 =
      (pairStep^[FieldMachine.orderedTime bits] (FieldMachine.start bits, [])).2 := by
    rcases ordered_halts bits with a | r
    · simp [FieldMachine.orderedFields, a] at h
    · simp [copyStep, r]
  ext1
  · rw [pairStep, pair_fst]; exact fx
  · rw [pairStep, pair_fst]; exact copy_fixed

/-- Framing accepted: after the first done time T ≤ 13m+4, one handoff
transition starts the guard on the ordered stack and the reversed copy. -/
theorem whole_accept (bits : List Bool) (fs : List Field)
    (h : FieldMachine.orderedFields bits = some (fs, [])) :
    ∃ T ≤ FieldMachine.orderedTime bits,
      (∀ k ≤ T, wspace (wstep^[k] (init bits)) ≤ 8*bits.length + 2) ∧
      wstep^[T+1] (init bits) = .guard (Machine.start bits.reverse fs) := by
  have ord := Machine.ordered_input bits fs h
  have ex : ∃ k, Done (FieldMachine.orderStep^[k] (FieldMachine.start bits)) :=
    ⟨FieldMachine.orderedTime bits, by
      change Done (FieldMachine.ordered bits); rw [ord]; exact ⟨rfl, rfl⟩⟩
  classical
  let T := Nat.find ex
  have dT : Done (FieldMachine.orderStep^[T] (FieldMachine.start bits)) := Nat.find_spec ex
  have before : ∀ j < T, ¬ Done (FieldMachine.orderStep^[j] (FieldMachine.start bits)) :=
    fun j hj => Nat.find_min ex hj
  have eT := done_ordered bits T dT
  refine ⟨T, Nat.find_min' ex (by change Done (FieldMachine.ordered bits); rw [ord]; exact ⟨rfl, rfl⟩), ?_, ?_⟩
  · intro k hk
    rw [frames bits k (fun j hj => before j (by omega))]
    simp only [wspace]
    have a := FieldMachine.ordered_storage bits k
    have b := copy_length bits k
    rw [pair_fst]
    omega
  · rw [Function.iterate_succ_apply', frames bits T before]
    have p1 : (pairStep^[T] (FieldMachine.start bits, [])).1 = ⟨.accept, fs.flatMap Machine.enc, [], []⟩ := by
      rw [pair_fst, eT, ord]
    have p2 : (pairStep^[T] (FieldMachine.start bits, [])).2 = bits.reverse := by
      have i := copy_inv bits T
      simp only [p1, unread, if_true, List.append_nil] at i
      exact (List.reverse_reverse _).symm.trans (congrArg List.reverse i)
    simp only [wstep, p1, p2]
    rfl

theorem orderedFields_rest (bits : List Bool) {fs : List Field} {r : List Bool}
    (e : FieldMachine.orderedFields bits = some (fs, r)) : r = [] := by
  unfold FieldMachine.orderedFields at e
  by_cases a : (FieldMachine.ordered bits).state = .accept
  · simp only [a, if_true, Option.some.injEq, Prod.mk.injEq] at e
    exact e.2.symm
  · simp [a] at e

/-- The whole machine on every bit list of length m: it halts within 31m+10
transitions, uses at most 9m+2 cells at every time index, and accepts
exactly when the fields frame and the header is at most m. -/
theorem whole (bits : List Bool) :
    ∃ c n, wstep^[n] (init bits) = c ∧ wstep c = c ∧ n ≤ 31*bits.length + 10 ∧
      (Accepts c ↔ ∃ fs, FieldMachine.orderedFields bits = some (fs, []) ∧
        (guard bits.length fs).1.isSome) ∧
      ∀ i, wspace (wstep^[i] (init bits)) ≤ 9*bits.length + 2 := by
  rcases e : FieldMachine.orderedFields bits with _ | ⟨fs, r⟩
  · obtain ⟨all, fx⟩ := whole_reject bits e
    refine ⟨_, _, rfl, fx, by unfold FieldMachine.orderedTime; omega, ?_, ?_⟩
    · rw [all]; simp [Accepts]
    · intro i
      rw [all]
      simp only [wspace]
      have a := FieldMachine.ordered_storage bits i
      have b := copy_length bits i
      rw [pair_fst]
      omega
  · have hr := orderedFields_rest bits e
    subst hr
    obtain ⟨T, hT, stT, eT⟩ := whole_accept bits fs e
    have L := Machine.stack_length bits fs e
    have cb := countUp_charge bits.length
    have lb := bits_length_le bits.length
    have tail_space : ∀ j, wspace (wstep^[j + (T+1)] (init bits)) ≤ 9*bits.length + 2 := by
      intro j
      rw [Function.iterate_add_apply, eT, guards]
      have := Machine.storage bits.reverse fs j
      simp only [List.length_reverse] at this
      simp only [wspace]
      omega
    have space_all : ∀ i, wspace (wstep^[i] (init bits)) ≤ 9*bits.length + 2 := by
      intro i
      by_cases hi : i ≤ T
      · exact (stT i hi).trans (by omega)
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + (T+1) := ⟨i - (T+1), by omega⟩
        exact tail_space j
    unfold FieldMachine.orderedTime at hT
    cases fs with
    | nil =>
      have p := (Machine.run_absent bits.reverse).run
      refine ⟨_, _, by rw [Function.iterate_add_apply, eT, guards, p], rfl, ?_, ?_, space_all⟩
      · simp only [List.length_reverse]; omega
      · simp [Accepts, guard_absent]
    | cons f rest =>
      have p := (Machine.run_present bits.reverse f rest).run
      refine ⟨_, _, by rw [Function.iterate_add_apply, eT, guards, p], by simp [wstep]; split <;> rfl,
        ?_, ?_, space_all⟩
      · simp only [List.flatMap_cons, List.length_append, Machine.enc_length] at L
        unfold Machine.presentTime
        simp only [List.length_reverse]
        omega
      · simp only [Accepts, List.length_reverse]
        constructor
        · intro a
          refine ⟨f :: rest, rfl, ?_⟩
          rw [guard_spec]
          split at a <;> simp_all
        · rintro ⟨fs', hfs, g⟩
          simp only [Option.some.injEq, Prod.mk.injEq, and_true] at hfs
          subst hfs
          rw [guard_spec] at g
          split at g <;> simp_all

end MRCN.Incidence.Wiring.Header.Pipeline
