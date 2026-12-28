import MRCN.StackProgram
import Mathlib.Data.Finite.Prod

/-! Deterministic multitape simulation. Each tape is two-way infinite
with a distinct blank. The left half starts just left of the head, and
the right half starts under it. Transition choices see only scanned
symbols and finite control. Moving left precedes a push. Popping erases
and moves right, even on an entirely blank tape. -/
set_option autoImplicit false
namespace MRCN.Machines.Tapes

variable {K A R : Type}

structure Tape (A : Type) where
  left : ℕ → Option A
  right : ℕ → Option A

def load (l : List A) : Tape A := ⟨fun _ => none, fun i => l[i]?⟩

def prepend (x : Option A) (f : ℕ → Option A) : ℕ → Option A
  | 0 => x
  | n+1 => f n

inductive Action (K A : Type) where
  | stay
  | left (k : K)
  | write (k : K) (a : A)
  | eraseRight (k : K)

variable [DecidableEq K]

def act (s : K → Tape A) : Action K A → K → Tape A
  | .stay => s
  | .left k => Function.update s k
      ⟨fun n => (s k).left (n+1), prepend ((s k).left 0) (s k).right⟩
  | .write k a => Function.update s k
      ⟨(s k).left, prepend (some a) (fun n => (s k).right (n+1))⟩
  | .eraseRight k => Function.update s k
      ⟨prepend none (s k).left, fun n => (s k).right (n+1)⟩

/-- Only finite sets enter the transition table. -/
structure Machine (K A R : Type) [Finite K] [Finite A] [Finite R] where
  Q : Type
  fin : Finite Q
  start : Q ⊕ R
  next : Q → (K → Option A) → (Q ⊕ R) × Action K A

variable [Finite K] [Finite A] [Finite R]

abbrev Machine.Cfg (t : Machine K A R) := (t.Q ⊕ R) × (K → Tape A)

def Machine.step (t : Machine K A R) : t.Cfg → t.Cfg
  | (.inr r,s) => (.inr r,s)
  | (.inl q,s) =>
    let a := t.next q (fun k => (s k).right 0)
    (a.1,act s a.2)

variable (p : Prog K A R)

def enter : p.Q ⊕ R → (p.Q × Bool) ⊕ R
  | .inl q => .inl (q,false)
  | .inr r => .inr r

def simulate : Machine K A R where
  Q := p.Q × Bool
  fin := by letI := p.fin; infer_instance
  start := enter p p.start
  next := fun (q,b) read =>
    match p.code q, b with
    | .push k _ _, false => (.inl (q,true), .left k)
    | _, false => (.inl (q,true), .stay)
    | .push k a x, true => (enter p x, .write k a)
    | .pop k f, true => (enter p (f (read k)), .eraseRight k)
    | .jump x, true => (enter p x, .stay)

def liftCfg (c : p.Cfg) : (simulate p).Cfg := (enter p c.1,load ∘ c.2)

omit [Finite A] in
private theorem pop_eq (l : List A) :
    (⟨prepend none (load l).left,fun n => (load l).right (n+1)⟩ : Tape A) =
      load l.tail := by
  unfold load
  congr 1
  · funext n; cases n <;> rfl
  · funext n; cases l <;> rfl

omit [Finite A] in
private theorem push_eq (l : List A) (a : A) :
    (⟨fun n => (load l).left (n+1),
      prepend (some a) (fun n => prepend ((load l).left 0) (load l).right (n+1))⟩ : Tape A) =
      load (a::l) := by
  unfold load
  congr 1
  funext n; cases n <;> rfl

omit [Finite A] in
private theorem read_eq (l : List A) : (load l).right 0 = l.head? := by cases l <;> rfl

theorem two_steps (c : p.Cfg) :
    (simulate p).step ((simulate p).step (liftCfg p c)) = liftCfg p (p.step c) := by
  rcases c with ⟨q|r,s⟩
  · cases h : p.code q with
    | jump x => simp [Machine.step,liftCfg,simulate,enter,Prog.step,h,act,Op.run]
    | push k a x =>
      simp only [Machine.step,liftCfg,simulate,enter,Prog.step,h,act,Op.run,
        Function.update_self,Function.comp_apply,push_eq,Function.update_idem]
      congr 1
      funext i
      by_cases hi : i = k
      · subst i; simp
      · simp [hi]
    | pop k f =>
      simp only [Machine.step,liftCfg,simulate,enter,Prog.step,h,act,Op.run,
        Function.comp_apply,pop_eq,read_eq]
      congr 1
      funext i
      by_cases hi : i = k
      · subst i; simp
      · simp [hi]
  · rfl

theorem iterate (n : ℕ) (c : p.Cfg) :
    (simulate p).step^[2*n] (liftCfg p c) = liftCfg p (p.step^[n] c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, ih,
      Function.iterate_succ_apply' p.step]
    exact two_steps _ _

theorem halts {s u : Stacks K A} {r : R} {t : ℕ} (h : p.Runs s r u t) :
    (simulate p).step^[2*t] ((simulate p).start,load ∘ s) = (.inr r,load ∘ u) := by
  change (simulate p).step^[2*t] (liftCfg p (p.start,s)) = _
  rw [iterate,h.halted]
  rfl

end MRCN.Machines.Tapes
