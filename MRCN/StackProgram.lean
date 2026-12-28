import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

/-! Structured programs that are finite-control stack machines by
construction. A program has a finite type of control points, each holding
one instruction: push one symbol, pop one symbol and branch on it, or
jump. It either sits at a control point or has left with a result.
Sequencing and loops build new control types from old ones, so there is no
interpreter and no unbounded control. `Runs p s r s' t` says that p leaves
with result r and stacks s' within t transitions. Bounds are upper bounds
and compose by rules, one for each constructor. -/
set_option autoImplicit false
namespace MRCN.Machines

/-- One instruction, naming its successor. -/
inductive Op (K A X : Type) where
  | push (k : K) (a : A) (x : X)
  | pop (k : K) (x : Option A → X)
  | jump (x : X)

abbrev Stacks (K A : Type) := K → List A

namespace Op
variable {K A X Y : Type} [DecidableEq K]

def run : Op K A X → Stacks K A → X × Stacks K A
  | push k a x, s => (x, Function.update s k (a :: s k))
  | pop k x, s => (x (s k).head?, Function.update s k (s k).tail)
  | jump x, s => (x, s)

def map (f : X → Y) : Op K A X → Op K A Y
  | push k a x => push k a (f x)
  | pop k x => pop k (fun a => f (x a))
  | jump x => jump (f x)

theorem run_map (f : X → Y) (o : Op K A X) (s : Stacks K A) :
    (o.map f).run s = (f (o.run s).1, (o.run s).2) := by cases o <;> rfl

end Op

/-- A stack machine with finite control Q and exits R. -/
structure Prog (K A R : Type) : Type 1 where
  Q : Type
  fin : Finite Q
  code : Q → Op K A (Q ⊕ R)
  start : Q ⊕ R

/-- b is reached from a within t applications of f. -/
def Within {X : Type} (f : X → X) (t : ℕ) (a b : X) : Prop := ∃ n ≤ t, f^[n] a = b

theorem Within.trans {X : Type} {f : X → X} {a b c : X} {t u : ℕ}
    (h : Within f t a b) (g : Within f u b c) : Within f (t+u) a c := by
  obtain ⟨n, nt, e⟩ := h
  obtain ⟨k, ku, w⟩ := g
  exact ⟨k+n, by omega, by rw [Function.iterate_add_apply, e, w]⟩

namespace Prog
variable {K A R S : Type} [DecidableEq K]

abbrev Cfg (p : Prog K A R) := (p.Q ⊕ R) × Stacks K A

/-- One transition. Exits are fixed. -/
def step (p : Prog K A R) : p.Cfg → p.Cfg
  | (.inl q, s) => (p.code q).run s
  | (.inr r, s) => (.inr r, s)

structure Runs (p : Prog K A R) (s : Stacks K A) (r : R) (s' : Stacks K A) (t : ℕ) : Prop where
  run : Within p.step t (p.start, s) (.inr r, s')

theorem Runs.mono {p : Prog K A R} {s s' : Stacks K A} {r : R} {t u : ℕ} (h : Runs p s r s' t)
    (e : t ≤ u) : Runs p s r s' u :=
  ⟨by obtain ⟨n, a, b⟩ := h.run; exact ⟨n, a.trans e, b⟩⟩

theorem Runs.to {p : Prog K A R} {s s' s'' : Stacks K A} {r r' : R} {t u : ℕ} (h : Runs p s r s' t)
    (er : r = r') (es : s' = s'') (e : t ≤ u) : Runs p s r' s'' u := by
  subst er; subst es; exact h.mono e

theorem step_exit (p : Prog K A R) (r : R) (s : Stacks K A) (n : ℕ) :
    p.step^[n] (.inr r, s) = (.inr r, s) := Function.iterate_fixed rfl n

/-- The bound is an actual halting time: after t transitions the machine
sits at the exit. -/
theorem Runs.halted {p : Prog K A R} {s s' : Stacks K A} {r : R} {t : ℕ} (h : Runs p s r s' t) :
    p.step^[t] (p.start, s) = (.inr r, s') := by
  obtain ⟨n, le, e⟩ := h.run
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_comm, Function.iterate_add_apply, e, step_exit]

theorem Runs.unique {p : Prog K A R} {s s' s'' : Stacks K A} {r r' : R} {t u : ℕ}
    (h : Runs p s r s' t) (g : Runs p s r' s'' u) : r = r' ∧ s' = s'' := by
  have a := (h.mono (Nat.le_max_left t u)).halted
  rw [(g.mono (Nat.le_max_right t u)).halted] at a
  simp only [Prod.mk.injEq, Sum.inr.injEq] at a
  exact ⟨a.1.symm, a.2.symm⟩

/-- Total cells on all stacks. -/
def cells [Fintype K] (s : Stacks K A) : ℕ := ∑ k, (s k).length

/-- Each transition adds at most one cell. -/
theorem cells_step [Fintype K] (p : Prog K A R) (c : p.Cfg) : cells (p.step c).2 ≤ cells c.2 + 1 := by
  have upd (s : Stacks K A) (k : K) (l : List A) (h : l.length ≤ (s k).length + 1) :
      cells (Function.update s k l) ≤ cells s + 1 := by
    unfold cells
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← Finset.add_sum_erase _ (fun k => (s k).length) (Finset.mem_univ k)]
    have : ∑ x ∈ Finset.univ.erase k, (Function.update s k l x).length = ∑ x ∈ Finset.univ.erase k, (s x).length :=
      Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    rw [this, Function.update_self]
    omega
  obtain ⟨q | r, s⟩ := c
  · show cells ((p.code q).run s).2 ≤ _
    cases p.code q with
    | push k a x => exact upd s k _ (by simp)
    | pop k x => exact upd s k _ (by simp; omega)
    | jump x => exact Nat.le_succ _
  · exact Nat.le_succ _

/-- Storage at every time index is at most the initial storage plus time. -/
theorem cells_iter [Fintype K] (p : Prog K A R) (s : Stacks K A) (n : ℕ) :
    cells (p.step^[n] (p.start, s)).2 ≤ cells s + n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; have := cells_step p (p.step^[n] (p.start, s)); omega

/-- A halted run bounds storage for all time by its clock. -/
theorem Runs.storage [Fintype K] {p : Prog K A R} {s s' : Stacks K A} {r : R} {t : ℕ}
    (h : Runs p s r s' t) (n : ℕ) : cells (p.step^[n] (p.start, s)).2 ≤ cells s + t := by
  rcases le_total n t with le | le
  · have := cells_iter p s n; omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Nat.add_comm, Function.iterate_add_apply, h.halted, step_exit]
    have := cells_iter p s t
    rwa [h.halted] at this

/-- Transfer a run along a map that commutes with steps at control points. -/
theorem simulate {X : Type} (p : Prog K A R) (g : X → X) (f : p.Cfg → X)
    (com : ∀ q s, f (p.step (.inl q, s)) = g (f (.inl q, s))) {t : ℕ} {c : p.Cfg} {r : R}
    {s' : Stacks K A} (h : Within p.step t c (.inr r, s')) : Within g t (f c) (f (.inr r, s')) := by
  obtain ⟨n, le, e⟩ := h
  induction n generalizing c t with
  | zero => exact ⟨0, Nat.zero_le _, by rw [← e]; rfl⟩
  | succ n ih =>
    obtain ⟨q | x, s⟩ := c
    · rw [Function.iterate_succ_apply] at e
      obtain ⟨k, kn, w⟩ := ih (t := n) le_rfl e
      exact ⟨k+1, by omega, by rw [Function.iterate_succ_apply, ← com, w]⟩
    · rw [step_exit] at e
      exact ⟨0, Nat.zero_le _, by rw [← e]; rfl⟩

/-! Constructors. -/

def ret (r : R) : Prog K A R := ⟨Empty, inferInstance, nofun, .inr r⟩

def push (k : K) (a : A) : Prog K A Unit := ⟨Unit, inferInstance, fun _ => .push k a (.inr ()), .inl ()⟩

def pop (k : K) : Prog K A (Option A) := ⟨Unit, inferInstance, fun _ => .pop k .inr, .inl ()⟩

section
variable (p : Prog K A S) (q : S → Prog K A R)

private def enter (x : S) : (q x).Q ⊕ R → (p.Q ⊕ Σ x, (q x).Q) ⊕ R
  | .inl b => .inl (.inr ⟨x, b⟩)
  | .inr r => .inr r

private def link : p.Q ⊕ S → (p.Q ⊕ Σ x, (q x).Q) ⊕ R
  | .inl a => .inl (.inl a)
  | .inr x => enter p q x (q x).start

/-- Run p, then q on its result. The exit of p is the start of q. -/
def bind [Finite S] : Prog K A R where
  Q := p.Q ⊕ Σ x, (q x).Q
  fin := by have := p.fin; have := fun x => (q x).fin; infer_instance
  code
    | .inl a => (p.code a).map (link p q)
    | .inr ⟨x, b⟩ => ((q x).code b).map (enter p q x)
  start := link p q p.start

theorem Runs.bind [Finite S] {p : Prog K A S} {q : S → Prog K A R} {s s' s'' : Stacks K A} {x : S} {r : R} {t u : ℕ}
    (h : Runs p s x s' t) (g : Runs (q x) s' r s'' u) : Runs (p.bind q) s r s'' (t+u) := by
  have a := simulate p (p.bind q).step (fun c => (link p q c.1, c.2))
    (fun q' s => by show _ = ((p.code q').map _).run s; rw [Op.run_map]; rfl) h.run
  have b := simulate (q x) (p.bind q).step (fun c => (enter p q x c.1, c.2))
    (fun q' s => by show _ = (((q x).code q').map _).run s; rw [Op.run_map]; rfl) g.run
  exact ⟨a.trans b⟩
end

section
variable (body : S → Prog K A (S ⊕ R))

private def again (x : S) : (body x).Q ⊕ (S ⊕ R) → (S ⊕ Σ x, (body x).Q) ⊕ R
  | .inl b => .inl (.inr ⟨x, b⟩)
  | .inr (.inl y) => .inl (.inl y)
  | .inr (.inr r) => .inr r

/-- Run the body from control value x. A left result is the next control
value; a right result leaves the loop. Each round costs one jump. -/
def loop [Finite S] (x : S) : Prog K A R where
  Q := S ⊕ Σ x, (body x).Q
  fin := by have := fun x => (body x).fin; infer_instance
  code
    | .inl y => .jump (again body y (body y).start)
    | .inr ⟨y, b⟩ => ((body y).code b).map (again body y)
  start := .inl (.inl x)

private theorem round [Finite S] {body : S → Prog K A (S ⊕ R)} {x z : S} {s s' : Stacks K A} {o : S ⊕ R} {t : ℕ}
    (h : Runs (body x) s o s' t) :
    Within (loop body z).step (t+1) (.inl (.inl x), s) (again body x (.inr o), s') := by
  have a := simulate (body x) (loop body z).step (fun c => (again body x c.1, c.2))
    (fun q' s => by show _ = (((body x).code q').map _).run s; rw [Op.run_map]; rfl) h.run
  have b : Within (loop body z).step 1 (.inl (.inl x), s) (again body x (body x).start, s) := ⟨1, le_rfl, rfl⟩
  rw [Nat.add_comm]
  exact b.trans a

theorem Runs.next [Finite S] {body : S → Prog K A (S ⊕ R)} {x y : S} {s s' s'' : Stacks K A} {r : R} {t u : ℕ}
    (h : Runs (body x) s (.inl y) s' t) (g : Runs (loop body y) s' r s'' u) :
    Runs (loop body x) s r s'' (t+1+u) := by
  have e : (loop body y).step = (loop body x).step := by
    funext c
    obtain ⟨_ | _, _⟩ := c <;> rfl
  have w := g.run
  rw [e] at w
  exact ⟨(round h).trans w⟩

theorem Runs.last [Finite S] {body : S → Prog K A (S ⊕ R)} {x : S} {s s' : Stacks K A} {r : R} {t : ℕ}
    (h : Runs (body x) s (.inr r) s' t) : Runs (loop body x) s r s' (t+1) := ⟨round h⟩
end

theorem Runs.ret (r : R) (s : Stacks K A) : Runs (ret r) s r s 0 := ⟨0, le_rfl, rfl⟩

theorem Runs.push (k : K) (a : A) (s : Stacks K A) :
    Runs (push k a) s () (Function.update s k (a :: s k)) 1 := ⟨1, le_rfl, rfl⟩

theorem Runs.some {k : K} {a : A} {l : List A} {s : Stacks K A} (h : s k = a :: l) :
    Runs (pop k) s (some a) (Function.update s k l) 1 := by
  have e : (Prog.pop k : Prog K A (Option A)).step (.inl (), s) =
      (.inr (s k).head?, Function.update s k (s k).tail) := rfl
  rw [h] at e
  exact ⟨1, le_rfl, e⟩

theorem Runs.none {k : K} {s : Stacks K A} (h : s k = []) : Runs (pop k) s (none : Option A) s 1 := by
  have e : (Prog.pop k : Prog K A (Option A)).step (.inl (), s) =
      (.inr (s k).head?, Function.update s k (s k).tail) := rfl
  rw [h, List.tail_nil, ← h, Function.update_eq_self, h] at e
  exact ⟨1, le_rfl, e⟩

/-- Sequencing after a program without a result. -/
def andThen (p : Prog K A Unit) (q : Prog K A R) : Prog K A R := p.bind fun _ => q

theorem Runs.andThen {p : Prog K A Unit} {q : Prog K A R} {s s' s'' : Stacks K A} {r : R} {t u : ℕ}
    (h : Runs p s () s' t) (g : Runs q s' r s'' u) : Runs (p.andThen q) s r s'' (t+u) := h.bind g

end Prog

infixr:60 " ;; " => Prog.andThen

/-- Equality of two stack states written as updates. -/
macro "stk" : tactic =>
  `(tactic| (funext k; simp only [Function.update_apply]; (repeat' split) <;> simp_all))

end MRCN.Machines
