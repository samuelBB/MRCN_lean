import MRCN.StackNumber

/-! Loops over registers. `each` empties a register one number at a time
and `upto` counts one register up to another. Both rules are stated with
the processed prefix (or the count) as the only loop variable, so a loop
is proved by one step equation. -/
set_option autoImplicit false
namespace MRCN.Machines
open Prog

section
variable {G R S : Type} [DecidableEq G] [Finite S] {w : ℕ} {v : Regs G}

/-- While P is nonempty run the body, which must take one number off P. -/
def each (P : G) (body : S → Prog (Work G) Cell S) : S → Prog (Work G) Cell S :=
  loop fun c => (more P).bind fun b =>
    if b then (body c).bind fun d => ret (.inl d) else ret (.inr c)

theorem each_does {P : G} {body : S → Prog (Work G) Cell S} {l : List ℕ} (c : List ℕ → S)
    (st : List ℕ → List ℕ → Regs G) (n : ℕ) (hP : ∀ d r, st d r P = r)
    (step : ∀ d x r, l = d ++ x :: r →
      Does w (body (c d)) (st d (x :: r)) (c (d ++ [x])) (st (d ++ [x]) r) n) :
    Does w (each P body (c [])) (st [] l) (c l) (st l []) ((n+2)*l.length + 2) := by
  suffices H : ∀ r d, l = d ++ r →
      Does w (each P body (c d)) (st d r) (c l) (st l []) ((n+2)*r.length + 2) from H l [] rfl
  intro r
  induction r with
  | nil =>
    intro d e
    rw [List.append_nil] at e
    subst e
    have m := more_does (w := w) P (st l [])
    rw [hP] at m
    exact Does.to (Does.last (Does.bind m (Does.ret _ _))) rfl rfl (by simp)
  | cons x r ih =>
    intro d e
    have m := more_does (w := w) P (st d (x :: r))
    rw [hP] at m
    refine Does.to (Does.next (Does.bind m (Does.bind (step d x r e) (Does.ret _ _)))
      (ih (d ++ [x]) (by simp [e]))) rfl rfl ?_
    simp only [List.length_cons]
    ring_nf
    omega

/-- While C is below N run the body, which must raise C by one. -/
def upto (C N : G) (body : S → Prog (Work G) Cell S) : S → Prog (Work G) Cell S :=
  loop fun c => (cmp C N).bind fun o =>
    if o = .lt then (body c).bind fun d => ret (.inl d) else ret (.inr c)

theorem upto_does {C N : G} (h : C ≠ N) {body : S → Prog (Work G) Cell S} {m : ℕ} (hm : m < 2^w)
    (c : ℕ → S) (st : ℕ → Regs G) (n : ℕ) (hC : ∀ i, ∃ l, st i C = i :: l) (hN : ∀ i, ∃ l, st i N = m :: l)
    (step : ∀ i < m, Does w (body (c i)) (st i) (c (i+1)) (st (i+1)) n) :
    Does w (upto C N body (c 0)) (st 0) (c m) (st m) ((n+2)*m + 2) := by
  suffices H : ∀ k i, i + k = m →
      Does w (upto C N body (c i)) (st i) (c m) (st m) ((n+2)*k + 2) from H m 0 (by omega)
  intro k
  induction k with
  | zero =>
    intro i e
    obtain rfl : i = m := by omega
    obtain ⟨l, a⟩ := hC i
    obtain ⟨l', b⟩ := hN i
    have q := cmp_does (w := w) h a b hm hm
    rw [compare_eq_iff_eq.mpr rfl] at q
    exact Does.to (Does.last (Does.bind q (Does.ret _ _))) rfl rfl (by simp)
  | succ k ih =>
    intro i e
    obtain ⟨l, a⟩ := hC i
    obtain ⟨l', b⟩ := hN i
    have q := cmp_does (w := w) h a b (by omega) hm
    rw [compare_lt_iff_lt.mpr (by omega)] at q
    refine Does.to (Does.next (Does.bind q (Does.bind (step i (by omega)) (Does.ret _ _)))
      (ih (i+1) (by omega))) rfl rfl ?_
    ring_nf
    omega
end

section
variable {G : Type} [DecidableEq G] {w : ℕ} {v : Regs G}

/-- Move every number from a to b, reversing the order. -/
def flip (a b : G) : Prog (Work G) Cell Unit := each a (fun _ => mv a b) ()

theorem flip_does {a b : G} (h : a ≠ b) (l : List ℕ) (e : v a = l) (hl : ∀ x ∈ l, x < 2^w) :
    Does w (flip a b) v () (Function.update (Function.update v a []) b (l.reverse ++ v b)) (3*l.length + 2) := by
  have q := each_does (w := w) (P := a) (body := fun _ : Unit => mv a b) (l := l) (fun _ => ())
    (fun d r => Function.update (Function.update v a r) b (d.reverse ++ v b)) 1
    (fun d r => by simp [h]) (fun d x r e' => by
      refine (mv_does h (x := x) (l := r) (by simp [h]) (hl x (by simp [e']))).to rfl ?_ le_rfl
      stk)
  have e0 : Function.update (Function.update v a l) b (([] : List ℕ).reverse ++ v b) = v := by
    rw [← e]; simp
  dsimp only at q
  rw [e0] at q
  exact q

/-- Raise the top of a by a constant. -/
def bump (a : G) : ℕ → Prog (Work G) Cell Unit
  | 0 => ret ()
  | k+1 => incr a ;; bump a k

theorem bump_does {a : G} {x : ℕ} {l : List ℕ} (k : ℕ) (e : v a = x :: l) (h : x + k < 2^w) :
    Does w (bump a k) v () (Function.update v a ((x+k) :: l)) k := by
  induction k generalizing v x with
  | zero => refine (Does.ret _ _).to rfl ?_ le_rfl; rw [Nat.add_zero, ← e]; simp
  | succ k ih =>
    refine Does.to ((incr_does e (by omega)).andThen (ih (x := x+1) (by simp) (by omega))) rfl ?_ (by omega)
    rw [Function.update_idem, Nat.add_right_comm, Nat.add_assoc]

/-- Push several copies of register tops, each raised by a constant. -/
def emits (E : G) : List (G × ℕ) → Prog (Work G) Cell Unit
  | [] => ret ()
  | (r, o) :: t => dup r E ;; bump E o ;; emits E t

/-- Operations used by `emits`. -/
def emitCost (t : List (G × ℕ)) : ℕ := (t.map fun i => i.2 + 1).sum

/-- Value denoted by an item in a register state. -/
def item (v : Regs G) (i : G × ℕ) : ℕ := (v i.1).headD 0 + i.2

theorem emits_does {E : G} (t : List (G × ℕ)) (h : ∀ i ∈ t, i.1 ≠ E ∧ v i.1 ≠ [] ∧ item v i < 2^w) :
    Does w (emits E t) v () (Function.update v E ((t.map (item v)).reverse ++ v E)) (emitCost t) := by
  induction t generalizing v with
  | nil => exact (Does.ret _ _).to rfl (by simp) (by simp [emitCost])
  | cons i t ih =>
    obtain ⟨r, o⟩ := i
    obtain ⟨ne, nz, lt⟩ := h (r, o) List.mem_cons_self
    obtain ⟨x, l, e⟩ := List.exists_cons_of_ne_nil nz
    simp only at ne e
    simp only [item, e, List.headD_cons] at lt
    have same : ∀ j ∈ t, item (Function.update v E ((x+o) :: v E)) j = item v j := by
      intro j hj
      simp [item, (h j (List.mem_cons_of_mem _ hj)).1]
    have q := ih (v := Function.update v E ((x+o) :: v E)) (fun j hj => by
      obtain ⟨a, b, c⟩ := h j (List.mem_cons_of_mem _ hj)
      exact ⟨a, by simpa [a] using b, by rw [same j hj]; exact c⟩)
    have b := bump_does (w := w) (v := Function.update v E (x :: v E)) (a := E) (x := x) (l := v E) o (by simp) lt
    rw [Function.update_idem] at b
    refine Does.to ((dup_does ne e (by omega)).andThen (b.andThen q)) rfl ?_ (by simp [emitCost]; omega)
    rw [Function.update_idem, List.map_congr_left same]
    simp [item, e]

/-- Replace the content of a one-number register by zero. -/
def reset (a : G) : Prog (Work G) Cell Unit := drop a ;; zero a

theorem reset_does {a : G} {x : ℕ} {l : List ℕ} (e : v a = x :: l) (hx : x < 2^w) :
    Does w (reset a) v () (Function.update v a (0 :: l)) 2 := by
  refine Does.to ((drop_does e hx).andThen (zero_does a _)) rfl ?_ le_rfl
  simp

/-- Add the top of b to the top of a, using c for the sum. -/
def gain (a b c : G) : Prog (Work G) Cell Unit := plus a b c ;; drop a ;; mv c a

theorem gain_does {a b c : G} (ab : a ≠ b) (ac : a ≠ c) {x y : ℕ} {l k : List ℕ} (ea : v a = x :: l)
    (eb : v b = y :: k) (h : x + y < 2^w) :
    Does w (gain a b c) v () (Function.update v a ((x+y) :: l)) 3 := by
  refine Does.to ((plus_does c ab ea eb (by omega) (by omega)).andThen
    ((drop_does (x := x) (l := l) (by simp [ac, ea]) (by omega)).andThen
      (mv_does ac.symm (x := x+y) (l := v c) (by simp [ac.symm]) h))) rfl ?_ le_rfl
  stk

end
end MRCN.Machines
