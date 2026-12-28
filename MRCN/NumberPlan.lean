import MRCN.NumberCompile

/-! # Plans: numerical programs that store lists

A plan writes the output of an `Emit` program to a list of the store, runs
two plans in turn, or repeats a plan. `Plan.runs` turns a plan into a stack
program with a polynomial number of operations, given one bound m for every
store that occurs. Without repetition `Plan.grow` supplies m, so a straight
plan needs no hypothesis at all. -/
set_option autoImplicit false
namespace MRCN.Num
open Charge Machines Machines.Prog Machines.Wire Machines.Wire.Reg

inductive Plan where
  | set (r : Slot) (c : Emit)
  | seq (a b : Plan)
  | iter (n : Exp) (b : Plan)

/-- Registers v with the store replaced by M. -/
def fill (v : Regs Reg) (M : Store) : Regs Reg
  | D => M 0 | N => M 1 | H => M 2 | I => M 3 | J => M 4 | K => M 5 | U => M 6 | k => v k

theorem fill_loc (v : Regs Reg) (M : Store) (r : Slot) : fill v M (loc r) = M r := by fin_cases r <;> rfl
theorem fill_set (v : Regs Reg) (M : Store) (r : Slot) (l : List ℕ) :
    Function.update (fill v M) (loc r) l = fill v (Function.update M r l) := by
  fin_cases r <;> (funext k; cases k <;> simp [loc, fill])
@[simp] theorem fill_fill (v : Regs Reg) (M L : Store) : fill (fill v M) L = fill v L := by funext k; cases k <;> rfl

namespace Plan

def run : Plan → Store → Store
  | set r c, M => Function.update M r (c.out M [])
  | seq a b, M => b.run (a.run M)
  | iter n b, M => b.run^[n.val M []] M

def fine : Plan → Bool
  | set _ c => c.fine
  | seq a b => a.fine && b.fine
  | iter n b => n.small && n.fine && b.fine

/-- Every store that occurs is bounded by m. -/
def Safe (m : ℕ) : Plan → Store → Prop
  | set _ _, M => Fits m M
  | seq a b, M => a.Safe m M ∧ b.Safe m (a.run M)
  | iter n b, M => Fits m M ∧ ∀ i < n.val M [], b.Safe m (b.run^[i] M)

theorem Safe.fits {m : ℕ} {p : Plan} {M : Store} (h : p.Safe m M) : Fits m M := by
  induction p generalizing M with
  | set r c => exact h
  | seq a b iha _ => exact iha h.1
  | iter n b _ => exact h.1

/-- Word width, given a bound for the stores. -/
def wide : Plan → Bound
  | set _ c => c.wide (.fixed 0)
  | seq a b => a.wide + b.wide
  | iter n b => n.wide (.fixed 0) + b.wide + 1

def time : Plan → Bound
  | set _ c => c.time + (.fixed 6*.input + .fixed 4)
  | seq a b => a.time + b.time
  | iter n b => n.time + ((b.time + .fixed 3)*.input + .fixed 6)

/-- Empty a register. -/
def clear (a : Reg) : Machine Unit := each a (fun _ => drop a) ()

theorem clear_does {w : ℕ} {v : Regs Reg} {a : Reg} (h : ∀ x ∈ v a, x < 2^w) :
    Does w (clear a) v () (Function.update v a []) (3*(v a).length + 2) := by
  generalize e : v a = l at h ⊢
  have q := each_does (w := w) (P := a) (body := fun _ : Unit => drop a) (l := l) (fun _ => ())
    (fun _ r => Function.update v a r) 1 (fun d r => by simp) (fun d x r e' =>
      (drop_does (x := x) (l := r) (by simp) (h x (by simp [e']))).to rfl (by simp) le_rfl)
  exact q.from (by rw [← e]; simp)

def code : Plan → Machine Unit
  | set r c => c.code ;; clear (loc r) ;; flip O (loc r)
  | seq a b => a.code ;; b.code
  | iter n b => n.code ;; mv R S ;; zero Z ;; upto Z S (fun _ : Unit => b.code ;; incr Z) () ;; drop Z ;; drop S

/-- The general theorem for plans. -/
theorem runs {m w : ℕ} (mw : m ≤ w) (p : Plan) : ∀ {M : Store} {v : Regs Reg}, p.fine = true → p.Safe m M →
    p.wide.eval m ≤ w → v E = [] → v Y = [] → v O = [] →
    Does w p.code (fill v M) () (fill v (p.run M)) (p.time.eval w) := by
  have up {x B : ℕ} (h : x ≤ B) : x < 2^B := h.trans_lt Nat.lt_two_pow_self
  have env (q : Bound) : Env q m [] := fun x h => absurd h List.not_mem_nil
  induction p with
  | set r c =>
    intro M v f s hw e y o
    have g := c.runs s mw f (env _) hw (v := fill v M) ⟨fill_loc v M, e, y⟩
    obtain ⟨b1, b2⟩ := c.bound s f (env (.fixed 0))
    have fm := s.mono mw
    have h1 := clear_does (w := w) (v := Function.update (fill v M) O ((c.out M []).reverse ++ fill v M O)) (a := loc r)
      (by simpa [loc_ne r, fill_loc] using (fm r).2)
    have h2 := flip_does (w := w) (v := Function.update (Function.update (fill v M) O ((c.out M []).reverse ++ fill v M O)) (loc r) [])
      (a := O) (b := loc r) (loc_ne r).2.2.2.2.2.2.2.2.2.2.2.2.symm (c.out M []).reverse
      (by simp [(loc_ne r).2.2.2.2.2.2.2.2.2.2.2.2.symm, fill, o]) (fun x hx => pow_lt (b2 x (List.mem_reverse.mp hx)) hw)
    refine (g.andThen (h1.andThen h2)).to rfl ?_ ?_
    · rw [run, ← fill_set]
      have ne := (loc_ne r).2.2.2.2.2.2.2.2.2.2.2.2
      have o' : fill v M O = [] := o
      funext k
      by_cases h1 : k = loc r
      · subst h1; simp
      · by_cases h2 : k = O
        · subst h2; simp [ne.symm, o']
        · simp [h1, h2]
    · have l := (fm r).1
      simp only [time, wide, Bd.add, Bd.mul, Bd.fixed, Bd.input, ne_eq, loc_ne r, not_false_eq_true, Function.update_of_ne,
        fill_loc, List.length_reverse] at *
      omega
  | seq a b iha ihb =>
    intro M v f s hw e y o
    simp only [fine, Bool.and_eq_true] at f
    simp only [wide, Bd.add] at hw
    exact ((iha f.1 s.1 (by omega) e y o).andThen (ihb f.2 s.2 (by omega) e y o)).to rfl rfl le_rfl
  | iter n b ihb =>
    intro M v f s hw e y o
    simp only [fine, Bool.and_eq_true] at f
    simp only [wide, Bd.add, Bd.one] at hw
    have nb := (n.bound s.1 f.1.2 (env (.fixed 0))).2 f.1.1
    have h1 := n.runs s.1 mw f.1.2 (env (.fixed 0)) (by omega) (v := fill v M) ⟨fill_loc v M, e, y⟩
    obtain ⟨L, hL⟩ : ∃ L, L = n.val M [] := ⟨_, rfl⟩
    have h2 := upto_does (w := w) (C := Z) (N := S) (by decide) (m := L) (up (by omega))
      (body := fun _ : Unit => b.code ;; incr Z) (fun _ => ())
      (fun i => fill (Function.update (Function.update v Z (i :: v Z)) S (L :: v S)) (b.run^[i] M))
      (b.time.eval w + 1) (fun i => ⟨v Z, by simp [fill]⟩) (fun i => ⟨v S, by simp [fill]⟩) (fun i hi => by
        have g := ihb (v := Function.update (Function.update v Z (i :: v Z)) S (L :: v S)) f.2 (s.2 i (hL ▸ hi)) (by omega)
          (by simp [e]) (by simp [y]) (by simp [o])
        refine (g.andThen (incr_does (a := Z) (x := i) (l := v Z) (by simp [fill]) (up (by omega)))).to rfl ?_ le_rfl
        beta_reduce
        rw [Function.iterate_succ_apply']
        funext k; cases k <;> simp [fill])
    refine (h1.andThen ((mv_does (a := R) (b := S) (by decide) (x := L) (l := v R) (by simp [hL, fill]) (up (by omega))).andThen
      ((zero_does Z _).andThen ((h2.from ?_).andThen
      ((drop_does (a := Z) (x := L) (l := v Z) (by simp [fill]) (up (by omega))).andThen
      (drop_does (a := S) (x := L) (l := v S) (by simp [fill]) (up (by omega)))))))).to rfl ?_ ?_
    · funext k; cases k <;> simp [fill]
    · rw [run, ← hL]
      funext k; cases k <;> simp [fill]
    · have : (b.time.eval w + 1 + 2)*L ≤ (b.time.eval w + 3)*w := Nat.mul_le_mul_left _ (by omega)
      simp only [time, Bd.add, Bd.mul, Bd.fixed, Bd.input]; omega

/-! ## Plans without repetition -/

def straight : Plan → Bool
  | set _ _ => true
  | seq a b => a.straight && b.straight
  | iter _ _ => false

/-- A bound for every store that occurs in a straight plan. -/
def grow : Plan → Bound
  | set _ c => .input + c.wide (.fixed 0)
  | seq a b => b.grow.after a.grow
  | iter _ _ => .input

theorem le_grow (p : Plan) (n : ℕ) : n ≤ p.grow.eval n := by
  induction p generalizing n with
  | set r c => exact Nat.le_add_right _ _
  | seq a b iha ihb => exact (iha n).trans (ihb _)
  | iter _ _ _ => exact le_rfl

theorem Safe.mono {m l : ℕ} (le : m ≤ l) {p : Plan} {M : Store} (h : p.Safe m M) : p.Safe l M := by
  induction p generalizing M with
  | set r c => exact Fits.mono h le
  | seq a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | iter n b ihb => exact ⟨h.1.mono le, fun i hi => ihb (h.2 i hi)⟩

theorem safe_straight {n : ℕ} {p : Plan} {M : Store} (s : p.straight = true) (f : p.fine = true) (h : Fits n M) :
    p.Safe (p.grow.eval n) M ∧ Fits (p.grow.eval n) (p.run M) := by
  induction p generalizing n M with
  | set r c =>
    obtain ⟨a, b⟩ := c.bound h f (q := .fixed 0) (s := []) fun x h => absurd h List.not_mem_nil
    refine ⟨h.mono (Nat.le_add_right _ _), (h.mono (Nat.le_add_right _ _)).set (a.trans (Nat.le_add_left _ _)) fun x hx =>
      pow_lt (b x hx) (Nat.le_add_left _ _)⟩
  | seq a b iha ihb =>
    simp only [straight, fine, Bool.and_eq_true] at s f
    obtain ⟨a1, a2⟩ := iha s.1 f.1 h
    obtain ⟨b1, b2⟩ := ihb s.2 f.2 a2
    exact ⟨⟨a1.mono (le_grow b _), b1⟩, b2⟩
  | iter n b _ => simp [straight] at s

end Plan
end MRCN.Num
