import MRCN.NumberLanguage
import MRCN.NumberOps
import MRCN.StackDecode

/-! # Every numerical program is a polynomial-time stack machine

`Exp.code` translates an expression to a structured stack program with one
fixed set of registers. `Exp.runs` is the general theorem: a fine program
pushes its value within `Exp.time` operations on numbers of `Exp.wide` bits.
Registers D, N, H, I, J, K and U hold the store, E the bound variables,
R intermediate values, S loop limits and O the output in reverse. -/
set_option autoImplicit false
namespace MRCN.Num
open Finset Charge Machines Machines.Prog Machines.Wire Machines.Wire.Reg

/-- The register of a list. -/
def loc : Slot → Reg := ![D, N, H, I, J, K, U]

theorem loc_inj : Function.Injective loc := by decide
theorem loc_ne (r : Slot) : loc r ≠ Reg.F ∧ loc r ≠ Reg.C ∧ loc r ≠ Reg.P ∧ loc r ≠ Reg.Q ∧ loc r ≠ Reg.A ∧ loc r ≠ Reg.B ∧ loc r ≠ Reg.R ∧
    loc r ≠ Reg.S ∧ loc r ≠ Reg.X ∧ loc r ≠ Reg.Y ∧ loc r ≠ Reg.Z ∧ loc r ≠ Reg.E ∧ loc r ≠ Reg.O := by
  revert r; decide

/-- Registers that hold the store, the variables and an empty spare list. -/
structure Holds (v : Regs Reg) (M : Store) (s : List ℕ) : Prop where
  store : ∀ r, v (loc r) = M r
  env : v E = s
  spare : v Y = []

namespace Exp

def code : Exp → Machine Unit
  | num c => lit R c
  | var i => pick E Z R i
  | len r => Machines.size (loc r) Y R
  | get r i => i.code ;; fetch (loc r) Y C R X ;; drop R ;; mv X R
  | add a b => a.code ;; b.code ;; mv R P ;; gain R P X ;; drop P
  | mul a b => a.code ;; b.code ;; mv R A ;; Machines.mul R A B P Reg.Q X ;; drop R ;; drop A ;; mv B R
  | sub a b => a.code ;; b.code ;; mv R A ;; monus R A B ;; drop R ;; drop A ;; mv B R
  | half a => a.code ;; (Machines.half R).bind fun _ => ret ()
  | less a b x y => a.code ;; b.code ;; x.code ;; y.code ;; mv R A ;; mv R B ;; mv R P ;; (cmp R P).bind fun o =>
      drop R ;; drop P ;; if o = .lt then drop A ;; mv B R else drop B ;; mv A R
  | sum n b => n.code ;; mv R S ;; zero R ;; zero E ;;
      upto E S (fun _ : Unit => b.code ;; mv R P ;; gain R P X ;; drop P ;; incr E) () ;; drop E ;; drop S

/-- Number of operations, for numbers of w bits. -/
def time : Exp → Bound
  | num c => .fixed (c+1)
  | var i => .fixed (3*i+2)
  | len _ => .fixed 7*.input + .fixed 5
  | get _ i => i.time + (.fixed 10*.input + .fixed 10)
  | add a b => a.time + b.time + .fixed 5
  | mul a b => a.time + b.time + (.fixed 7*.input + .fixed 11)
  | sub a b => a.time + b.time + .fixed 6
  | half a => a.time + 1
  | less a b x y => a.time + b.time + (x.time + y.time) + .fixed 8
  | sum n b => n.time + ((b.time + .fixed 8)*.input + .fixed 7)

/-- The general theorem for expressions. -/
theorem runs {n w : ℕ} {M : Store} (hM : Fits n M) (nw : n ≤ w) (e : Exp) : ∀ {q : Bound} {s : List ℕ} {v : Regs Reg},
    e.fine = true → Env q n s → (e.wide q).eval n ≤ w → Holds v M s →
    Does w e.code v () (Function.update v R (e.val M s :: v R)) (e.time.eval w) := by
  have fitw := hM.mono nw
  have up {x B : ℕ} (h : x ≤ B) : x < 2^B := h.trans_lt Nat.lt_two_pow_self
  induction e with
  | num c => intro q s v _ _ hw _; exact lit_does R (up hw)
  | var i =>
    intro q s v _ hs hq hv
    have := pick_does (w := w) (v := v) (e := E) (t := Z) (o := R) (by decide) (by decide) (by decide) i
      (by rw [hv.env]; exact fun x hx => up ((hs x hx).trans hq))
    rwa [hv.env] at this
  | len r =>
    intro q s v _ _ _ hv
    have := size_does (w := w) (v := v) (a := loc r) (y := Y) (o := R) (by have := loc_ne r; tauto) (by have := loc_ne r; tauto) (by decide) hv.spare
      (by rw [hv.store]; exact (fitw r).2) (by rw [hv.store]; exact up (fitw r).1)
    rw [hv.store] at this
    exact this.to rfl rfl (by have := (fitw r).1; simp only [time, Bd.add, Bd.mul, Bd.fixed, Bd.input]; omega)
  | get r i ih =>
    intro q s v f hs hw hv
    simp only [wide, Bd.add, Bd.input] at hw
    have b := (i.bound hM f hs).1
    have g := ih f hs (by omega) hv
    have ne := loc_ne r
    have l := (fitw r).1
    have k := fetch_does (w := w) (v := Function.update v R (i.val M s :: v R)) (a := loc r) (y := Y) (c := C) (i := R) (x := X)
      (by simp; tauto) (by simp [hv.spare]) (by simp only [ne_eq, ne, not_false_eq_true, Function.update_of_ne, hv.store]; exact (fitw r).2)
      (by simp only [ne_eq, ne, not_false_eq_true, Function.update_of_ne, hv.store]; exact up l) (j := i.val M s) (t := v R) (by simp) (pow_lt b (by omega))
    simp only [ne_eq, ne, not_false_eq_true, Function.update_of_ne, hv.store] at k
    refine (g.andThen (k.andThen ((drop_does (a := R) (x := i.val M s) (l := v R) (by simp) (pow_lt b (by omega))).andThen
      (mv_does (a := X) (b := R) (by decide) (x := (M r).getD (i.val M s) 0) (l := v X) (by simp) (getD_lt (fitw r).2 (by positivity) _))))).to rfl ?_
      (by simp only [time, Bd.add, Bd.mul, Bd.fixed, Bd.input]; omega)
    simp only [val]
    funext k; cases k <;> simp
  | add a b iha ihb =>
    intro q s v f hs hw hv
    simp only [fine, Bool.and_eq_true] at f
    simp only [wide, Bd.add, Bd.one] at hw
    have a1 := pow_lt (b := w-1) (a.bound hM f.1 hs).1 (by omega)
    have b1 := pow_lt (b := w-1) (b.bound hM f.2 hs).1 (by omega)
    have ew : 2^w = 2*2^(w-1) := by rw [← pow_succ']; congr 1; omega
    refine ((iha f.1 hs (by omega) hv).andThen ((ihb f.2 hs (by omega) ⟨fun r => by simp [loc_ne r, hv.store], by simp [hv.env], by simp [hv.spare]⟩).andThen
      ((mv_does (a := R) (b := P) (by decide) (x := b.val M s) (l := a.val M s :: v R) (by simp) (by omega)).andThen
      ((gain_does (a := R) (b := P) (c := X) (by decide) (by decide) (x := a.val M s) (y := b.val M s) (l := v R) (k := v P) (by simp) (by simp) (by omega)).andThen
      (drop_does (a := P) (x := b.val M s) (l := v P) (by simp) (by omega)))))).to rfl ?_
      (by simp only [time, Bd.add, Bd.fixed]; omega)
    simp only [val]
    funext k; cases k <;> simp
  | mul a b iha ihb =>
    intro q s v f hs hw hv
    simp only [fine, Bool.and_eq_true] at f
    simp only [wide, Bd.add, Bd.mul, Bd.one] at hw
    have a0 := (a.bound hM f.1 hs).1
    have b0 := (b.bound hM f.2 hs).1
    have ab : a.val M s * b.val M s < 2^(w-1) := by
      refine pow_lt (a := (a.wide q).eval n + (b.wide q).eval n) ?_ (by omega)
      rw [pow_add]; exact Nat.mul_lt_mul'' a0 b0
    have a1 := pow_lt (b := w) a0 (by omega)
    have b1 := pow_lt (b := w) b0 (by omega)
    have ew : 2^w = 2*2^(w-1) := by rw [← pow_succ']; congr 1; omega
    refine ((iha f.1 hs (by omega) hv).andThen ((ihb f.2 hs (by omega) ⟨fun r => by simp [loc_ne r, hv.store], by simp [hv.env], by simp [hv.spare]⟩).andThen
      ((mv_does (a := R) (b := A) (by decide) (x := b.val M s) (l := a.val M s :: v R) (by simp) b1).andThen
      ((mul_does (a := R) (b := A) (c := B) (p := P) (q := Reg.Q) (t := X) (by decide) (by decide) (by decide) (x := a.val M s) (y := b.val M s)
        (l := v R) (k := v A) (by simp) (by simp) a1 b1 (by omega)).andThen
      ((drop_does (a := R) (x := a.val M s) (l := v R) (by simp) a1).andThen
      ((drop_does (a := A) (x := b.val M s) (l := v A) (by simp) b1).andThen
      (mv_does (a := B) (b := R) (by decide) (x := a.val M s * b.val M s) (l := v B) (by simp) (by omega)))))))).to rfl ?_
      (by simp only [time, Bd.add, Bd.mul, Bd.fixed, Bd.input]; omega)
    simp only [val]
    funext k; cases k <;> simp
  | sub a b iha ihb =>
    intro q s v f hs hw hv
    simp only [fine, Bool.and_eq_true] at f
    simp only [wide, Bd.add] at hw
    have a1 := pow_lt (b := w) (a.bound hM f.1 hs).1 (by omega)
    have b1 := pow_lt (b := w) (b.bound hM f.2 hs).1 (by omega)
    refine ((iha f.1 hs (by omega) hv).andThen ((ihb f.2 hs (by omega) ⟨fun r => by simp [loc_ne r, hv.store], by simp [hv.env], by simp [hv.spare]⟩).andThen
      ((mv_does (a := R) (b := A) (by decide) (x := b.val M s) (l := a.val M s :: v R) (by simp) b1).andThen
      ((monus_does (a := R) (b := A) B (by decide) (x := a.val M s) (y := b.val M s)
        (l := v R) (k := v A) (by simp) (by simp) a1 b1).andThen
      ((drop_does (a := R) (x := a.val M s) (l := v R) (by simp) a1).andThen
      ((drop_does (a := A) (x := b.val M s) (l := v A) (by simp) b1).andThen
      (mv_does (a := B) (b := R) (by decide) (x := a.val M s - b.val M s) (l := v B) (by simp) (by omega)))))))).to rfl ?_
      (by simp only [time, Bd.add, Bd.fixed]; omega)
    simp only [val]
    funext k; cases k <;> simp
  | half a iha =>
    intro q s v f hs hw hv
    refine ((iha f hs hw hv).andThen ((half_does (a := R) (x := a.val M s) (l := v R) (by simp)).bind (q := fun _ => ret ()) (Does.ret _ _))).to rfl ?_ le_rfl
    simp only [val]
    funext k; cases k <;> simp
  | less a b x y iha ihb ihx ihy =>
    intro q s v f hs hw hv
    simp only [fine, Bool.and_eq_true] at f
    simp only [wide, Bd.add] at hw
    have a1 := pow_lt (b := w) (a.bound hM f.1.1.1 hs).1 (by omega)
    have b1 := pow_lt (b := w) (b.bound hM f.1.1.2 hs).1 (by omega)
    have x1 := pow_lt (b := w) (x.bound hM f.1.2 hs).1 (by omega)
    have y1 := pow_lt (b := w) (y.bound hM f.2 hs).1 (by omega)
    have h1 := iha f.1.1.1 hs (by omega) hv
    have h2 := ihb (v := Function.update v R (a.val M s :: v R)) f.1.1.2 hs (by omega)
      ⟨fun r => by simp [loc_ne r, hv.store], by simp [hv.env], by simp [hv.spare]⟩
    have h3 := ihx (v := Function.update v R (b.val M s :: a.val M s :: v R)) f.1.2 hs (by omega)
      ⟨fun r => by simp [loc_ne r, hv.store], by simp [hv.env], by simp [hv.spare]⟩
    have h4 := ihy (v := Function.update v R (x.val M s :: b.val M s :: a.val M s :: v R)) f.2 hs (by omega)
      ⟨fun r => by simp [loc_ne r, hv.store], by simp [hv.env], by simp [hv.spare]⟩
    simp only [Function.update_self, Function.update_idem] at h2 h3 h4
    let u := Function.update (Function.update (Function.update (Function.update v R (a.val M s :: v R)) A (y.val M s :: v A)) B (x.val M s :: v B)) P (b.val M s :: v P)
    have h5 : Does w (mv R A) (Function.update v R (y.val M s :: x.val M s :: b.val M s :: a.val M s :: v R)) () _ 1 :=
      mv_does (by decide) (x := y.val M s) (l := x.val M s :: b.val M s :: a.val M s :: v R) (by simp) y1
    have h6 := mv_does (w := w) (a := R) (b := B) (v := Function.update (Function.update v R (x.val M s :: b.val M s :: a.val M s :: v R)) A (y.val M s :: v A))
      (by decide) (x := x.val M s) (l := b.val M s :: a.val M s :: v R) (by simp) x1
    have h7 := mv_does (w := w) (a := R) (b := P) (v := Function.update (Function.update (Function.update v R (b.val M s :: a.val M s :: v R)) A (y.val M s :: v A)) B (x.val M s :: v B))
      (by decide) (x := b.val M s) (l := a.val M s :: v R) (by simp) b1
    have h8 := cmp_does (w := w) (v := u) (a := R) (b := P) (by decide) (x := a.val M s) (y := b.val M s) (l := v R) (k := v P) (by simp [u]) (by simp [u]) a1 b1
    have h9 := drop_does (w := w) (v := u) (a := R) (x := a.val M s) (l := v R) (by simp [u]) a1
    have h10 := drop_does (w := w) (v := Function.update u R (v R)) (a := P) (x := b.val M s) (l := v P) (by simp [u]) b1
    let z := Function.update (Function.update (Function.update v A (y.val M s :: v A)) B (x.val M s :: v B)) R (v R)
    have h11 : Does w (if compare (a.val M s) (b.val M s) = .lt then drop A ;; mv B R else drop B ;; mv A R) z ()
        (Function.update v R ((less a b x y).val M s :: v R)) 2 := by
      by_cases lt : a.val M s < b.val M s
      · rw [if_pos (compare_lt_iff_lt.mpr lt)]
        refine ((drop_does (a := A) (x := y.val M s) (l := v A) (by simp [z]) y1).andThen
          (mv_does (a := B) (b := R) (by decide) (x := x.val M s) (l := v B) (by simp [z]) x1)).to rfl ?_ le_rfl
        funext k; cases k <;> simp [val, lt, z]
      · rw [if_neg fun e => lt (compare_lt_iff_lt.mp e)]
        refine ((drop_does (a := B) (x := x.val M s) (l := v B) (by simp [z]) x1).andThen
          (mv_does (a := A) (b := R) (by decide) (x := y.val M s) (l := v A) (by simp [z]) y1)).to rfl ?_ le_rfl
        funext k; cases k <;> simp [val, lt, z]
    refine (h1.andThen (h2.andThen (h3.andThen (h4.andThen (h5.andThen ((h6.from ?_).andThen ((h7.from ?_).andThen
      (Does.bind (h8.from ?_) (h9.andThen (h10.andThen (h11.from ?_)))))))))) ).to rfl rfl
      (by simp only [time, Bd.add, Bd.fixed]; omega)
    all_goals funext k; cases k <;> simp [u, z]
  | sum m b ihm ihb =>
    intro q s v f hs hw hv
    simp only [fine, Bool.and_eq_true] at f
    simp only [wide, Bd.add, Bd.mul, Bd.one] at hw
    obtain ⟨m1, m2⟩ := m.bound hM f.1.2 hs
    have mb := m2 f.1.1
    obtain ⟨N, hN⟩ : ∃ N, N = m.val M s := ⟨_, rfl⟩
    have h1 := ihm f.1.2 hs (by omega) hv
    rw [← hN] at m1 mb h1
    have env (i : ℕ) (hi : i ≤ N) : Env (q + m.wide q) n (i :: s) := hs.cons (hi.trans mb)
    have total (i : ℕ) (hi : i ≤ N) : ∑ j ∈ range i, b.val M (j :: s) < 2^w :=
      sum_lt (hi.trans_lt m1) (fun j hj => (b.bound hM f.2 (env j (by omega))).1) (by omega)
    have h2 := upto_does (w := w) (C := E) (N := S) (by decide) (m := N) (up (by omega))
      (body := fun _ : Unit => b.code ;; mv R P ;; gain R P X ;; drop P ;; incr E) (fun _ => ())
      (fun i => Function.update (Function.update (Function.update v R ((∑ j ∈ range i, b.val M (j :: s)) :: v R)) E (i :: s)) S (N :: v S))
      (b.time.eval w + 6) (fun i => ⟨s, by simp⟩) (fun i => ⟨v S, by simp⟩) (fun i hi => by
        have t := total (i+1) hi
        rw [sum_range_succ] at t
        have g := ihb (v := Function.update (Function.update (Function.update v R ((∑ j ∈ range i, b.val M (j :: s)) :: v R)) E (i :: s)) S (N :: v S))
          f.2 (env i hi.le) (by omega) ⟨fun r => by simp [loc_ne r, hv.store], by simp, by simp [hv.spare]⟩
        refine (g.andThen ((mv_does (a := R) (b := P) (by decide) (x := b.val M (i :: s)) (l := (∑ j ∈ range i, b.val M (j :: s)) :: v R) (by simp) (by omega)).andThen
          ((gain_does (a := R) (b := P) (c := X) (by decide) (by decide) (x := ∑ j ∈ range i, b.val M (j :: s)) (y := b.val M (i :: s)) (l := v R) (k := v P)
            (by simp) (by simp) t).andThen
          ((drop_does (a := P) (x := b.val M (i :: s)) (l := v P) (by simp) (by omega)).andThen
          (incr_does (a := E) (x := i) (l := s) (by simp) (up (by omega))))))).to rfl ?_ le_rfl
        beta_reduce
        rw [sum_range_succ]
        funext k; cases k <;> simp)
    refine (h1.andThen ((mv_does (a := R) (b := S) (by decide) (x := N) (l := v R) (by simp) (up (by omega))).andThen
      ((zero_does R _).andThen ((zero_does E _).andThen ((h2.from ?_).andThen
      ((drop_does (a := E) (x := N) (l := s) (by simp) (up (by omega))).andThen
      (drop_does (a := S) (x := N) (l := v S) (by simp) (up (by omega))))))))).to rfl ?_ ?_
    · funext k; cases k <;> simp [hv.env]
    · simp only [val, ← hN]
      funext k; cases k <;> simp [hv.env]
    · have : (b.time.eval w + 6 + 2)*N ≤ (b.time.eval w + 8)*w := Nat.mul_le_mul_left _ (by omega)
      simp only [time, Bd.add, Bd.mul, Bd.fixed, Bd.input]; omega

end Exp

namespace Emit

def code : Emit → Machine Unit
  | nil => ret ()
  | one e => e.code ;; mv R O
  | app a b => a.code ;; b.code
  | each n b => n.code ;; mv R S ;; zero E ;; upto E S (fun _ : Unit => b.code ;; incr E) () ;; drop E ;; drop S

def time : Emit → Bound
  | nil => .fixed 0
  | one e => e.time + 1
  | app a b => a.time + b.time
  | each n b => n.time + ((b.time + .fixed 3)*.input + .fixed 6)

/-- The general theorem for programs that list numbers. -/
theorem runs {n w : ℕ} {M : Store} (hM : Fits n M) (nw : n ≤ w) (e : Emit) : ∀ {q : Bound} {s : List ℕ} {v : Regs Reg},
    e.fine = true → Env q n s → (e.wide q).eval n ≤ w → Holds v M s →
    Does w e.code v () (Function.update v O ((e.out M s).reverse ++ v O)) (e.time.eval w) := by
  have up {x B : ℕ} (h : x ≤ B) : x < 2^B := h.trans_lt Nat.lt_two_pow_self
  induction e with
  | nil => intro q s v _ _ _ _; exact (Does.ret _ _).to rfl (by simp [out]) le_rfl
  | one e =>
    intro q s v f hs hw hv
    simp only [wide, Bd.add, Bd.one] at hw
    refine ((e.runs hM nw f hs (by omega) hv).andThen (mv_does (a := R) (b := O) (by decide) (x := e.val M s) (l := v R) (by simp)
      (pow_lt (e.bound hM f hs).1 (by omega)))).to rfl ?_ le_rfl
    funext k; cases k <;> simp [out]
  | app a b iha ihb =>
    intro q s v f hs hw hv
    simp only [fine, Bool.and_eq_true] at f
    simp only [wide, Bd.add] at hw
    refine ((iha f.1 hs (by omega) hv).andThen (ihb f.2 hs (by omega)
      ⟨fun r => by simp [loc_ne r, hv.store], by simp [hv.env], by simp [hv.spare]⟩)).to rfl ?_ le_rfl
    simp [out]
  | each m b ihb =>
    intro q s v f hs hw hv
    simp only [fine, Bool.and_eq_true] at f
    simp only [wide, Bd.add, Bd.mul, Bd.one] at hw
    obtain ⟨m1, m2⟩ := m.bound hM f.1.2 hs
    have mb := m2 f.1.1
    obtain ⟨N, hN⟩ : ∃ N, N = m.val M s := ⟨_, rfl⟩
    have h1 := m.runs hM nw f.1.2 hs (by omega) hv
    rw [← hN] at m1 mb h1
    have env (i : ℕ) (hi : i ≤ N) : Env (q + m.wide q) n (i :: s) := hs.cons (hi.trans mb)
    have h2 := upto_does (w := w) (C := E) (N := S) (by decide) (m := N) (up (by omega))
      (body := fun _ : Unit => b.code ;; incr E) (fun _ => ())
      (fun i => Function.update (Function.update (Function.update v O (((List.range i).flatMap fun j => b.out M (j :: s)).reverse ++ v O)) E (i :: s)) S (N :: v S))
      (b.time.eval w + 1) (fun i => ⟨s, by simp⟩) (fun i => ⟨v S, by simp⟩) (fun i hi => by
        have g := ihb (v := Function.update (Function.update (Function.update v O (((List.range i).flatMap fun j => b.out M (j :: s)).reverse ++ v O)) E (i :: s)) S (N :: v S))
          f.2 (env i hi.le) (by omega) ⟨fun r => by simp [loc_ne r, hv.store], by simp, by simp [hv.spare]⟩
        refine (g.andThen (incr_does (a := E) (x := i) (l := s) (by simp) (up (by omega)))).to rfl ?_ le_rfl
        funext k; cases k <;> simp [List.range_succ])
    refine (h1.andThen ((mv_does (a := R) (b := S) (by decide) (x := N) (l := v R) (by simp) (up (by omega))).andThen
      ((zero_does E _).andThen ((h2.from ?_).andThen
      ((drop_does (a := E) (x := N) (l := s) (by simp) (up (by omega))).andThen
      (drop_does (a := S) (x := N) (l := v S) (by simp) (up (by omega)))))))).to rfl ?_ ?_
    · funext k; cases k <;> simp [hv.env]
    · simp only [out, ← hN]
      funext k; cases k <;> simp [hv.env]
    · have : (b.time.eval w + 1 + 2)*N ≤ (b.time.eval w + 3)*w := Nat.mul_le_mul_left _ (by omega)
      simp only [time, Bd.add, Bd.mul, Bd.fixed, Bd.input]; omega

end Emit
end MRCN.Num
