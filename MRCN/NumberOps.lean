import MRCN.StackArith

/-! # Register operations for the numerical language

Truncated subtraction, reading the i-th bound variable, the length of a list
register and one entry of a list register. A list is walked through a spare
register and put back. -/
set_option autoImplicit false
namespace MRCN.Machines
open Prog Incidence.Wiring

section
variable {G : Type} [DecidableEq G] {w : ℕ} {v : Regs G}

/-- Start from an equal state. -/
theorem Does.from {R : Type} {p : Prog (Work G) Cell R} {r : R} {u v' : Regs G} {n : ℕ} (h : Does w p v r v' n)
    (e : v = u) : Does w p u r v' n := e ▸ h

/-! ## Subtraction -/

def subF (c x y : Bool) : Bool × Bool := ((!x && (y || c)) || (x && y && c), (x ^^ y) ^^ c)

theorem pn_lt (f : List Bool) : payloadNat f < 2^f.length := by
  induction f with
  | nil => simp [show payloadNat [] = 0 from rfl]
  | cons b f ih => rw [pn_cons, List.length_cons, pow_succ]; cases b <;> simp <;> omega

theorem subF_value (c : Bool) (as bs : List Bool) :
    payloadNat (zipW subF c as bs).2 + payloadNat bs + c.toNat =
      payloadNat as + 2^(zipW subF c as bs).2.length * (zipW subF c as bs).1.toNat := by
  fun_induction zipW subF c as bs with
  | case1 c => cases c <;> rfl
  | case2 c x as q ih =>
    simp only [q, pn_cons, List.length_cons, pow_succ, show payloadNat [] = 0 from rfl] at ih ⊢
    rw [show ∀ a b : ℕ, a*2*b = 2*(a*b) by intros; ring]
    cases x <;> cases c <;> simp [subF] at ih ⊢ <;> omega
  | case3 c x as q ih =>
    simp only [q, pn_cons, List.length_cons, pow_succ, show payloadNat [] = 0 from rfl] at ih ⊢
    rw [show ∀ a b : ℕ, a*2*b = 2*(a*b) by intros; ring]
    cases x <;> cases c <;> simp [subF] at ih ⊢ <;> omega
  | case4 c x as y bs q ih =>
    simp only [q, pn_cons, List.length_cons, pow_succ] at ih ⊢
    rw [show ∀ a b : ℕ, a*2*b = 2*(a*b) by intros; ring]
    cases x <;> cases y <;> cases c <;> simp [subF] at ih ⊢ <;> omega

theorem subF_exact {x y : ℕ} (h : y ≤ x) :
    payloadNat ((zipW subF false x.bits y.bits).2 ++ [false]) = x - y := by
  have e := subF_value false x.bits y.bits
  have l := pn_lt (zipW subF false x.bits y.bits).2
  rw [payloadNat_bits, payloadNat_bits] at e
  rw [pn_append, show payloadNat [false] = 0 from rfl, Nat.mul_zero, Nat.add_zero]
  cases b : (zipW subF false x.bits y.bits).1 <;> simp [b] at e <;> omega

/-- Push x - y on c when y is at most x. -/
def minus (a b c : G) : Prog (Work G) Cell Unit :=
  (scan subF (fun _ => false) a b false).bind fun _ => strip (.inr 2) ;; write 2 c

theorem minus_does {a b : G} (c : G) (h : a ≠ b) {x y : ℕ} {l k : List ℕ} (ea : v a = x :: l) (eb : v b = y :: k)
    (hx : x < 2^w) (hy : y < 2^w) (le : y ≤ x) :
    Does w (minus a b c) v () (Function.update v c ((x - y) :: v c)) 1 := by
  have r := scan_runs subF (fun _ => false) h false ea eb hx hy
  have st := strip_runs (t := (.inr 2 : Work G)) _ _ (Function.update_self _ _ (enc v)
    |>.trans (rfl : ((false :: (zipW subF false x.bits y.bits).2.reverse).map some) = _))
  have hb := strip_bits (false :: (zipW subF false x.bits y.bits).2.reverse)
  rw [List.reverse_cons, List.reverse_reverse, subF_exact le] at hb
  have hr := congrArg List.reverse hb
  rw [List.reverse_reverse] at hr
  rw [hr] at st
  have q := r.bind (q := fun _ => strip (.inr 2) ;; write 2 c)
    (st.andThen (write_runs 2 c (x-y).bits _ (by simp)))
  have := bits_le hx
  have := bits_le hy
  have : (x-y).bits.length ≤ w := bits_le (by omega)
  refine Does.of q ?_ (by simp [zipW_length]; omega)
  rw [← enc_set]
  funext k; rcases k with k | i
  · by_cases h1 : k = c
    · subst h1; simp [row]
    · simp [h1]
  · rcases eq_or_ne i 2 with rfl | h1 <;> simp [*]

/-- Push the truncated difference on c. -/
def monus (a b c : G) : Prog (Work G) Cell Unit := (cmp a b).bind fun o => if o = .lt then zero c else minus a b c

theorem monus_does {a b : G} (c : G) (h : a ≠ b) {x y : ℕ} {l k : List ℕ} (ea : v a = x :: l) (eb : v b = y :: k)
    (hx : x < 2^w) (hy : y < 2^w) : Does w (monus a b c) v () (Function.update v c ((x - y) :: v c)) 2 := by
  have q := cmp_does h ea eb hx hy
  by_cases lt : x < y
  · rw [compare_lt_iff_lt.mpr lt] at q
    exact (q.bind (q := fun o => if o = .lt then zero c else minus a b c) (zero_does c v)).to rfl
      (show _ = Function.update v c ((x - y) :: v c) by rw [Nat.sub_eq_zero_of_le lt.le]) le_rfl
  · have ne : compare x y ≠ .lt := fun e => lt (compare_lt_iff_lt.mp e)
    refine q.bind (q := fun o => if o = .lt then zero c else minus a b c) (n := 1) (m := 1) ?_
    beta_reduce
    rw [if_neg ne]
    exact minus_does c h ea eb hx hy (not_lt.mp lt)

/-! ## Constants and variables -/

/-- Push a constant. -/
def lit (a : G) (c : ℕ) : Prog (Work G) Cell Unit := zero a ;; bump a c

theorem lit_does (a : G) {c : ℕ} (h : c < 2^w) : Does w (lit a c) v () (Function.update v a (c :: v a)) (c+1) := by
  refine ((zero_does a v).andThen (bump_does (x := 0) (l := v a) c (by simp) (by omega))).to rfl ?_ (by omega)
  simp

/-- Copy entry i of register e to o, or zero if there is none. -/
def pick (e t o : G) : ℕ → Prog (Work G) Cell Unit
  | 0 => (more e).bind fun b => if b then dup e o else zero o
  | i+1 => (more e).bind fun b => if b then mv e t ;; pick e t o i ;; mv t e else zero o

theorem pick_does {e t o : G} (et : e ≠ t) (eo : e ≠ o) (tO : t ≠ o) (i : ℕ) (h : ∀ x ∈ v e, x < 2^w) :
    Does w (pick e t o i) v () (Function.update v o ((v e).getD i 0 :: v o)) (3*i+2) := by
  induction i generalizing v with
  | zero =>
    have m := more_does (w := w) e v
    cases c : v e with
    | nil =>
      rw [c] at m
      exact (Does.bind m (zero_does o v)).to rfl (by simp) le_rfl
    | cons x l =>
      rw [c] at m
      exact (Does.bind m (dup_does eo c (h x (by simp [c])))).to rfl (by simp) le_rfl
  | succ i ih =>
    have m := more_does (w := w) e v
    cases c : v e with
    | nil =>
      rw [c] at m
      exact (Does.bind m (zero_does o v)).to rfl (by simp) (by omega)
    | cons x l =>
      rw [c] at m
      have hx := h x (by simp [c])
      have q := ih (v := Function.update (Function.update v e l) t (x :: v t))
        (by simp only [ne_eq, et, not_false_eq_true, Function.update_of_ne, Function.update_self]
            exact fun y hy => h y (by simp [c, hy]))
      refine (Does.bind m ((mv_does et c hx).andThen (q.andThen
        (mv_does et.symm (x := x) (l := v t) (by simp [tO]) hx)))).to rfl ?_ (by omega)
      funext k
      by_cases h1 : k = o
      · subst h1; simp [eo.symm, tO.symm, et]
      · by_cases h2 : k = e
        · subst h2; simp [eo, et, c]
        · by_cases h3 : k = t
          · subst h3; simp [h1, h2]
          · simp [h1, h2, h3]

/-! ## Lists -/

/-- Push the length of register a on o. -/
def size (a y o : G) : Prog (Work G) Cell Unit := zero o ;; each a (fun _ => mv a y ;; incr o) () ;; flip y a

theorem size_does {a y o : G} (ay : a ≠ y) (ao : a ≠ o) (yo : y ≠ o) (hy : v y = []) (h : ∀ x ∈ v a, x < 2^w)
    (hl : (v a).length < 2^w) :
    Does w (size a y o) v () (Function.update v o ((v a).length :: v o)) (7*(v a).length + 5) := by
  generalize e : v a = l at h hl ⊢
  have q := each_does (w := w) (P := a) (body := fun _ : Unit => mv a y ;; incr o) (l := l) (fun _ => ())
    (fun d r => Function.update (Function.update (Function.update v a r) y d.reverse) o (d.length :: v o)) 2
    (fun d r => by simp [ay, ao]) (fun d x r e' => by
      have hd : d.length + 1 < 2^w := by rw [e'] at hl; simp at hl; omega
      refine ((mv_does ay (x := x) (l := r) (by simp [ay, ao]) (h x (by simp [e']))).andThen
        (incr_does (a := o) (x := d.length) (l := v o) (by simp [yo.symm, ao.symm]) (by omega))).to rfl ?_ le_rfl
      stk)
  have f := flip_does (w := w) (v := Function.update (Function.update (Function.update v a []) y l.reverse) o (l.length :: v o))
    ay.symm l.reverse (by simp [yo]) (by simpa using h)
  refine ((zero_does o v).andThen ((q.from (by stk)).andThen f)).to rfl ?_ (by simp; omega)
  stk

/-- Compare two states that differ in at most four registers. -/
local macro "four" a:ident y:ident c:ident x:ident : tactic => `(tactic| (
  funext k
  by_cases k1 : k = $x
  · subst k1; simp [*]
  by_cases k2 : k = $c
  · subst k2; simp [*]
  by_cases k3 : k = $y
  · subst k3; simp [*]
  by_cases k4 : k = $a
  · subst k4; simp [*]
  simp [k1, k2, k3, k4]))

/-- Push on x the entry of register a at the index on top of i, or zero. -/
def fetch (a y c i x : G) : Prog (Work G) Cell Unit :=
  zero x ;; zero c ;; each a (fun _ => (cmp c i).bind fun o =>
    (if o = .eq then drop x ;; dup a x else ret ()) ;; incr c ;; mv a y) () ;; drop c ;; flip y a

theorem fetch_does {a y c i x : G} (d : [a, y, c, i, x].Nodup) (hy : v y = []) (h : ∀ z ∈ v a, z < 2^w)
    (hl : (v a).length < 2^w) {j : ℕ} {t : List ℕ} (hi : v i = j :: t) (hj : j < 2^w) :
    Does w (fetch a y c i x) v () (Function.update v x ((v a).getD j 0 :: v x)) (10*(v a).length + 8) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at d
  obtain ⟨⟨ay, ac, ai, ax⟩, ⟨yc, yi, yx⟩, ⟨ci, cx⟩, ix⟩ := d
  have ya := Ne.symm ay
  have ca := Ne.symm ac
  have xa := Ne.symm ax
  have cy := Ne.symm yc
  have xy := Ne.symm yx
  have xc := Ne.symm cx
  generalize e : v a = l at h hl ⊢
  have q := each_does (w := w) (P := a) (body := fun _ : Unit => (cmp c i).bind fun o =>
      (if o = .eq then drop x ;; dup a x else ret ()) ;; incr c ;; mv a y) (l := l) (fun _ => ())
    (fun d r => Function.update (Function.update (Function.update (Function.update v a r) y d.reverse) c (d.length :: v c))
      x (d.getD j 0 :: v x)) 5
    (fun d r => by simp [ay, ac, ax]) (fun d z r e' => by
      have hd : d.length + 1 < 2^w := by rw [e'] at hl; simp at hl; omega
      have hz := h z (by simp [e'])
      have old : d.getD j 0 < 2^w := by
        rw [List.getD_eq_getElem?_getD]
        cases g : d[j]? with
        | none => exact Nat.two_pow_pos w
        | some u => exact h u (by rw [e']; exact List.mem_append_left _ (List.mem_of_getElem? g))
      have k := cmp_does (w := w) (a := c) (b := i) ci (x := d.length) (y := j) (l := v c) (k := t)
        (v := Function.update (Function.update (Function.update (Function.update v a (z :: r)) y d.reverse) c (d.length :: v c))
          x (d.getD j 0 :: v x)) (by simp [cx]) (by simp [ix, Ne.symm ci, Ne.symm yi, Ne.symm ai, hi]) (by omega) hj
      by_cases dj : d.length = j
      · rw [compare_eq_iff_eq.mpr dj] at k
        have gd : (d ++ [z]).getD j 0 = z := by subst dj; simp
        refine (Does.bind k (((drop_does (a := x) (x := d.getD j 0) (l := v x) (by simp) old).andThen
          (dup_does ax (x := z) (l := r) (by simp [ay, ac, ax]) hz)).andThen
          ((incr_does (a := c) (x := d.length) (l := v c) (by simp [cx]) (by omega)).andThen
            (mv_does ay (x := z) (l := r) (by simp [ac, ay, ax]) hz)))).to rfl ?_ le_rfl
        beta_reduce
        rw [gd]
        four a y c x
      · have ne : compare d.length j ≠ .eq := fun e => dj (compare_eq_iff_eq.mp e)
        have gd : (d ++ [z]).getD j 0 = d.getD j 0 := by
          simp only [List.getD_eq_getElem?_getD]
          rcases Nat.lt_or_ge j d.length with lt | ge
          · rw [List.getElem?_append_left lt]
          · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none ge]
        refine (Does.bind k (Does.andThen (n := 0) (v' := Function.update (Function.update (Function.update (Function.update v a (z :: r)) y d.reverse) c (d.length :: v c))
          x (d.getD j 0 :: v x)) (by rw [if_neg ne]; exact Does.ret _ _)
          ((incr_does (a := c) (x := d.length) (l := v c) (by simp [cx]) (by omega)).andThen
            (mv_does ay (x := z) (l := r) (by simp [ac, ay, ax]) hz)))).to rfl ?_ (by omega)
        beta_reduce
        rw [gd]
        four a y c x)
  have dc := drop_does (w := w) (a := c) (x := l.length) (l := v c)
    (v := Function.update (Function.update (Function.update (Function.update v a []) y l.reverse) c (l.length :: v c))
      x (l.getD j 0 :: v x)) (by simp [cx]) hl
  have f := flip_does (w := w) (v := Function.update (Function.update (Function.update (Function.update (Function.update v a []) y l.reverse) c (l.length :: v c))
      x (l.getD j 0 :: v x)) c (v c)) (Ne.symm ay) l.reverse (by simp [yc, yx]) (by simpa using h)
  refine ((zero_does x v).andThen ((zero_does c _).andThen ((q.from (by
    simp only [List.getD_nil, List.length_nil, List.reverse_nil]
    four a y c x)).andThen (dc.andThen f)))).to rfl ?_ (by simp; omega)
  four a y c x

end
end MRCN.Machines
