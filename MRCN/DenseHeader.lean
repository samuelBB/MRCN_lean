import MRCN.DenseOutput
import MRCN.StackArith
import MRCN.StackDiagram

/-! The first stage of the dense writer. From the wire count and the number
of swaps it computes the cell count with poles, the number of readers, the
core size, the vertex count and the threshold. The last two are pushed on
the output register. No subtraction is needed. -/
set_option autoImplicit false
namespace MRCN.Machines.Wire.Dense
open Prog Reg

/-- Registers of the writer. The unnamed ones are empty. -/
structure Desk where
  n : ℕ
  a : ℕ
  u : List ℕ := []
  r : List ℕ := []
  h : List ℕ := []
  i : List ℕ := []
  j : List ℕ := []
  k : List ℕ := []
  x : List ℕ := []
  z : List ℕ := []
  s : List ℕ := []
  d : List ℕ := []
  b : List ℕ := []
  e : List ℕ := []

def Desk.regs (t : Desk) : Regs Reg
  | N => [t.n]
  | A => [t.a]
  | C => [t.a]
  | U => t.u
  | R => t.r
  | H => t.h
  | I => t.i
  | J => t.j
  | K => t.k
  | X => t.x
  | Z => t.z
  | S => t.s
  | D => t.d
  | B => t.b
  | E => t.e
  | _ => []

/-- Close an equation between an updated desk and a desk. -/
macro "desk" : tactic => `(tactic| (funext k; cases k <;> rfl))

variable {w : ℕ}

def times (a b c : Reg) : Machine Unit := mul a b c P Reg.Q Y

theorem times_does {v : Regs Reg} {a b c : Reg} (d : [c, P, Reg.Q, Y].Nodup) (ha : a ∉ [P, Reg.Q]) (hb : b ∉ [P, Reg.Q])
    {x y : ℕ} {l k : List ℕ} (ea : v a = x :: l) (eb : v b = y :: k)
    (hx : x < 2^w) (hy : y < 2^w) (h : 2*(x*y) < 2^w) :
    Does w (times a b c) v () (Function.update v c (x*y :: v c)) (7*w + 7) := mul_does d ha hb ea eb hx hy h

/-- Values of the header for n wires and a swaps. -/
def poles (n a : ℕ) : ℕ := a + n + 3
def rims (n a : ℕ) : ℕ := n * poles n a
def side (n a : ℕ) : ℕ := 2 * rims n a + 3
def order (n a : ℕ) : ℕ := 2 * (n * side n a) + poles n a
def goal (n a : ℕ) : ℕ :=
  let q := side n a
  let g := q * rims n a + q
  n * (g * g + q * q) + 2 * (2 * (rims n a * g)) + a * (q * q * (2 * poles n a + q * q))

def room (n a : ℕ) : ℕ := 16 * ((n + a + 1) * ((side n a * side n a) * (side n a * side n a)))

theorem poles_count (n : ℕ) : poles n (n.choose 2) = Arrangement.count n + 2 := by
  unfold poles Arrangement.count; omega

theorem side_width (n : ℕ) : side n (n.choose 2) = DenseOut.width n := by
  unfold side rims DenseOut.width; rw [poles_count]

theorem order_vertices (n : ℕ) : order n (n.choose 2) = DenseOut.vertices n := by
  unfold order DenseOut.vertices; rw [poles_count, side_width]; ring

theorem goal_level (n : ℕ) : goal n (n.choose 2) = ETR.level n := by
  have c : (n - 1) * n = 2 * n.choose 2 := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd, Nat.mul_comm]
  have e : (n - 1) * (n * (Arrangement.count n + 2)) = 2 * n.choose 2 * (Arrangement.count n + 2) := by
    rw [← Nat.mul_assoc, c]
  unfold goal ETR.level ETR.levelOf
  rw [e]
  simp only [side, rims, poles_count]
  ring

def frame : Machine Unit := plus A N U ;; bump U 3 ;; times N U R ;; dup R H ;; dbl H ;; bump H 3
def tally : Machine Unit := times N H X ;; dbl X ;; gain X U Y ;; mv X E
def inside : Machine Unit := times H R S ;; gain S H Y ;; times S S X ;; times H H Z ;; gain X Z Y ;; times N X J ;; drop X
def readersPart : Machine Unit := times R S K ;; dbl K ;; dbl K ;; gain J K Y ;; drop K ;; drop S
def across : Machine Unit :=
  dup U K ;; dbl K ;; gain K Z Y ;; times Z K S ;; times A S X ;; gain J X Y ;; drop X ;; drop S ;; drop K ;; drop Z ;; mv J E
def header : Machine Unit := frame ;; tally ;; inside ;; readersPart ;; across

/-- Registers after the header. -/
def ready (n a : ℕ) (b e : List ℕ) : Desk :=
  { n := n, a := a, u := [poles n a], r := [rims n a], h := [side n a], b := b, e := e }

theorem header_does (n a : ℕ) (b : List ℕ) (small : poles n a ≤ side n a) (hw : room n a < 2^w) :
    Does w header { n := n, a := a, b := b : Desk }.regs () (ready n a b [goal n a, order n a]).regs (63*w + 104) := by
  obtain ⟨p, hp⟩ : ∃ p, p = poles n a := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = rims n a := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = side n a := ⟨_, rfl⟩
  have ep : a + n + 3 = p := hp.symm
  have er : n * p = r := by rw [hp, hr]; rfl
  have eq : 2 * r + 3 = q := by rw [hr, hq]; rfl
  obtain ⟨g, hg⟩ : ∃ g, g = q * r + q := ⟨_, rfl⟩
  have eo : order n a = 2 * (n * q) + p := by rw [hq, hp]; rfl
  have el : goal n a = n * (g * g + q * q) + 2 * (2 * (r * g)) + a * (q * q * (2 * p + q * q)) := by rw [hg, hr, hq, hp]; rfl
  have re : ready n a b [goal n a, order n a] = { n := n, a := a, u := [p], r := [r], h := [q], b := b, e := [goal n a, order n a] } := by
    rw [hp, hr, hq]; rfl
  rw [re, eo, el]
  rw [← hp, ← hq] at small
  unfold room at hw
  rw [← hq] at hw
  have q3 : 3 ≤ q := by omega
  have t1 : 3 * q ≤ q * q := Nat.mul_le_mul_right q q3
  obtain ⟨t, ht⟩ : ∃ t, t = q * q := ⟨_, rfl⟩
  rw [← ht] at t1 hw ⊢
  have t2 : 9 * t ≤ t * t := Nat.mul_le_mul_right t (by omega)
  have gt : g ≤ t := by rw [hg, ht, ← Nat.mul_succ]; exact Nat.mul_le_mul_left q (by omega)
  have gg : g * g ≤ t * t := Nat.mul_le_mul gt gt
  have rg : r * g ≤ t * t := Nat.mul_le_mul (by omega) gt
  have nq : n * q ≤ t := by rw [ht]; exact Nat.mul_le_mul_right q (by omega)
  have qr : q * r ≤ t := by rw [ht]; exact Nat.mul_le_mul_left q (by omega)
  have x1 : n * (g * g + t) ≤ 2 * (n * (t * t)) :=
    (Nat.mul_le_mul_left n (show g * g + t ≤ 2 * (t * t) by omega)).trans_eq (Nat.mul_left_comm _ _ _)
  have x2 : t * (2 * p + t) ≤ 2 * (t * t) := by
    calc t * (2 * p + t) ≤ t * (2 * t) := Nat.mul_le_mul_left t (by omega)
      _ = _ := by ring
  have x3 : a * (t * (2 * p + t)) ≤ 2 * (a * (t * t)) := (Nat.mul_le_mul_left a x2).trans_eq (Nat.mul_left_comm _ _ _)
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at hw
  have f1 : Does w frame { n := n, a := a, b := b : Desk }.regs ()
      { n := n, a := a, u := [p], r := [r], h := [q], b := b : Desk }.regs (7*w + 16) := by
    have s1 : Does w (plus A N U) { n := n, a := a, b := b : Desk }.regs () { n := n, a := a, u := [a + n], b := b : Desk }.regs 1 :=
      Does.to (plus_does U (by decide) (x := a) (y := n) (l := []) (k := []) rfl rfl (by omega) (by omega)) rfl (by desk) le_rfl
    have s2 : Does w (bump U 3) { n := n, a := a, u := [a + n], b := b : Desk }.regs () { n := n, a := a, u := [p], b := b : Desk }.regs 3 :=
      Does.to (bump_does 3 (x := a + n) (l := []) rfl (by omega)) rfl (by rw [ep]; desk) le_rfl
    have s3 : Does w (times N U R) { n := n, a := a, u := [p], b := b : Desk }.regs ()
        { n := n, a := a, u := [p], r := [r], b := b : Desk }.regs (7*w + 7) :=
      Does.to (times_does (by decide) (by decide) (by decide) (x := n) (y := p) (l := []) (k := []) rfl rfl (by omega) (by omega) (by omega)) rfl
        (by rw [er]; desk) le_rfl
    have s4 : Does w (dup R H) { n := n, a := a, u := [p], r := [r], b := b : Desk }.regs ()
        { n := n, a := a, u := [p], r := [r], h := [r], b := b : Desk }.regs 1 :=
      Does.to (dup_does (by decide) (x := r) (l := []) rfl (by omega)) rfl (by desk) le_rfl
    have s5 : Does w (dbl H) { n := n, a := a, u := [p], r := [r], h := [r], b := b : Desk }.regs ()
        { n := n, a := a, u := [p], r := [r], h := [2 * r], b := b : Desk }.regs 1 :=
      Does.to (dbl_does (x := r) (l := []) rfl) rfl (by desk) le_rfl
    have s6 : Does w (bump H 3) { n := n, a := a, u := [p], r := [r], h := [2 * r], b := b : Desk }.regs ()
        { n := n, a := a, u := [p], r := [r], h := [q], b := b : Desk }.regs 3 :=
      Does.to (bump_does 3 (x := 2 * r) (l := []) rfl (by omega)) rfl (by rw [eq]; desk) le_rfl
    exact (s1.andThen (s2.andThen (s3.andThen (s4.andThen (s5.andThen s6))))).to rfl rfl (by omega)
  let c : Desk := { n := n, a := a, u := [p], r := [r], h := [q], b := b }
  have f2 : Does w tally c.regs () { c with e := [2 * (n * q) + p] }.regs (7*w + 12) := by
    have s1 : Does w (times N H X) c.regs () { c with x := [n * q] }.regs (7*w + 7) :=
      Does.to (times_does (by decide) (by decide) (by decide) (x := n) (y := q) (l := []) (k := []) rfl rfl (by omega) (by omega) (by omega)) rfl (by desk) le_rfl
    have s2 : Does w (dbl X) { c with x := [n * q] }.regs () { c with x := [2 * (n * q)] }.regs 1 :=
      Does.to (dbl_does (x := n * q) (l := []) rfl) rfl (by desk) le_rfl
    have s3 : Does w (gain X U Y) { c with x := [2 * (n * q)] }.regs () { c with x := [2 * (n * q) + p] }.regs 3 :=
      Does.to (gain_does (by decide) (by decide) (x := 2 * (n * q)) (y := p) (l := []) (k := []) rfl rfl (by omega)) rfl (by desk) le_rfl
    have s4 : Does w (mv X E) { c with x := [2 * (n * q) + p] }.regs () { c with e := [2 * (n * q) + p] }.regs 1 :=
      Does.to (mv_does (by decide) (x := 2 * (n * q) + p) (l := []) rfl (by omega)) rfl (by desk) le_rfl
    exact (s1.andThen (s2.andThen (s3.andThen s4))).to rfl rfl (by omega)
  let c : Desk := { c with e := [2 * (n * q) + p] }
  have f3 : Does w inside c.regs () { c with s := [g], z := [t], j := [n * (g * g + t)] }.regs (28*w + 35) := by
    have s1 : Does w (times H R S) c.regs () { c with s := [q * r] }.regs (7*w + 7) :=
      Does.to (times_does (by decide) (by decide) (by decide) (x := q) (y := r) (l := []) (k := []) rfl rfl (by omega) (by omega) (by omega)) rfl (by desk) le_rfl
    have s2 : Does w (gain S H Y) { c with s := [q * r] }.regs () { c with s := [g] }.regs 3 :=
      Does.to (gain_does (by decide) (by decide) (x := q * r) (y := q) (l := []) (k := []) rfl rfl (by omega)) rfl (by rw [hg]; desk) le_rfl
    have s3 : Does w (times S S X) { c with s := [g] }.regs () { c with s := [g], x := [g * g] }.regs (7*w + 7) :=
      Does.to (times_does (by decide) (by decide) (by decide) (x := g) (y := g) (l := []) (k := []) rfl rfl (by omega) (by omega) (by omega)) rfl (by desk) le_rfl
    have s4 : Does w (times H H Z) { c with s := [g], x := [g * g] }.regs () { c with s := [g], x := [g * g], z := [t] }.regs (7*w + 7) :=
      Does.to (times_does (by decide) (by decide) (by decide) (x := q) (y := q) (l := []) (k := []) rfl rfl (by omega) (by omega) (by omega)) rfl (by rw [ht]; desk) le_rfl
    have s5 : Does w (gain X Z Y) { c with s := [g], x := [g * g], z := [t] }.regs () { c with s := [g], x := [g * g + t], z := [t] }.regs 3 :=
      Does.to (gain_does (by decide) (by decide) (x := g * g) (y := t) (l := []) (k := []) rfl rfl (by omega)) rfl (by desk) le_rfl
    have s6 : Does w (times N X J) { c with s := [g], x := [g * g + t], z := [t] }.regs ()
        { c with s := [g], x := [g * g + t], z := [t], j := [n * (g * g + t)] }.regs (7*w + 7) :=
      Does.to (times_does (by decide) (by decide) (by decide) (x := n) (y := g * g + t) (l := []) (k := []) rfl rfl (by omega) (by omega) (by omega)) rfl (by desk) le_rfl
    have s7 : Does w (drop X) { c with s := [g], x := [g * g + t], z := [t], j := [n * (g * g + t)] }.regs ()
        { c with s := [g], z := [t], j := [n * (g * g + t)] }.regs 1 :=
      Does.to (drop_does (x := g * g + t) (l := []) rfl (by omega)) rfl (by desk) le_rfl
    exact (s1.andThen (s2.andThen (s3.andThen (s4.andThen (s5.andThen (s6.andThen s7)))))).to rfl rfl (by omega)
  let y := n * (g * g + t)
  have f4 : Does w readersPart { c with s := [g], z := [t], j := [y] }.regs () { c with z := [t], j := [y + 2 * (2 * (r * g))] }.regs (7*w + 14) := by
    have s1 : Does w (times R S K) { c with s := [g], z := [t], j := [y] }.regs () { c with s := [g], z := [t], j := [y], k := [r * g] }.regs (7*w + 7) :=
      Does.to (times_does (by decide) (by decide) (by decide) (x := r) (y := g) (l := []) (k := []) rfl rfl (by omega) (by omega) (by omega)) rfl (by desk) le_rfl
    have s2 : Does w (dbl K) { c with s := [g], z := [t], j := [y], k := [r * g] }.regs () { c with s := [g], z := [t], j := [y], k := [2 * (r * g)] }.regs 1 :=
      Does.to (dbl_does (x := r * g) (l := []) rfl) rfl (by desk) le_rfl
    have s3 : Does w (dbl K) { c with s := [g], z := [t], j := [y], k := [2 * (r * g)] }.regs () { c with s := [g], z := [t], j := [y], k := [2 * (2 * (r * g))] }.regs 1 :=
      Does.to (dbl_does (x := 2 * (r * g)) (l := []) rfl) rfl (by desk) le_rfl
    have s4 : Does w (gain J K Y) { c with s := [g], z := [t], j := [y], k := [2 * (2 * (r * g))] }.regs ()
        { c with s := [g], z := [t], j := [y + 2 * (2 * (r * g))], k := [2 * (2 * (r * g))] }.regs 3 :=
      Does.to (gain_does (by decide) (by decide) (x := y) (y := 2 * (2 * (r * g))) (l := []) (k := []) rfl rfl (by omega)) rfl (by desk) le_rfl
    have s5 : Does w (drop K) { c with s := [g], z := [t], j := [y + 2 * (2 * (r * g))], k := [2 * (2 * (r * g))] }.regs ()
        { c with s := [g], z := [t], j := [y + 2 * (2 * (r * g))] }.regs 1 :=
      Does.to (drop_does (x := 2 * (2 * (r * g))) (l := []) rfl (by omega)) rfl (by desk) le_rfl
    have s6 : Does w (drop S) { c with s := [g], z := [t], j := [y + 2 * (2 * (r * g))] }.regs () { c with z := [t], j := [y + 2 * (2 * (r * g))] }.regs 1 :=
      Does.to (drop_does (x := g) (l := []) rfl (by omega)) rfl (by desk) le_rfl
    exact (s1.andThen (s2.andThen (s3.andThen (s4.andThen (s5.andThen s6))))).to rfl rfl (by omega)
  let y' := y + 2 * (2 * (r * g))
  let m1 := t * (2 * p + t)
  have y1 : y ≤ 2 * (n * (t * t)) := x1
  have y2 : y' = y + 2 * (2 * (r * g)) := rfl
  have y3 : m1 ≤ 2 * (t * t) := x2
  have y4 : a * m1 ≤ 2 * (a * (t * t)) := x3
  let c' : Desk := { c with z := [t], j := [y'] }
  have f5 : Does w across c'.regs () { c with e := [y' + a * m1, 2 * (n * q) + p] }.regs (14*w + 27) := by
    have s1 : Does w (dup U K) c'.regs () { c' with k := [p] }.regs 1 :=
      Does.to (dup_does (by decide) (x := p) (l := []) rfl (by omega)) rfl (by desk) le_rfl
    have s2 : Does w (dbl K) { c' with k := [p] }.regs () { c' with k := [2 * p] }.regs 1 :=
      Does.to (dbl_does (x := p) (l := []) rfl) rfl (by desk) le_rfl
    have s3 : Does w (gain K Z Y) { c' with k := [2 * p] }.regs () { c' with k := [2 * p + t] }.regs 3 :=
      Does.to (gain_does (by decide) (by decide) (x := 2 * p) (y := t) (l := []) (k := []) rfl rfl (by omega)) rfl (by desk) le_rfl
    have s4 : Does w (times Z K S) { c' with k := [2 * p + t] }.regs () { c' with k := [2 * p + t], s := [m1] }.regs (7*w + 7) :=
      Does.to (times_does (by decide) (by decide) (by decide) (x := t) (y := 2 * p + t) (l := []) (k := []) rfl rfl (by omega) (by omega) (by omega)) rfl (by desk) le_rfl
    have s5 : Does w (times A S X) { c' with k := [2 * p + t], s := [m1] }.regs () { c' with k := [2 * p + t], s := [m1], x := [a * m1] }.regs (7*w + 7) :=
      Does.to (times_does (by decide) (by decide) (by decide) (x := a) (y := m1) (l := []) (k := []) rfl rfl (by omega) (by omega) (by omega)) rfl (by desk) le_rfl
    have s6 : Does w (gain J X Y) { c' with k := [2 * p + t], s := [m1], x := [a * m1] }.regs ()
        { c' with k := [2 * p + t], s := [m1], x := [a * m1], j := [y' + a * m1] }.regs 3 :=
      Does.to (gain_does (by decide) (by decide) (x := y') (y := a * m1) (l := []) (k := []) rfl rfl (by omega)) rfl (by desk) le_rfl
    have s7 : Does w (drop X) { c' with k := [2 * p + t], s := [m1], x := [a * m1], j := [y' + a * m1] }.regs ()
        { c' with k := [2 * p + t], s := [m1], j := [y' + a * m1] }.regs 1 :=
      Does.to (drop_does (x := a * m1) (l := []) rfl (by omega)) rfl (by desk) le_rfl
    have s8 : Does w (drop S) { c' with k := [2 * p + t], s := [m1], j := [y' + a * m1] }.regs () { c' with k := [2 * p + t], j := [y' + a * m1] }.regs 1 :=
      Does.to (drop_does (x := m1) (l := []) rfl (by omega)) rfl (by desk) le_rfl
    have s9 : Does w (drop K) { c' with k := [2 * p + t], j := [y' + a * m1] }.regs () { c' with j := [y' + a * m1] }.regs 1 :=
      Does.to (drop_does (x := 2 * p + t) (l := []) rfl (by omega)) rfl (by desk) le_rfl
    have s10 : Does w (drop Z) { c' with j := [y' + a * m1] }.regs () { c with j := [y' + a * m1] }.regs 1 :=
      Does.to (drop_does (x := t) (l := []) rfl (by omega)) rfl (by desk) le_rfl
    have s11 : Does w (mv J E) { c with j := [y' + a * m1] }.regs () { c with e := [y' + a * m1, 2 * (n * q) + p] }.regs 1 :=
      Does.to (mv_does (by decide) (x := y' + a * m1) (l := []) rfl (by omega)) rfl (by desk) le_rfl
    exact (s1.andThen (s2.andThen (s3.andThen (s4.andThen (s5.andThen (s6.andThen (s7.andThen (s8.andThen (s9.andThen (s10.andThen s11)))))))))).to rfl rfl (by omega)
  exact (f1.andThen (f2.andThen (f3.andThen (f4.andThen f5)))).to rfl rfl (by omega)

end MRCN.Machines.Wire.Dense
