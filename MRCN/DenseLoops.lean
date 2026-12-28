import MRCN.DenseHeader

/-! The edge loops of the dense writer. Each loop pushes both ends of every
edge on the output register, in the order of `DenseOut.emitted`. Offsets are
kept as running sums, so the loops use no multiplication. -/
set_option autoImplicit false
namespace MRCN.Machines.Wire.Dense
open Prog Reg DenseOut

variable {w : ℕ}

/-! The lists written by partial loops. -/

def inn (x lo v : ℕ) : List (ℕ × ℕ) := (List.range v).map fun t => (x, lo + t)
def mid (hi lo q u : ℕ) : List (ℕ × ℕ) := (List.range u).flatMap fun t => inn (hi + t) lo q
def outer (p q i : ℕ) : List (ℕ × ℕ) := (List.range i).flatMap fun t => mid (p + 2*t*q + q) (p + 2*t*q) q q

theorem inn_succ (x lo v : ℕ) : inn x lo (v+1) = inn x lo v ++ [(x, lo + v)] := by simp [inn, List.range_succ]
theorem mid_succ (hi lo q u : ℕ) : mid hi lo q (u+1) = mid hi lo q u ++ inn (hi + u) lo q := by simp [mid, List.range_succ]
theorem outer_succ (p q i : ℕ) :
    outer p q (i+1) = outer p q i ++ mid (p + 2*i*q + q) (p + 2*i*q) q q := by simp [outer, List.range_succ]

theorem outer_core (n p q : ℕ) : outer p q n = coreEdges n p q := by
  unfold outer coreEdges mid inn
  exact List.flatMap_congr fun i _ => List.flatMap_congr fun u _ => List.map_congr_left fun v _ =>
    Prod.ext (by ring) (by ring)

/-- Stack content after pushing a list of edges on E. -/
def pushed (es : List (ℕ × ℕ)) (e : List ℕ) : List ℕ := (flat es).reverse ++ e

@[simp] theorem pushed_nil (e : List ℕ) : pushed [] e = e := rfl
theorem pushed_append (a b : List (ℕ × ℕ)) (e : List ℕ) : pushed (a ++ b) e = pushed b (pushed a e) := by
  simp [pushed]
theorem pushed_cons (x y : ℕ) (b : List (ℕ × ℕ)) (e : List ℕ) : pushed ((x, y) :: b) e = pushed b (y :: x :: e) := by
  simp [pushed]

/-! The core. -/

def innerBody (_ : Unit) : Machine Unit := dup X Reg.E ;; dup Z Reg.E ;; incr Z ;; incr K
def midBody (_ : Unit) : Machine Unit := zero K ;; dup S Z ;; upto K H innerBody () ;; drop K ;; drop Z ;; incr X ;; incr J
def outerBody (_ : Unit) : Machine Unit :=
  zero J ;; dup S X ;; gain X H Y ;; upto J H midBody () ;; drop J ;; drop X ;; gain S H Y ;; gain S H Y ;; incr I
def core : Machine Unit := dup U S ;; zero I ;; upto I N outerBody () ;; drop I ;; drop S
def pole : Machine Unit := plus A N Reg.E ;; bump Reg.E 2 ;; plus A N Reg.E ;; incr Reg.E

section
variable (c : Desk) {q : ℕ}

theorem inner_does (i s j : List ℕ) (x lo : ℕ) (E : List ℕ) (hq : q < 2^w) (hx : x < 2^w) (hl : lo + q < 2^w) :
    Does w (upto K H innerBody ()) { c with h := [q], i := i, s := s, j := j, x := [x], k := [0], z := [lo], e := E }.regs ()
      { c with h := [q], i := i, s := s, j := j, x := [x], k := [q], z := [lo + q], e := pushed (inn x lo q) E }.regs (6*q + 2) := by
  let st : ℕ → Desk := fun v =>
    { c with h := [q], i := i, s := s, j := j, x := [x], k := [v], z := [lo + v], e := pushed (inn x lo v) E }
  refine upto_does (w := w) (C := K) (N := H) (by decide) hq (fun _ => ()) (fun v => (st v).regs) 4
    (fun v => ⟨[], rfl⟩) (fun v => ⟨[], rfl⟩) fun v hv => ?_
  let E' := pushed (inn x lo v) E
  have s1 : Does w (dup X Reg.E) (st v).regs () { st v with e := x :: E' }.regs 1 :=
    Does.to (dup_does (by decide) (x := x) (l := []) rfl hx) rfl (by desk) le_rfl
  have s2 : Does w (dup Z Reg.E) { st v with e := x :: E' }.regs () { st v with e := (lo + v) :: x :: E' }.regs 1 :=
    Does.to (dup_does (by decide) (x := lo + v) (l := []) rfl (by omega)) rfl (by desk) le_rfl
  have s3 : Does w (incr Z) { st v with e := (lo + v) :: x :: E' }.regs () { st v with z := [lo + v + 1], e := (lo + v) :: x :: E' }.regs 1 :=
    Does.to (incr_does (x := lo + v) (l := []) rfl (by omega)) rfl (by desk) le_rfl
  have s4 : Does w (incr K) { st v with z := [lo + v + 1], e := (lo + v) :: x :: E' }.regs ()
      { st v with k := [v + 1], z := [lo + v + 1], e := (lo + v) :: x :: E' }.regs 1 :=
    Does.to (incr_does (x := v) (l := []) rfl (by omega)) rfl (by desk) le_rfl
  have e : pushed (inn x lo (v+1)) E = (lo + v) :: x :: E' := by rw [inn_succ, pushed_append]; rfl
  refine (s1.andThen (s2.andThen (s3.andThen s4))).to rfl ?_ le_rfl
  simp only [st, e]
  rfl

theorem mid_does (i s : List ℕ) (hi lo : ℕ) (E : List ℕ) (hq : q < 2^w) (hh : hi + q < 2^w) (hl : lo + q < 2^w) :
    Does w (upto J H midBody ()) { c with h := [q], i := i, s := lo :: s, j := [0], x := [hi], k := [], z := [], e := E }.regs ()
      { c with h := [q], i := i, s := lo :: s, j := [q], x := [hi + q], k := [], z := [], e := pushed (mid hi lo q q) E }.regs
      ((6*q + 10)*q + 2) := by
  let st : ℕ → Desk := fun u =>
    { c with h := [q], i := i, s := lo :: s, j := [u], x := [hi + u], k := [], z := [], e := pushed (mid hi lo q u) E }
  refine upto_does (w := w) (C := J) (N := H) (by decide) hq (fun _ => ()) (fun v => (st v).regs) (6*q + 8)
    (fun v => ⟨[], rfl⟩) (fun v => ⟨[], rfl⟩) fun u hu => ?_
  let E' := pushed (mid hi lo q u) E
  let F := pushed (inn (hi + u) lo q) E'
  have s1 : Does w (zero K) (st u).regs () { st u with k := [0] }.regs 1 := Does.to (zero_does K _) rfl (by desk) le_rfl
  have s2 : Does w (dup S Z) { st u with k := [0] }.regs () { st u with k := [0], z := [lo] }.regs 1 :=
    Does.to (dup_does (by decide) (x := lo) (l := s) rfl (by omega)) rfl (by desk) le_rfl
  have s3 : Does w (upto K H innerBody ()) { st u with k := [0], z := [lo] }.regs () { st u with k := [q], z := [lo + q], e := F }.regs (6*q + 2) :=
    inner_does c i (lo :: s) [u] (hi + u) lo E' hq (by omega) hl
  have s4 : Does w (drop K) { st u with k := [q], z := [lo + q], e := F }.regs () { st u with z := [lo + q], e := F }.regs 1 :=
    Does.to (drop_does (x := q) (l := []) rfl hq) rfl (by desk) le_rfl
  have s5 : Does w (drop Z) { st u with z := [lo + q], e := F }.regs () { st u with e := F }.regs 1 :=
    Does.to (drop_does (x := lo + q) (l := []) rfl hl) rfl (by desk) le_rfl
  have s6 : Does w (incr X) { st u with e := F }.regs () { st u with x := [hi + u + 1], e := F }.regs 1 :=
    Does.to (incr_does (x := hi + u) (l := []) rfl (by omega)) rfl (by desk) le_rfl
  have s7 : Does w (incr J) { st u with x := [hi + u + 1], e := F }.regs () { st u with j := [u + 1], x := [hi + u + 1], e := F }.regs 1 :=
    Does.to (incr_does (x := u) (l := []) rfl (by omega)) rfl (by desk) le_rfl
  have e : pushed (mid hi lo q (u+1)) E = F := by rw [mid_succ, pushed_append]
  refine (s1.andThen (s2.andThen (s3.andThen (s4.andThen (s5.andThen (s6.andThen s7)))))).to rfl ?_ (by omega)
  simp only [st, e]
  rfl

theorem outer_does {n p : ℕ} (E : List ℕ) (hn : n < 2^w) (ho : p + 2*n*q < 2^w) :
    Does w (upto I N outerBody ())
      { c with n := n, h := [q], i := [0], s := [p], j := [], x := [], k := [], z := [], e := E }.regs ()
      { c with n := n, h := [q], i := [n], s := [p + 2*n*q], j := [], x := [], k := [], z := [], e := pushed (outer p q n) E }.regs
      (((6*q + 10)*q + 18)*n + 2) := by
  let st : ℕ → Desk := fun i =>
    { c with n := n, h := [q], i := [i], s := [p + 2*i*q], j := [], x := [], k := [], z := [], e := pushed (outer p q i) E }
  have q0 : (st 0).regs = { c with n := n, h := [q], i := [0], s := [p], j := [], x := [], k := [], z := [], e := E }.regs := by
    simp [st, outer]
  rw [← q0]
  refine upto_does (w := w) (C := I) (N := N) (by decide) hn (fun _ => ()) (fun v => (st v).regs) ((6*q + 10)*q + 16)
    (fun v => ⟨[], rfl⟩) (fun v => ⟨[], rfl⟩) fun i hi => ?_
  obtain ⟨lo, hlo⟩ : ∃ lo, lo = p + 2*i*q := ⟨_, rfl⟩
  have next : p + 2*(i+1)*q = lo + q + q := by rw [hlo]; ring
  have le : lo + q + q ≤ p + 2*n*q := by
    rw [← next]; exact Nat.add_le_add_left (Nat.mul_le_mul_right q (by omega)) p
  let E' := pushed (outer p q i) E
  let F := pushed (mid (lo + q) lo q q) E'
  have e0 : (st i).regs = { st i with s := [lo] }.regs := by simp only [st, hlo]
  have s1 : Does w (zero J) (st i).regs () { st i with s := [lo], j := [0] }.regs 1 := by
    rw [e0]; exact Does.to (zero_does J _) rfl (by desk) le_rfl
  have s2 : Does w (dup S X) { st i with s := [lo], j := [0] }.regs () { st i with s := [lo], j := [0], x := [lo] }.regs 1 :=
    Does.to (dup_does (by decide) (x := lo) (l := []) rfl (by omega)) rfl (by desk) le_rfl
  have s3 : Does w (gain X H Y) { st i with s := [lo], j := [0], x := [lo] }.regs () { st i with s := [lo], j := [0], x := [lo + q] }.regs 3 :=
    Does.to (gain_does (by decide) (by decide) (x := lo) (y := q) (l := []) (k := []) rfl rfl (by omega)) rfl (by desk) le_rfl
  have s4 : Does w (upto J H midBody ()) { st i with s := [lo], j := [0], x := [lo + q] }.regs ()
      { st i with s := [lo], j := [q], x := [lo + q + q], e := F }.regs ((6*q + 10)*q + 2) :=
    mid_does { c with n := n } [i] [] (lo + q) lo E' (by omega) (by omega) (by omega)
  have s5 : Does w (drop J) { st i with s := [lo], j := [q], x := [lo + q + q], e := F }.regs () { st i with s := [lo], x := [lo + q + q], e := F }.regs 1 :=
    Does.to (drop_does (x := q) (l := []) rfl (by omega)) rfl (by desk) le_rfl
  have s6 : Does w (drop X) { st i with s := [lo], x := [lo + q + q], e := F }.regs () { st i with s := [lo], e := F }.regs 1 :=
    Does.to (drop_does (x := lo + q + q) (l := []) rfl (by omega)) rfl (by desk) le_rfl
  have s7 : Does w (gain S H Y) { st i with s := [lo], e := F }.regs () { st i with s := [lo + q], e := F }.regs 3 :=
    Does.to (gain_does (by decide) (by decide) (x := lo) (y := q) (l := []) (k := []) rfl rfl (by omega)) rfl (by desk) le_rfl
  have s8 : Does w (gain S H Y) { st i with s := [lo + q], e := F }.regs () { st i with s := [lo + q + q], e := F }.regs 3 :=
    Does.to (gain_does (by decide) (by decide) (x := lo + q) (y := q) (l := []) (k := []) rfl rfl (by omega)) rfl (by desk) le_rfl
  have s9 : Does w (incr I) { st i with s := [lo + q + q], e := F }.regs () { st i with i := [i + 1], s := [lo + q + q], e := F }.regs 1 :=
    Does.to (incr_does (x := i) (l := []) rfl (by omega)) rfl (by desk) le_rfl
  have e : pushed (outer p q (i+1)) E = F := by rw [outer_succ, pushed_append, ← hlo]
  refine (s1.andThen (s2.andThen (s3.andThen (s4.andThen (s5.andThen (s6.andThen (s7.andThen (s8.andThen s9)))))))).to rfl ?_ (by omega)
  simp only [st, e, next]

theorem core_does {n p : ℕ} (E : List ℕ) (hn : n < 2^w) (ho : p + 2*n*q < 2^w) :
    Does w core { c with n := n, u := [p], h := [q], i := [], s := [], j := [], x := [], k := [], z := [], e := E }.regs ()
      { c with n := n, u := [p], h := [q], i := [], s := [], j := [], x := [], k := [], z := [], e := pushed (coreEdges n p q) E }.regs
      (((6*q + 10)*q + 18)*n + 6) := by
  let t : Desk := { c with n := n, u := [p], h := [q], i := [], s := [], j := [], x := [], k := [], z := [], e := E }
  let F := pushed (coreEdges n p q) E
  have s1 : Does w (dup U S) t.regs () { t with s := [p] }.regs 1 :=
    Does.to (dup_does (by decide) (x := p) (l := []) rfl (by omega)) rfl (by desk) le_rfl
  have s2 : Does w (zero I) { t with s := [p] }.regs () { t with i := [0], s := [p] }.regs 1 := Does.to (zero_does I _) rfl (by desk) le_rfl
  have s3 : Does w (upto I N outerBody ()) { t with i := [0], s := [p] }.regs ()
      { t with i := [n], s := [p + 2*n*q], e := F }.regs (((6*q + 10)*q + 18)*n + 2) := by
    have h := outer_does { c with u := [p] } E hn ho
    rw [outer_core] at h
    exact h
  have s4 : Does w (drop I) { t with i := [n], s := [p + 2*n*q], e := F }.regs () { t with s := [p + 2*n*q], e := F }.regs 1 :=
    Does.to (drop_does (x := n) (l := []) rfl hn) rfl (by desk) le_rfl
  have s5 : Does w (drop S) { t with s := [p + 2*n*q], e := F }.regs () { t with e := F }.regs 1 :=
    Does.to (drop_does (x := p + 2*n*q) (l := []) rfl ho) rfl (by desk) le_rfl
  exact (s1.andThen (s2.andThen (s3.andThen (s4.andThen s5)))).to rfl rfl (by omega)

/-- The edge between the two poles. -/
theorem pole_does {n a : ℕ} (E : List ℕ) (h : poles n a < 2^w) :
    Does w pole { c with n := n, a := a, e := E }.regs ()
      { c with n := n, a := a, e := pushed [(poles n a - 1, poles n a - 2)] E }.regs 5 := by
  unfold poles at h
  let t : Desk := { c with n := n, a := a, e := E }
  have s1 : Does w (plus A N Reg.E) t.regs () { t with e := (a + n) :: E }.regs 1 :=
    Does.to (plus_does Reg.E (by decide) (x := a) (y := n) (l := []) (k := []) rfl rfl (by omega) (by omega)) rfl (by desk) le_rfl
  have s2 : Does w (bump Reg.E 2) { t with e := (a + n) :: E }.regs () { t with e := (a + n + 2) :: E }.regs 2 :=
    Does.to (bump_does 2 (x := a + n) (l := E) rfl (by omega)) rfl (by desk) le_rfl
  have s3 : Does w (plus A N Reg.E) { t with e := (a + n + 2) :: E }.regs () { t with e := (a + n) :: (a + n + 2) :: E }.regs 1 :=
    Does.to (plus_does Reg.E (by decide) (x := a) (y := n) (l := []) (k := []) rfl rfl (by omega) (by omega)) rfl (by desk) le_rfl
  have s4 : Does w (incr Reg.E) { t with e := (a + n) :: (a + n + 2) :: E }.regs () { t with e := (a + n + 1) :: (a + n + 2) :: E }.regs 1 :=
    Does.to (incr_does (x := a + n) (l := (a + n + 2) :: E) rfl (by omega)) rfl (by desk) le_rfl
  exact (s1.andThen (s2.andThen (s3.andThen s4))).to rfl rfl le_rfl

/-! The sign list, followed by the rows of the two poles, moves to D. -/

def oneBody (_ : Unit) : Machine Unit := zero D ;; incr D ;; incr I
def zeroBody (_ : Unit) : Machine Unit := zero D ;; incr I
def lay : Machine Unit := zero I ;; upto I N oneBody () ;; drop I ;; zero I ;; upto I N zeroBody () ;; drop I ;; flip B D

theorem lay_does {n : ℕ} (l : List ℕ) (hn : n + 1 < 2^w) (hl : ∀ x ∈ l, x < 2^w) :
    Does w lay { c with n := n, i := [], d := [], b := l.reverse }.regs ()
      { c with n := n, i := [], d := l ++ (List.replicate n 0 ++ List.replicate n 1), b := [] }.regs (9*n + 3*l.length + 10) := by
  let t : Desk := { c with n := n, i := [], d := [], b := l.reverse }
  let o := List.replicate n 1
  let z := List.replicate n 0 ++ o
  have a1 : Does w (zero I) t.regs () { t with i := [0] }.regs 1 := Does.to (zero_does I _) rfl (by desk) le_rfl
  have a2 : Does w (upto I N oneBody ()) { t with i := [0] }.regs () { t with i := [n], d := o }.regs ((3+2)*n + 2) := by
    refine upto_does (w := w) (C := I) (N := N) (by decide) (by omega) (fun _ => ())
      (fun k => { t with i := [k], d := List.replicate k 1 }.regs) 3 (fun v => ⟨[], rfl⟩) (fun v => ⟨[], rfl⟩) fun k hk => ?_
    have s1 : Does w (zero D) { t with i := [k], d := List.replicate k 1 }.regs () { t with i := [k], d := 0 :: List.replicate k 1 }.regs 1 :=
      Does.to (zero_does D _) rfl (by desk) le_rfl
    have s2 : Does w (incr D) { t with i := [k], d := 0 :: List.replicate k 1 }.regs () { t with i := [k], d := 1 :: List.replicate k 1 }.regs 1 :=
      Does.to (incr_does (x := 0) (l := List.replicate k 1) rfl (by omega)) rfl (by desk) le_rfl
    have s3 : Does w (incr I) { t with i := [k], d := 1 :: List.replicate k 1 }.regs () { t with i := [k+1], d := 1 :: List.replicate k 1 }.regs 1 :=
      Does.to (incr_does (x := k) (l := []) rfl (by omega)) rfl (by desk) le_rfl
    exact (s1.andThen (s2.andThen s3)).to rfl rfl le_rfl
  have a3 : Does w (drop I) { t with i := [n], d := o }.regs () { t with d := o }.regs 1 :=
    Does.to (drop_does (x := n) (l := []) rfl (by omega)) rfl (by desk) le_rfl
  have a4 : Does w (zero I) { t with d := o }.regs () { t with i := [0], d := o }.regs 1 := Does.to (zero_does I _) rfl (by desk) le_rfl
  have a5 : Does w (upto I N zeroBody ()) { t with i := [0], d := o }.regs () { t with i := [n], d := z }.regs ((2+2)*n + 2) := by
    refine upto_does (w := w) (C := I) (N := N) (by decide) (by omega) (fun _ => ())
      (fun k => { t with i := [k], d := List.replicate k 0 ++ o }.regs) 2 (fun v => ⟨[], rfl⟩) (fun v => ⟨[], rfl⟩) fun k hk => ?_
    have s1 : Does w (zero D) { t with i := [k], d := List.replicate k 0 ++ o }.regs () { t with i := [k], d := 0 :: (List.replicate k 0 ++ o) }.regs 1 :=
      Does.to (zero_does D _) rfl (by desk) le_rfl
    have s2 : Does w (incr I) { t with i := [k], d := 0 :: (List.replicate k 0 ++ o) }.regs () { t with i := [k+1], d := 0 :: (List.replicate k 0 ++ o) }.regs 1 :=
      Does.to (incr_does (x := k) (l := []) rfl (by omega)) rfl (by desk) le_rfl
    exact (s1.andThen s2).to rfl rfl le_rfl
  have a6 : Does w (drop I) { t with i := [n], d := z }.regs () { t with d := z }.regs 1 :=
    Does.to (drop_does (x := n) (l := []) rfl (by omega)) rfl (by desk) le_rfl
  have a7 : Does w (flip B D) { t with d := z }.regs () { t with d := l ++ z, b := [] }.regs (3*l.reverse.length + 2) := by
    refine Does.to (flip_does (by decide) l.reverse rfl (by simpa using hl)) rfl ?_ le_rfl
    rw [List.reverse_reverse]
    desk
  exact (a1.andThen (a2.andThen (a3.andThen (a4.andThen (a5.andThen (a6.andThen a7)))))).to rfl rfl (by rw [List.length_reverse]; omega)

/-! The reader edges. -/

def pairBody (_ : Unit) : Machine Unit :=
  dup J Reg.E ;; plus S D Reg.E ;; dup J Reg.E ;; plus S D X ;; gain X H Y ;; mv X Reg.E ;; drop D ;; gain S H Y ;; gain S H Y ;; incr I
def rowBody (_ : Unit) : Machine Unit := zero I ;; dup U S ;; upto I N pairBody () ;; drop I ;; drop S ;; incr J
def readers : Machine Unit := zero J ;; upto J U rowBody () ;; drop J

/-- Readers of the first i columns in row k, with signs f. -/
def part (p q k : ℕ) (f : ℕ → ℕ) (i : ℕ) : List (ℕ × ℕ) := (List.range i).flatMap fun t => readerPair p q k t (f t)

theorem part_succ (p q k : ℕ) (f : ℕ → ℕ) (i : ℕ) : part p q k f (i+1) = part p q k f i ++ readerPair p q k i (f i) := by
  simp [part, List.range_succ]

theorem row_does {n p k : ℕ} (j : List ℕ) (l r E : List ℕ) (len : l.length = n) (hd : ∀ x ∈ l, x ≤ 1) (q1 : 1 ≤ q)
    (hk : k < 2^w) (hn : n < 2^w) (ho : p + 2*n*q < 2^w) :
    Does w (upto I N pairBody ()) { c with n := n, h := [q], i := [0], s := [p], j := k :: j, x := [], d := l ++ r, e := E }.regs ()
      { c with n := n, h := [q], i := [n], s := [p + 2*n*q], j := k :: j, x := [], d := r, e := pushed (part p q k (fun t => l.getD t 0) n) E }.regs (18*n + 2) := by
  let f : ℕ → ℕ := fun t => l.getD t 0
  let st : ℕ → Desk := fun i =>
    { c with n := n, h := [q], i := [i], s := [p + 2*i*q], j := k :: j, x := [], d := l.drop i ++ r, e := pushed (part p q k f i) E }
  have q0 : (st 0).regs = { c with n := n, h := [q], i := [0], s := [p], j := k :: j, x := [], d := l ++ r, e := E }.regs := by
    simp [st, part]
  have q1' : (st n).regs = { c with n := n, h := [q], i := [n], s := [p + 2*n*q], j := k :: j, x := [], d := r, e := pushed (part p q k f n) E }.regs := by
    simp [st, ← len]
  rw [← q0, ← q1']
  refine upto_does (w := w) (C := I) (N := N) (by decide) hn (fun _ => ()) (fun v => (st v).regs) 16
    (fun v => ⟨[], rfl⟩) (fun v => ⟨[], rfl⟩) fun i hi => ?_
  obtain ⟨lo, hlo⟩ : ∃ lo, lo = p + 2*i*q := ⟨_, rfl⟩
  have next : p + 2*(i+1)*q = lo + q + q := by rw [hlo]; ring
  have le : lo + q + q ≤ p + 2*n*q := by
    rw [← next]; exact Nat.add_le_add_left (Nat.mul_le_mul_right q (by omega)) p
  have il : i < l.length := by omega
  obtain ⟨x, hx⟩ : ∃ x, x = l[i] := ⟨_, rfl⟩
  have x1 : x ≤ 1 := by rw [hx]; exact hd _ (List.getElem_mem il)
  have fx : f i = x := by simp [f, hx, il]
  have dr : l.drop i ++ r = x :: (l.drop (i+1) ++ r) := by rw [List.drop_eq_getElem_cons il, hx]; rfl
  let g := l.drop (i+1) ++ r
  let E' := pushed (part p q k f i) E
  let t : Desk := { c with n := n, h := [q], i := [i], s := [lo], j := k :: j, x := [], d := x :: g, e := E' }
  have e0 : (st i).regs = t.regs := by simp only [st, t, hlo, dr, g, E']
  have s1 : Does w (dup J Reg.E) t.regs () { t with e := k :: E' }.regs 1 :=
    Does.to (dup_does (by decide) (x := k) (l := j) rfl hk) rfl (by desk) le_rfl
  have s2 : Does w (plus S D Reg.E) { t with e := k :: E' }.regs () { t with e := (lo + x) :: k :: E' }.regs 1 :=
    Does.to (plus_does Reg.E (by decide) (x := lo) (y := x) (l := []) (k := g) rfl rfl (by omega) (by omega)) rfl (by desk) le_rfl
  have s3 : Does w (dup J Reg.E) { t with e := (lo + x) :: k :: E' }.regs () { t with e := k :: (lo + x) :: k :: E' }.regs 1 :=
    Does.to (dup_does (by decide) (x := k) (l := j) rfl hk) rfl (by desk) le_rfl
  have s4 : Does w (plus S D X) { t with e := k :: (lo + x) :: k :: E' }.regs () { t with x := [lo + x], e := k :: (lo + x) :: k :: E' }.regs 1 :=
    Does.to (plus_does X (by decide) (x := lo) (y := x) (l := []) (k := g) rfl rfl (by omega) (by omega)) rfl (by desk) le_rfl
  have s5 : Does w (gain X H Y) { t with x := [lo + x], e := k :: (lo + x) :: k :: E' }.regs () { t with x := [lo + x + q], e := k :: (lo + x) :: k :: E' }.regs 3 :=
    Does.to (gain_does (by decide) (by decide) (x := lo + x) (y := q) (l := []) (k := []) rfl rfl (by omega)) rfl (by desk) le_rfl
  let F := (lo + x + q) :: k :: (lo + x) :: k :: E'
  have s6 : Does w (mv X Reg.E) { t with x := [lo + x + q], e := k :: (lo + x) :: k :: E' }.regs () { t with e := F }.regs 1 :=
    Does.to (mv_does (by decide) (x := lo + x + q) (l := []) rfl (by omega)) rfl (by desk) le_rfl
  have s7 : Does w (drop D) { t with e := F }.regs () { t with d := g, e := F }.regs 1 :=
    Does.to (drop_does (x := x) (l := g) rfl (by omega)) rfl (by desk) le_rfl
  have s8 : Does w (gain S H Y) { t with d := g, e := F }.regs () { t with s := [lo + q], d := g, e := F }.regs 3 :=
    Does.to (gain_does (by decide) (by decide) (x := lo) (y := q) (l := []) (k := []) rfl rfl (by omega)) rfl (by desk) le_rfl
  have s9 : Does w (gain S H Y) { t with s := [lo + q], d := g, e := F }.regs () { t with s := [lo + q + q], d := g, e := F }.regs 3 :=
    Does.to (gain_does (by decide) (by decide) (x := lo + q) (y := q) (l := []) (k := []) rfl rfl (by omega)) rfl (by desk) le_rfl
  have s10 : Does w (incr I) { t with s := [lo + q + q], d := g, e := F }.regs () { t with i := [i+1], s := [lo + q + q], d := g, e := F }.regs 1 :=
    Does.to (incr_does (x := i) (l := []) rfl (by omega)) rfl (by desk) le_rfl
  have e : pushed (part p q k f (i+1)) E = F := by
    have y1 : p + (i*2*q + x) = lo + x := by rw [hlo]; ring
    have y2 : p + ((i*2 + 1)*q + x) = lo + x + q := by rw [hlo]; ring
    rw [part_succ, pushed_append, fx, readerPair, y1, y2]
    rfl
  show Does w _ (st i).regs () (st (i+1)).regs 16
  rw [e0]
  refine (s1.andThen (s2.andThen (s3.andThen (s4.andThen (s5.andThen (s6.andThen (s7.andThen (s8.andThen (s9.andThen s10))))))))).to rfl ?_ le_rfl
  simp only [st, e, next]
  rfl

theorem readers_does {n p : ℕ} (l E : List ℕ) (len : l.length = p*n) (hd : ∀ x ∈ l, x ≤ 1) (q1 : 1 ≤ q)
    (hn : n < 2^w) (ho : p + 2*n*q < 2^w) :
    Does w readers { c with n := n, u := [p], h := [q], i := [], s := [], j := [], x := [], d := l, e := E }.regs ()
      { c with n := n, u := [p], h := [q], i := [], s := [], j := [], x := [], d := [], e := pushed (readerEdges n p q fun t => l.getD t 0) E }.regs ((18*n + 9)*p + 4) := by
  let f : ℕ → ℕ := fun t => l.getD t 0
  let all : ℕ → List (ℕ × ℕ) := fun k => (List.range k).flatMap fun m => part p q m (fun i => f (m*n + i)) n
  let t : Desk := { c with n := n, u := [p], h := [q], i := [], s := [], j := [], x := [], d := l, e := E }
  let st : ℕ → Desk := fun k => { t with j := [k], d := l.drop (k*n), e := pushed (all k) E }
  have s1 : Does w (zero J) t.regs () (st 0).regs 1 := by
    refine Does.to (zero_does J _) rfl ?_ le_rfl
    have : st 0 = { t with j := [0] } := by simp [st, all, t]
    rw [this]; desk
  have s2 : Does w (upto J U rowBody ()) (st 0).regs () (st p).regs ((18*n + 7 + 2)*p + 2) := by
    refine upto_does (w := w) (C := J) (N := U) (by decide) (by omega) (fun _ => ()) (fun v => (st v).regs) (18*n + 7)
      (fun v => ⟨[], rfl⟩) (fun v => ⟨[], rfl⟩) fun k hk => ?_
    have kn : k*n + n ≤ l.length := by rw [len, ← Nat.succ_mul]; exact Nat.mul_le_mul_right n hk
    let r := (l.drop (k*n)).take n
    let g := l.drop ((k+1)*n)
    have cut : l.drop (k*n) = r ++ g := by
      show _ = (l.drop (k*n)).take n ++ l.drop ((k+1)*n)
      rw [Nat.succ_mul, ← List.drop_drop, List.take_append_drop]
    have rl : r.length = n := by simp only [r, List.length_take, List.length_drop]; omega
    have rf : part p q k (fun i => r.getD i 0) n = part p q k (fun i => f (k*n + i)) n := by
      refine List.flatMap_congr fun i hi => ?_
      have : r.getD i 0 = f (k*n + i) := by
        simp [r, f, List.getD_eq_getElem?_getD, List.mem_range.mp hi]
      dsimp only
      rw [this]
    let F := pushed (part p q k (fun i => r.getD i 0) n) (pushed (all k) E)
    let v : Desk := { st k with d := r ++ g }
    have e0 : (st k).regs = v.regs := by simp only [v, ← cut]; rfl
    have b1 : Does w (zero I) v.regs () { v with i := [0] }.regs 1 := Does.to (zero_does I _) rfl (by desk) le_rfl
    have b2 : Does w (dup U S) { v with i := [0] }.regs () { v with i := [0], s := [p] }.regs 1 :=
      Does.to (dup_does (by decide) (x := p) (l := []) rfl (by omega)) rfl (by desk) le_rfl
    have b3 : Does w (upto I N pairBody ()) { v with i := [0], s := [p] }.regs () { v with i := [n], s := [p + 2*n*q], d := g, e := F }.regs (18*n + 2) :=
      row_does { c with u := [p] } [] r g (pushed (all k) E) rl
        (fun x hx => hd x (List.mem_of_mem_drop (List.mem_of_mem_take hx))) q1 (by omega) hn ho
    have b4 : Does w (drop I) { v with i := [n], s := [p + 2*n*q], d := g, e := F }.regs () { v with s := [p + 2*n*q], d := g, e := F }.regs 1 :=
      Does.to (drop_does (x := n) (l := []) rfl hn) rfl (by desk) le_rfl
    have b5 : Does w (drop S) { v with s := [p + 2*n*q], d := g, e := F }.regs () { v with d := g, e := F }.regs 1 :=
      Does.to (drop_does (x := p + 2*n*q) (l := []) rfl ho) rfl (by desk) le_rfl
    have b6 : Does w (incr J) { v with d := g, e := F }.regs () { v with j := [k+1], d := g, e := F }.regs 1 :=
      Does.to (incr_does (x := k) (l := []) rfl (by omega)) rfl (by desk) le_rfl
    have e : pushed (all (k+1)) E = F := by
      show _ = pushed (part p q k (fun i => r.getD i 0) n) (pushed (all k) E)
      rw [rf, ← pushed_append]
      simp [all, List.range_succ]
    show Does w _ (st k).regs () (st (k+1)).regs (18*n + 7)
    rw [e0]
    refine (b1.andThen (b2.andThen (b3.andThen (b4.andThen (b5.andThen b6))))).to rfl ?_ (by omega)
    simp only [st, e]
    rfl
  have s3 : Does w (drop J) (st p).regs () { t with d := [], e := pushed (readerEdges n p q f) E }.regs 1 := by
    have : st p = { t with j := [p], d := [], e := pushed (readerEdges n p q f) E } := by
      simp only [st, ← len, List.drop_length]
      rfl
    rw [this]
    exact Does.to (drop_does (x := p) (l := []) rfl (by omega)) rfl (by desk) le_rfl
  exact (s1.andThen (s2.andThen s3)).to rfl rfl (by rw [show 18*n + 7 + 2 = 18*n + 9 from rfl]; omega)
end

end MRCN.Machines.Wire.Dense
