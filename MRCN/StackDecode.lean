import MRCN.StackLoop
import MRCN.WiringList

/-! The diagram check as a stack program on the list of input fields. It
splits off n ranks, counts c up to n while testing that c occurs among
them, replays the word on a copy of the ranks and compares the outcome
with the reversed initial ranks. The snapshot bits are written on the way.
All tests are flags; the only early exit is a list too short for n. -/
set_option autoImplicit false
namespace MRCN.Machines.Wire
open Prog Incidence.Wiring Arrangement.Sweep.Raw

/-- Registers of the whole reduction. -/
inductive Reg where
  | F | D | N | C | P | Q | A | B | R | S | K | X | Y | Z | E | H | I | J | U | O
  deriving DecidableEq, Fintype

open Reg
abbrev Machine (R : Type) := Prog (Work Reg) Cell R

/-- Close a goal between register states. -/
macro "regs" : tactic => `(tactic| (funext k; cases k <;> simp [*]))

variable {w : ℕ} {v : Regs Reg}

/-- Push a bit as the number zero or one. -/
def bit (b : Bool) : Machine Unit := if b then zero B ;; incr B else zero B

theorem bit_does (b : Bool) : Does w (bit b) v () (Function.update v B (b.toNat :: v B)) 2 := by
  cases b with
  | false => exact (zero_does B v).to rfl rfl (by omega)
  | true =>
    refine Does.to ((zero_does B v).andThen (incr_does (x := 0) (l := v B) (by simp) (by positivity))) rfl ?_ le_rfl
    simp

/-! One cut row: compare every rank with C. -/

def cutBody (found : Bool) : Machine Bool :=
  (cmp P C).bind fun o => bit (o = .lt) ;; mv P Q ;; ret (found || o = .eq)

def cut : Machine Bool := (each P cutBody false).bind fun b => flip Q P ;; ret b

theorem cut_does {ps : List ℕ} {c : ℕ} {l : List ℕ} (hP : v P = ps) (hQ : v Q = []) (hC : v C = c :: l)
    (hc : c < 2^w) (hp : ∀ p ∈ ps, p < 2^w) :
    Does w cut v (decide (c ∈ ps)) (Function.update v B (((cutRow ps c).map Bool.toNat).reverse ++ v B))
      (9*ps.length + 4) := by
  have q := each_does (w := w) (P := P) (body := cutBody) (l := ps) (fun d => decide (c ∈ d))
    (fun d r => Function.update (Function.update (Function.update v P r) Q d.reverse) B
      (((cutRow d c).map Bool.toNat).reverse ++ v B)) 4 (fun d r => by simp) (fun d x r e => by
      refine Does.to (Does.bind (cmp_does (by decide) (x := x) (y := c) (l := r) (k := l) (by simp) (by simp [hC])
        (hp x (by simp [e])) hc) ((bit_does _).andThen ((mv_does (by decide) (x := x) (l := r) (by simp)
          (hp x (by simp [e]))).andThen (Does.ret _ _)))) ?_ ?_ (by omega)
      · rw [Bool.eq_iff_iff]
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_append, List.mem_singleton, compare_eq_iff_eq]
        exact or_congr_right eq_comm
      · funext k; cases k <;> simp [cutRow, compare_lt_iff_lt])
  have f := flip_does (w := w) (a := Q) (b := P) (v := Function.update (Function.update (Function.update v P []) Q ps.reverse) B
      (((cutRow ps c).map Bool.toNat).reverse ++ v B)) (by decide) ps.reverse (by simp) (by simpa using hp)
  have e0 : Function.update (Function.update (Function.update v P ps) Q ([] : List ℕ).reverse) B
      (((cutRow [] c).map Bool.toNat).reverse ++ v B) = v := by
    funext k; cases k <;> simp [cutRow, hP, hQ]
  dsimp only at q
  rw [e0] at q
  refine Does.to (Does.bind q (f.andThen (Does.ret _ _))) (by simp) ?_ (by simp; omega)
  funext k; cases k <;> simp [hP, hQ]

/-! Counting c up to n: cut rows, membership and the triangular number. -/

/-- Table rows as zeros and ones in row-major order. -/
def digits (rows : List (List Bool)) : List ℕ := rows.flatten.map Bool.toNat

@[simp] theorem digits_nil : digits [] = [] := rfl

theorem digits_append (a b : List (List Bool)) : digits (a ++ b) = digits a ++ digits b := by
  simp [digits]

theorem digits_one (r : List Bool) : digits [r] = r.map Bool.toNat := by simp [digits]

def coverBody (ok : Bool) : Machine Bool :=
  cut.bind fun b => gain A C X ;; incr C ;; ret (ok && b)

def cover : Machine Bool := upto C N coverBody true

theorem choose_two_step (i : ℕ) : (i+1).choose 2 = i.choose 2 + i := by
  rw [Nat.choose_succ_succ' i 1, Nat.choose_one_right, Nat.add_comm]

theorem choose_two_le (i : ℕ) : i.choose 2 ≤ i*i := by
  rw [Nat.choose_two_right]
  exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

theorem cover_does {ps : List ℕ} {n : ℕ} (hP : v P = ps) (hQ : v Q = []) (hC : v C = [0]) (hN : v N = [n])
    (hA : v A = [0]) (hn : n*n + n < 2^w) (hp : ∀ p ∈ ps, p < 2^w) :
    Does w cover v (decide (∀ c < n, c ∈ ps)) (Function.update (Function.update (Function.update v C [n]) A
      [n.choose 2]) B ((digits ((List.range n).map (cutRow ps))).reverse ++ v B)) ((9*ps.length + 10)*n + 2) := by
  have q := upto_does (w := w) (C := C) (N := N) (by decide) (body := coverBody) (m := n) (by nlinarith)
    (fun i => decide (∀ c < i, c ∈ ps))
    (fun i => Function.update (Function.update (Function.update v C [i]) A [i.choose 2]) B
      ((digits ((List.range i).map (cutRow ps))).reverse ++ v B)) (9*ps.length + 8)
    (fun i => ⟨[], by simp⟩) (fun i => ⟨[], by simp [hN]⟩) (fun i hi => by
      have h1 := choose_two_le i
      have h2 : i*i ≤ n*n := Nat.mul_le_mul hi.le hi.le
      refine Does.to (Does.bind (cut_does (ps := ps) (c := i) (l := []) (by simp [hP]) (by simp [hQ]) (by simp)
        (by omega) hp) ((gain_does (a := A) (b := C) (c := X) (by decide) (by decide) (x := i.choose 2) (y := i)
        (l := []) (k := []) (by simp) (by simp) (by omega)).andThen
        ((incr_does (x := i) (l := []) (by simp) (by omega)).andThen (Does.ret _ _)))) ?_ ?_ (by omega)
      · rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨a, b⟩ c hc
          rcases Nat.lt_succ_iff_lt_or_eq.mp hc with h | rfl
          · exact a c h
          · exact b
        · intro a
          exact ⟨fun c hc => a c (by omega), a i (by omega)⟩
      · funext k
        cases k <;> simp [List.range_succ, digits_append, digits_one, choose_two_step])
  have e0 : Function.update (Function.update (Function.update v C [0]) A [Nat.choose 0 2]) B
      ((digits ((List.range 0).map (cutRow ps))).reverse ++ v B) = v := by
    funext k; cases k <;> simp [hC, hA]
  dsimp only at q
  rw [e0] at q
  exact q.to (by simp) rfl (by ring_nf; omega)

/-! Splitting the fields into ranks and word. -/

def splitBody (_ : Unit) : Machine Unit :=
  (cmp C N).bind fun o => if o = .lt then mv D Q ;; incr C else mv D F

def split : Machine Unit := each D splitBody ()

theorem split_does {ys : List ℕ} {n : ℕ} (hD : v D = ys) (hQ : v Q = []) (hF : v F = []) (hC : v C = [0])
    (hN : v N = [n]) (hn : n < 2^w) (hy : ∀ y ∈ ys, y < 2^w) :
    Does w split v () (Function.update (Function.update (Function.update (Function.update v D [])
      Q (ys.take n).reverse) F (ys.drop n).reverse) C [min ys.length n]) (5*ys.length + 2) := by
  have q := each_does (w := w) (P := D) (body := splitBody) (l := ys) (fun _ => ())
    (fun d r => Function.update (Function.update (Function.update (Function.update v D r)
      Q (d.take n).reverse) F (d.drop n).reverse) C [min d.length n]) 3 (fun d r => by simp) (fun d x r e => by
      have hx : x < 2^w := hy x (by simp [e])
      have c := cmp_does (w := w) (a := C) (b := N) (by decide) (x := min d.length n) (y := n) (l := []) (k := [])
        (v := Function.update (Function.update (Function.update (Function.update v D (x :: r))
      Q (d.take n).reverse) F (d.drop n).reverse) C [min d.length n]) (by simp) (by simp [hN]) (by omega) hn
      by_cases h : d.length < n
      · rw [Nat.min_eq_left h.le, compare_lt_iff_lt.mpr h] at c
        dsimp only
        rw [Nat.min_eq_left h.le]
        refine Does.to (Does.bind c ((mv_does (by decide) (x := x) (l := r) (by simp) hx).andThen
          (incr_does (x := d.length) (l := []) (by simp) (by omega)))) rfl ?_ (by omega)
        have t1 : (d ++ [x]).take n = d ++ [x] := List.take_of_length_le (by simp; omega)
        have t2 : (d ++ [x]).drop n = [] := List.drop_eq_nil_of_le (by simp; omega)
        have t3 : d.take n = d := List.take_of_length_le (by omega)
        have t4 : d.drop n = [] := List.drop_eq_nil_of_le (by omega)
        have t5 : min (d.length + 1) n = d.length + 1 := by omega
        funext k; cases k <;> simp [t1, t2, t3, t4, t5]
      · rw [Nat.min_eq_right (by omega), compare_eq_iff_eq.mpr rfl] at c
        dsimp only
        rw [Nat.min_eq_right (Nat.le_of_not_lt h)]
        refine Does.to (Does.bind c (mv_does (by decide) (x := x) (l := r) (by simp) hx)) rfl ?_ (by omega)
        have t1 : (d ++ [x]).take n = d.take n := List.take_append_of_le_length (by omega)
        have t2 : (d ++ [x]).drop n = d.drop n ++ [x] := List.drop_append_of_le_length (by omega)
        have t5 : min (d.length + 1) n = n := by omega
        funext k; cases k <;> simp [t1, t2, t5])
  have e0 : Function.update (Function.update (Function.update (Function.update v D ys)
      Q (([] : List ℕ).take n).reverse) F (([] : List ℕ).drop n).reverse) C [min ([] : List ℕ).length n] = v := by
    funext k; cases k <;> simp [hD, hQ, hF, hC]
  dsimp only at q
  rw [e0] at q
  exact q

/-! A working copy of the ranks. -/

def twin : Machine Unit := each P (fun _ => dup P R ;; mv P Q) () ;; flip Q P ;; flip R S

theorem twin_does {ps : List ℕ} (hP : v P = ps) (hQ : v Q = []) (hR : v R = []) (hS : v S = [])
    (hp : ∀ p ∈ ps, p < 2^w) :
    Does w twin v () (Function.update v S ps) (10*ps.length + 6) := by
  have q := each_does (w := w) (P := P) (body := fun _ : Unit => dup P R ;; mv P Q) (l := ps) (fun _ => ())
    (fun d r => Function.update (Function.update (Function.update v P r) Q d.reverse) R d.reverse) 2
    (fun d r => by simp) (fun d x r e => by
      have hx : x < 2^w := hp x (by simp [e])
      refine Does.to ((dup_does (by decide) (x := x) (l := r) (by simp) hx).andThen
        (mv_does (by decide) (x := x) (l := r) (by simp) hx)) rfl ?_ le_rfl
      funext k; cases k <;> simp)
  have e0 : Function.update (Function.update (Function.update v P ps) Q ([] : List ℕ).reverse) R
      ([] : List ℕ).reverse = v := by
    funext k; cases k <;> simp [hP, hQ, hR]
  dsimp only at q
  rw [e0] at q
  refine Does.to (q.andThen ((flip_does (by decide) ps.reverse (by simp) (by simpa using hp)).andThen
    (flip_does (by decide) ps.reverse (by simp) (by simpa using hp)))) rfl ?_ (by simp; omega)
  funext k; cases k <;> simp [hP, hQ, hR, hS]

/-! One letter of the word: exchange ranks k and k+1 and write its row. -/

def swapBody (_ : Unit) : Machine Unit :=
  (cmp S D).bind fun o => match o with
    | .lt => bit true ;; mv S R
    | .eq => bit false ;; incr S ;; mv S R
    | .gt => (cmp S K).bind fun o => if o = .eq then bit true ;; drop S ;; dup D R else bit false ;; mv S R

theorem swap_does {qs l : List ℕ} {k : ℕ} (hS : v S = qs) (hR : v R = []) (hD : v D = k :: l)
    (hK : v K = [k+1]) (hk : k + 1 < 2^w) (hq : ∀ q ∈ qs, q + 1 < 2^w) :
    Does w (each S swapBody ()) v () (Function.update (Function.update (Function.update v S [])
      R (qs.map (swapNat k)).reverse) B
        ((((qs.map (swapNat k)).map fun p => decide (p ≤ k)).map Bool.toNat).reverse ++ v B)) (8*qs.length + 2) := by
  have q := each_does (w := w) (P := S) (body := swapBody) (l := qs) (fun _ => ())
    (fun d r => Function.update (Function.update (Function.update v S r)
      R (d.map (swapNat k)).reverse) B
        ((((d.map (swapNat k)).map fun p => decide (p ≤ k)).map Bool.toNat).reverse ++ v B)) 6
    (fun d r => by simp) (fun d x r e => by
      have hx : x + 1 < 2^w := hq x (by simp [e])
      have c := cmp_does (w := w) (a := S) (b := D) (by decide) (x := x) (y := k) (l := r) (k := l)
        (v := Function.update (Function.update (Function.update v S (x :: r))
      R (d.map (swapNat k)).reverse) B
        ((((d.map (swapNat k)).map fun p => decide (p ≤ k)).map Bool.toNat).reverse ++ v B))
        (by simp) (by simp [hD]) (by omega) (by omega)
      rcases lt_trichotomy x k with h | h | h
      · rw [compare_lt_iff_lt.mpr h] at c
        refine Does.to (Does.bind c ((bit_does true).andThen
          (mv_does (by decide) (x := x) (l := r) (by simp) (by omega)))) rfl ?_ (by omega)
        have s : swapNat k x = x := by unfold swapNat; rw [if_neg (by omega), if_neg (by omega)]
        funext i; cases i <;> simp [s, h.le]
      · subst h
        rw [compare_eq_iff_eq.mpr rfl] at c
        refine Does.to (Does.bind c ((bit_does false).andThen
          ((incr_does (x := x) (l := r) (by simp) (by omega)).andThen
            (mv_does (by decide) (x := x+1) (l := r) (by simp) (by omega))))) rfl ?_ (by omega)
        have s : swapNat x x = x + 1 := by simp [swapNat]
        funext i; cases i <;> simp [s]
      · rw [compare_gt_iff_gt.mpr h] at c
        have c' := cmp_does (w := w) (a := S) (b := K) (by decide) (x := x) (y := k+1) (l := r) (k := [])
          (v := Function.update (Function.update (Function.update v S (x :: r))
      R (d.map (swapNat k)).reverse) B
        ((((d.map (swapNat k)).map fun p => decide (p ≤ k)).map Bool.toNat).reverse ++ v B))
          (by simp) (by simp [hK]) (by omega) (by omega)
        by_cases h2 : x = k + 1
        · subst h2
          rw [compare_eq_iff_eq.mpr rfl] at c'
          refine Does.to (Does.bind c (Does.bind c' ((bit_does true).andThen
            ((drop_does (x := k+1) (l := r) (by simp) (by omega)).andThen
              (dup_does (by decide) (x := k) (l := l) (by simp [hD]) (by omega)))))) rfl ?_ (by omega)
          have s : swapNat k (k+1) = k := by simp [swapNat]
          funext i; cases i <;> simp [s]
        · rw [compare_gt_iff_gt.mpr (by omega)] at c'
          refine Does.to (Does.bind c (Does.bind c' ((bit_does false).andThen
            (mv_does (by decide) (x := x) (l := r) (by simp) (by omega))))) rfl ?_ (by omega)
          have s : swapNat k x = x := by unfold swapNat; rw [if_neg (by omega), if_neg h2]
          have t : ¬x ≤ k := by omega
          funext i; cases i <;> simp [s, t])
  have e0 : Function.update (Function.update (Function.update v S qs)
      R (([] : List ℕ).map (swapNat k)).reverse) B
        ((((([] : List ℕ).map (swapNat k)).map fun p => decide (p ≤ k)).map Bool.toNat).reverse ++ v B) = v := by
    funext i; cases i <;> simp [hS, hR]
  dsimp only at q
  rw [e0] at q
  exact q

def letter (ok : Bool) : Machine Bool :=
  dup D K ;; incr K ;; (cmp K N).bind fun o =>
    each S swapBody () ;; flip R S ;; drop K ;; drop D ;; incr C ;; ret (ok && o = .lt)

theorem swapNat_le {k p M : ℕ} (hk : k ≤ M) (hp : p ≤ M + 1) : swapNat k p ≤ M + 1 := by
  unfold swapNat; split
  · omega
  · split <;> omega

theorem replay_le {ps ks : List ℕ} {M : ℕ} (hp : ∀ p ∈ ps, p ≤ M + 1) (hk : ∀ k ∈ ks, k ≤ M) :
    ∀ q ∈ replay ps ks, q ≤ M + 1 := by
  induction ks generalizing ps with
  | nil => exact hp
  | cons k ks ih =>
    refine ih (ps := ps.map (swapNat k)) ?_ fun j hj => hk j (List.mem_cons_of_mem _ hj)
    intro q hq
    obtain ⟨p, m, rfl⟩ := List.mem_map.mp hq
    exact swapNat_le (hk k List.mem_cons_self) (hp p m)

theorem events_does {ps ks : List ℕ} {n M : ℕ} (hD : v D = ks) (hS : v S = ps) (hR : v R = []) (hK : v K = [])
    (hC : v C = [0]) (hN : v N = [n]) (hp : ∀ p ∈ ps, p ≤ M) (hk : ∀ k ∈ ks, k ≤ M) (hn : n ≤ M)
    (hl : ks.length ≤ M) (hM : M + 2 < 2^w) :
    Does w (each D letter true) v (decide (∀ k ∈ ks, k + 1 < n)) (Function.update (Function.update
      (Function.update (Function.update v D []) S (replay ps ks)) C [ks.length]) B
        ((digits (eventRows ps ks)).reverse ++ v B)) ((11*ps.length + 12)*ks.length + 2) := by
  have q := each_does (w := w) (P := D) (body := letter) (l := ks) (fun d => decide (∀ k ∈ d, k + 1 < n))
    (fun d r => Function.update (Function.update
      (Function.update (Function.update v D r) S (replay ps d)) C [d.length]) B
        ((digits (eventRows ps d)).reverse ++ v B)) (11*ps.length + 10)
    (fun d r => by simp) (fun d x r e => by
      have hx : x ≤ M := hk x (by simp [e])
      have hd : d.length + 1 ≤ M := by rw [e] at hl; simp at hl; omega
      have bd : ∀ q ∈ replay ps d, q ≤ M + 1 := replay_le (fun p h => (hp p h).trans (Nat.le_succ _))
        (fun k h => hk k (by simp [e, h]))
      have len := replay_length ps d
      refine Does.to ((dup_does (by decide) (x := x) (l := r) (by simp) (by omega)).andThen
        ((incr_does (x := x) (l := []) (by simp [hK]) (by omega)).andThen
        (Does.bind (cmp_does (by decide) (x := x+1) (y := n) (l := []) (k := []) (by simp) (by simp [hN]) (by omega) (by omega))
        ((swap_does (qs := replay ps d) (l := r) (k := x) (by simp) (by simp [hR]) (by simp) (by simp) (by omega)
          (fun q h => by have := bd q h; omega)).andThen
        ((flip_does (by decide) ((replay ps d).map (swapNat x)).reverse (by simp) (fun q h => by
          obtain ⟨p, m, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h)
          have := swapNat_le hx (bd p m); omega)).andThen
        ((drop_does (x := x+1) (l := []) (by simp) (by omega)).andThen
        ((drop_does (x := x) (l := r) (by simp) (by omega)).andThen
        ((incr_does (x := d.length) (l := []) (by simp) (by omega)).andThen (Does.ret _ _))))))))) ?_ ?_ ?_
      · rw [Bool.eq_iff_iff]
        simp [compare_lt_iff_lt, or_imp, forall_and]
      · funext i
        cases i <;> simp [replay_append, eventRows_append, digits_append, digits_one, hR, hK]
      · simp [len]; omega)
  have e0 : Function.update (Function.update
      (Function.update (Function.update v D ks) S (replay ps [])) C [([] : List ℕ).length]) B
        ((digits (eventRows ps [])).reverse ++ v B) = v := by
    funext i; cases i <;> simp [replay, eventRows, hD, hS, hC]
  dsimp only at q
  rw [e0] at q
  exact q.to (by simp) rfl le_rfl

/-! Comparing the final ranks with the reversed initial ranks. -/

def turnBody (ok : Bool) : Machine Bool :=
  plus P S X ;; incr X ;; (cmp X N).bind fun o => drop X ;; drop S ;; drop P ;; ret (ok && o = .eq)

theorem zip_snoc (d qs : List ℕ) (x : ℕ) (h : d.length < qs.length) :
    (d ++ [x]).zip qs = d.zip qs ++ [(x, qs[d.length])] := by
  induction d generalizing qs with
  | nil => cases qs with
    | nil => simp at h
    | cons q qs => simp
  | cons a d ih => cases qs with
    | nil => simp at h
    | cons q qs => simpa using ih qs (by simpa using h)

theorem turned_does {ps qs : List ℕ} {n M : ℕ} (hP : v P = ps) (hS : v S = qs) (hX : v X = []) (hN : v N = [n])
    (len : qs.length = ps.length) (hp : ∀ p ∈ ps, p ≤ M) (hq : ∀ q ∈ qs, q ≤ M) (hn : n ≤ M) (hM : 2*M + 1 < 2^w) :
    Does w (each P turnBody true) v (decide (∀ z ∈ ps.zip qs, z.1 + z.2 + 1 = n))
      (Function.update (Function.update v P []) S []) (8*ps.length + 2) := by
  have q := each_does (w := w) (P := P) (body := turnBody) (l := ps)
    (fun d => decide (∀ z ∈ d.zip qs, z.1 + z.2 + 1 = n))
    (fun d r => Function.update (Function.update v P r) S (qs.drop d.length)) 6
    (fun d r => by simp) (fun d x r e => by
      have hd : d.length < qs.length := by rw [len, e]; simp
      have hx : x ≤ M := hp x (by simp [e])
      have hy : qs[d.length] ≤ M := hq _ (List.getElem_mem hd)
      have tk := zip_snoc d qs x hd
      have dr := List.drop_eq_getElem_cons hd
      generalize qs[d.length] = y at hy dr tk
      refine Does.to ((plus_does X (a := P) (b := S) (by decide) (x := x) (y := y) (l := r)
        (k := qs.drop (d.length+1)) (by simp) (by simpa using dr) (by omega) (by omega)).andThen
        ((incr_does (x := x + y) (l := []) (by simp [hX]) (by omega)).andThen
        (Does.bind (cmp_does (by decide) (x := x + y + 1) (y := n) (l := []) (k := []) (by simp)
          (by simp [hN]) (by omega) (by omega))
        ((drop_does (x := x + y + 1) (l := []) (by simp) (by omega)).andThen
        ((drop_does (x := y) (l := qs.drop (d.length+1)) (by simpa using dr) (by omega)).andThen
        ((drop_does (x := x) (l := r) (by simp) (by omega)).andThen (Does.ret _ _))))))) ?_ ?_ (by omega)
      · dsimp only
        rw [Bool.eq_iff_iff, tk]
        simp only [Bool.and_eq_true, decide_eq_true_eq, compare_eq_iff_eq, List.mem_append, List.mem_singleton,
          or_imp, forall_and, forall_eq]
      · funext i
        cases i <;> simp [hX])
  have e0 : Function.update (Function.update v P ps) S (qs.drop ([] : List ℕ).length) = v := by
    funext i; cases i <;> simp [hP, hS]
  dsimp only at q
  rw [e0] at q
  exact q.to (by simp) (by rw [← len, List.drop_length]) le_rfl

end MRCN.Machines.Wire
