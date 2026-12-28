import MRCN.Signs
import MRCN.PseudolinearSweep

/-!
# Ringel's arrangement as a wiring diagram

The realization direction of Lemma 5.6 (sparse obstruction), as explicit
x-monotone curves.

* `pl a N` interpolates `a 0, …, a N` linearly between consecutive integers
  and is constant outside `[0, N]`. `pl_cross`: if the values change sign
  exactly once, between `k₀` and `k₀ + 1`, the curve has one zero there and
  changes sign at it.
* `wire i` (`1 ≤ i ≤ 8`) follows the levels of an explicit 28-swap wiring
  diagram `word`, with horizontal tails. `wire_cross`: any two wires meet at
  exactly one abscissa and cross there. `ringel_chi`: for `i < j < k` the
  orientation `Table.chi i j k` of the appendix holds exactly when the
  crossing of `i, j` lies left of the crossing of `j, k`. `left_order`: on the
  left tail the wires are ordered by index, matching `χ(0,i,j) = +` with
  member `0` at infinity.
* `ringel_cells`: each of the twelve sign strings `Table.bits` (the two
  reference strings and the ten extensions) is the sign vector of an explicit
  point, positive meaning above the wire.

The finite parts are kernel-checked by `decide`. The wiring diagram was found
by a greedy search on the swap-order constraints of `Table.chi`; it is not
claimed to match a published drawing.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
noncomputable section
namespace MRCN.Ringel
open Finset

/-! ## Piecewise linear interpolation -/

def ramp (u : ℝ) : ℝ := min (max u 0) 1

theorem ramp_zero {u : ℝ} (h : u ≤ 0) : ramp u = 0 := by
  unfold ramp
  rw [max_eq_right h]
  exact min_eq_left zero_le_one

theorem ramp_one {u : ℝ} (h : 1 ≤ u) : ramp u = 1 := by
  unfold ramp
  rw [max_eq_left (by linarith)]
  exact min_eq_right h

theorem ramp_mid {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : ramp u = u := by
  unfold ramp
  rw [max_eq_left h0]
  exact min_eq_left h1

/-- Linear interpolation of `a 0, …, a N` at the integers, constant outside `[0, N]`. -/
def pl (a : ℕ → ℝ) (N : ℕ) : C(ℝ, ℝ) :=
  ⟨fun x => a 0 + ∑ k ∈ range N, (a (k+1) - a k) * ramp (x - k), by unfold ramp; fun_prop⟩

theorem pl_apply (a : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    pl a N x = a 0 + ∑ k ∈ range N, (a (k+1) - a k) * ramp (x - k) := rfl

theorem sum_low (a : ℕ → ℝ) {x : ℝ} {k : ℕ} (hx : (k : ℝ) ≤ x) :
    ∀ n ≤ k, ∑ m ∈ range n, (a (m+1) - a m) * ramp (x - m) = a n - a 0 := by
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    have c : (n : ℝ) + 1 ≤ k := by exact_mod_cast hn
    rw [sum_range_succ, ih (by omega), ramp_one (by linarith)]
    ring

theorem sum_high (a : ℕ → ℝ) {x : ℝ} {k : ℕ} (hx : (k : ℝ) ≤ x) (hx' : x ≤ k + 1) :
    ∀ n, k + 1 ≤ n → ∑ m ∈ range n, (a (m+1) - a m) * ramp (x - m) =
      a k - a 0 + (a (k+1) - a k) * (x - k) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [sum_range_succ, sum_low a hx k le_rfl, ramp_mid (by linarith) (by linarith)]
  | succ n hn ih =>
    have c : (k : ℝ) + 1 ≤ n := by exact_mod_cast hn
    rw [sum_range_succ, ih, ramp_zero (by linarith)]
    ring

theorem pl_seg (a : ℕ → ℝ) {N k : ℕ} (hk : k < N) {x : ℝ} (hx : (k : ℝ) ≤ x)
    (hx' : x ≤ k + 1) : pl a N x = a k + (a (k+1) - a k) * (x - k) := by
  rw [pl_apply, sum_high a hx hx' N hk]
  ring

theorem pl_left (a : ℕ → ℝ) (N : ℕ) {x : ℝ} (hx : x ≤ 0) : pl a N x = a 0 := by
  rw [pl_apply, Finset.sum_eq_zero, add_zero]
  intro m _
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [ramp_zero (by linarith), mul_zero]

theorem pl_right (a : ℕ → ℝ) (N : ℕ) {x : ℝ} (hx : (N : ℝ) ≤ x) : pl a N x = a N := by
  rw [pl_apply, sum_low a hx N le_rfl]
  ring

theorem pl_nat (a : ℕ → ℝ) {N k : ℕ} (hk : k ≤ N) : pl a N k = a k := by
  rcases lt_or_eq_of_le hk with h | rfl
  · rw [pl_seg a h le_rfl (by linarith)]
    ring
  · exact pl_right a k le_rfl

theorem pl_sub (a b : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    pl a N x - pl b N x = pl (fun k => a k - b k) N x := by
  rw [pl_apply, pl_apply, pl_apply, add_sub_add_comm, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro m _
  ring

private theorem pos_comb {A B u : ℝ} (hA : 0 < A) (hB : 0 < B) (u0 : 0 ≤ u) (u1 : u ≤ 1) :
    0 < (1 - u) * A + u * B := by
  rcases lt_or_eq_of_le u1 with h | h
  · nlinarith [mul_pos (sub_pos.2 h) hA, mul_nonneg u0 hB.le]
  · rw [h]
    simpa using hB

theorem pl_pos_seg (a : ℕ → ℝ) {N k : ℕ} (hk : k < N) {x : ℝ} (hx : (k : ℝ) ≤ x)
    (hx' : x ≤ k + 1) (s : ℝ) (h0 : 0 < s * a k) (h1 : 0 < s * a (k+1)) :
    0 < s * pl a N x := by
  rw [pl_seg a hk hx hx']
  have e : s * (a k + (a (k+1) - a k) * (x - k)) =
      (1 - (x - k)) * (s * a k) + (x - k) * (s * a (k+1)) := by ring
  rw [e]
  exact pos_comb h0 h1 (by linarith) (by linarith)

theorem seg_of_mem {N : ℕ} (hN : 0 < N) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ N) :
    ∃ k < N, (k : ℝ) ≤ x ∧ x ≤ k + 1 := by
  by_cases h : ⌊x⌋₊ < N
  · exact ⟨⌊x⌋₊, h, Nat.floor_le h0, (Nat.lt_floor_add_one x).le⟩
  · have c : ((N - 1 : ℕ) : ℝ) = N - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    have big : (N : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast (not_lt.1 h)
    have fl := Nat.floor_le h0
    refine ⟨N - 1, by omega, ?_, ?_⟩ <;> rw [c] <;> linarith

/-- A sequence with one sign change interpolates to a curve with one zero,
where it changes sign. -/
theorem pl_cross (a : ℕ → ℝ) {N k₀ : ℕ} (hk : k₀ < N) (s : ℝ)
    (before : ∀ k ≤ k₀, 0 < s * a k) (after : ∀ k, k₀ < k → k ≤ N → 0 < -s * a k) :
    ∃ x₀ : ℝ, (k₀ : ℝ) < x₀ ∧ x₀ < k₀ + 1 ∧ pl a N x₀ = 0 ∧
      ∀ x, x ≠ x₀ → 0 < -s * (x - x₀) * pl a N x := by
  have hA : 0 < s * a k₀ := before k₀ le_rfl
  have hB : 0 < -s * a (k₀+1) := after (k₀+1) (by omega) (by omega)
  have hD : 0 < s * a k₀ - s * a (k₀+1) := by linarith
  have hs : s ≠ 0 := by
    rintro rfl
    simp at hA
  set t := s * a k₀ / (s * a k₀ - s * a (k₀+1)) with ht
  have t0 : 0 < t := div_pos hA hD
  have t1 : t < 1 := (div_lt_one hD).2 (by linarith)
  have key : t * (s * a k₀ - s * a (k₀+1)) = s * a k₀ := div_mul_cancel₀ _ hD.ne'
  have z' : s * (a k₀ + (a (k₀+1) - a k₀) * t) = 0 := by linear_combination -key
  have z : a k₀ + (a (k₀+1) - a k₀) * t = 0 := (mul_eq_zero.1 z').resolve_left hs
  refine ⟨k₀ + t, by linarith, by linarith, ?_, ?_⟩
  · rw [pl_seg a hk (by linarith) (by linarith)]
    rw [show (k₀ : ℝ) + t - k₀ = t by ring]
    exact z
  intro x hx
  have flip (p : ℝ) : -s * (x - (k₀ + t)) * p = ((k₀ + t) - x) * (s * p) := by ring
  have flop (p : ℝ) : -s * (x - (k₀ + t)) * p = (x - (k₀ + t)) * (-s * p) := by ring
  have cN : (k₀ : ℝ) + 1 ≤ N := by exact_mod_cast hk
  by_cases l : x < 0
  · rw [pl_left a N l.le, flip]
    have : (0 : ℝ) ≤ k₀ := Nat.cast_nonneg _
    exact mul_pos (by linarith) (before 0 (Nat.zero_le _))
  by_cases r : (N : ℝ) < x
  · rw [pl_right a N r.le, flop]
    exact mul_pos (by linarith) (after N hk le_rfl)
  obtain ⟨k, kN, kx, xk⟩ := seg_of_mem (by omega) (not_lt.1 l) (not_lt.1 r)
  rcases lt_trichotomy k k₀ with c | rfl | c
  · rw [flip]
    have ck : (k : ℝ) + 1 ≤ k₀ := by exact_mod_cast c
    exact mul_pos (by linarith) (pl_pos_seg a kN kx xk s (before k c.le) (before (k+1) c))
  · rw [pl_seg a kN kx xk]
    have e : a k + (a (k+1) - a k) * (x - k) = (a (k+1) - a k) * (x - (k + t)) := by
      linear_combination z
    rw [e]
    have e' : -s * (x - (k + t)) * ((a (k+1) - a k) * (x - (k + t))) =
        (s * a k - s * a (k+1)) * (x - (k + t)) ^ 2 := by ring
    rw [e']
    exact mul_pos hD (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hx))))
  · rw [flop]
    have ck : (k₀ : ℝ) + 1 ≤ k := by exact_mod_cast c
    exact mul_pos (by linarith)
      (pl_pos_seg a kN kx xk (-s) (after k c kN.le) (after (k+1) (by omega) kN))

/-! ## The wiring diagram -/

/-- Adjacent transpositions, by position from the top (0 = top). -/
def word : List ℕ :=
  [1, 0, 2, 1, 0, 3, 4, 3, 2, 1, 6, 5, 4, 3, 2, 1, 0, 4, 3, 5, 6, 5, 4, 3, 2, 1, 2, 3]

def swapAt (l : List ℕ) (p : ℕ) : List ℕ := (l.set p (l.getD (p+1) 0)).set (p+1) (l.getD p 0)

/-- Wires from top to bottom after the first `k` swaps. -/
def perm (k : ℕ) : List ℕ := (word.take k).foldl swapAt [1, 2, 3, 4, 5, 6, 7, 8]

/-- Height of wire `i` after `k` swaps: `8` at the top, `1` at the bottom. -/
def lev (k i : ℕ) : ℤ := 8 - ((perm k).findIdx (· == i) : ℤ)

/-- Wire `i`: heights interpolated over the swap steps `0, …, 28`. -/
def wire (i : ℕ) : C(ℝ, ℝ) := pl (fun k => (lev k i : ℝ)) 28

/-- The step during which wires `i < j` swap. -/
def sw (i j : ℕ) : ℕ := ((List.range 28).find? fun k => decide (lev (k+1) i < lev (k+1) j)).getD 0

def checkPair (i j : ℕ) : Bool :=
  decide (sw i j < 28) && (List.range 29).all fun k =>
    (decide (k ≤ sw i j) && decide (lev k j < lev k i)) ||
      (decide (sw i j < k) && decide (lev k i < lev k j))

def allPairs : Bool :=
  (List.range 9).all fun i => (List.range 9).all fun j =>
    !(decide (1 ≤ i) && decide (i < j)) || checkPair i j

theorem allPairs_eq : allPairs = true := by decide +kernel

theorem pair_facts {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ 8) :
    sw i j < 28 ∧ ∀ k ≤ 28, (k ≤ sw i j → lev k j < lev k i) ∧ (sw i j < k → lev k i < lev k j) := by
  have h := allPairs_eq
  simp only [allPairs, List.all_eq_true, List.mem_range] at h
  have h := h i (by omega) j (by omega)
  simp only [hi, hij, decide_true, Bool.and_self, Bool.not_true, Bool.false_or] at h
  simp only [checkPair, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true] at h
  refine ⟨h.1, fun k hk => ⟨fun a => ?_, fun b => ?_⟩⟩
  · rcases h.2 k (by omega) with u | u
    · exact u.2
    · omega
  · rcases h.2 k (by omega) with u | u
    · omega
    · exact u.2

/-- Two wires meet at exactly one abscissa, inside their swap step, and cross there. -/
theorem wire_cross {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ 8) :
    ∃ x₀ : ℝ, (sw i j : ℝ) < x₀ ∧ x₀ < sw i j + 1 ∧ wire i x₀ = wire j x₀ ∧
      ∀ x, x ≠ x₀ → 0 < (x - x₀) * (wire j x - wire i x) := by
  obtain ⟨lt, facts⟩ := pair_facts hi hij hj
  have e (x : ℝ) : wire j x - wire i x = pl (fun k => (lev k j : ℝ) - lev k i) 28 x :=
    pl_sub _ _ _ x
  obtain ⟨x₀, a, b, z, pos⟩ := pl_cross (fun k => (lev k j : ℝ) - lev k i) lt (-1)
    (fun k hk => by
      have := (facts k (by omega)).1 hk
      have : (lev k j : ℝ) < lev k i := by exact_mod_cast this
      linarith)
    (fun k hk hk' => by
      have := (facts k hk').2 hk
      have : (lev k i : ℝ) < lev k j := by exact_mod_cast this
      linarith)
  refine ⟨x₀, a, b, ?_, fun x hx => ?_⟩
  · have := e x₀
    rw [z] at this
    linarith
  · have := pos x hx
    rw [e x]
    simpa using this

theorem wire_meet {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ 8) {x : ℝ}
    (hx : wire i x = wire j x) : (sw i j : ℝ) < x ∧ x < sw i j + 1 := by
  obtain ⟨x₀, a, b, _, pos⟩ := wire_cross hi hij hj
  by_cases h : x = x₀
  · subst h
    exact ⟨a, b⟩
  · have := pos x h
    rw [hx, sub_self, mul_zero] at this
    exact absurd this (lt_irrefl 0)

def checkChi : Bool :=
  (List.range 9).all fun i => (List.range 9).all fun j => (List.range 9).all fun k =>
    !(decide (1 ≤ i) && decide (i < j) && decide (j < k)) ||
      (Table.chi i j k == decide (sw i j < sw j k) && sw i j != sw j k)

theorem checkChi_eq : checkChi = true := by decide +kernel

/-- The wires realize the appendix orientations: `χ(i,j,k) = +` exactly when
the crossing of `i, j` is left of the crossing of `j, k`. -/
theorem ringel_chi {i j k : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjk : j < k) (hk : k ≤ 8)
    {x y : ℝ} (hx : wire i x = wire j x) (hy : wire j y = wire k y) :
    Table.chi i j k = true ↔ x < y := by
  have h := checkChi_eq
  simp only [checkChi, List.all_eq_true, List.mem_range] at h
  have h := h i (by omega) j (by omega) k (by omega)
  simp only [hi, hij, hjk, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨c, d⟩ := h
  have mx := wire_meet hi hij (by omega) hx
  have my := wire_meet (by omega) hjk hk hy
  rw [c, decide_eq_true_iff]
  constructor
  · intro l
    have : (sw i j : ℝ) + 1 ≤ sw j k := by exact_mod_cast l
    linarith
  · intro l
    by_contra g
    have g : sw j k < sw i j := by omega
    have : (sw j k : ℝ) + 1 ≤ sw i j := by exact_mod_cast g
    linarith

/-- On the left tail the wires are ordered by index (`χ(0,i,j) = +`). -/
theorem left_order {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ 8) {x : ℝ} (hx : x ≤ 0) :
    wire j x < wire i x := by
  obtain ⟨_, facts⟩ := pair_facts hi hij hj
  simp only [wire, pl_left _ _ hx]
  exact_mod_cast (facts 0 (by omega)).1 (Nat.zero_le _)

/-! ## The twelve cells -/

def kv (v : ℕ) : ℕ := [0, 0, 0, 0, 6, 13, 20, 2, 19, 10, 25, 28].getD v 0
def hv (v : ℕ) : ℤ := [8, 0, 1, 6, 4, 3, 2, 7, 4, 6, 5, 4].getD v 0

/-- The point representing string `v`. -/
def point (v : ℕ) : ℝ × ℝ := ((kv v : ℝ), (hv v : ℝ) + 1 / 2)

def checkCells : Bool :=
  (List.range 12).all fun v => decide (kv v ≤ 28) && (List.range 8).all fun i =>
    Table.sign v (i+1) == decide (lev (kv v) (i+1) ≤ hv v)

theorem checkCells_eq : checkCells = true := by decide +kernel

/-- Every prescribed string is the sign vector of its point; `+` means above. -/
theorem ringel_cells {v i : ℕ} (hv' : v < 12) (hi : 1 ≤ i) (hi' : i ≤ 8) :
    Table.sign v i = decide (wire i (point v).1 < (point v).2) := by
  have h := checkCells_eq
  simp only [checkCells, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨kle, cells⟩ := h v hv'
  have c := cells (i - 1) (by omega)
  rw [show i - 1 + 1 = i by omega] at c
  rw [c, point, wire, pl_nat _ kle]
  apply decide_eq_decide.mpr
  constructor
  · intro l
    have : (lev (kv v) i : ℝ) ≤ hv v := by exact_mod_cast l
    linarith
  · intro l
    have : (lev (kv v) i : ℝ) < ((hv v + 1 : ℤ) : ℝ) := by push_cast; linarith
    have : lev (kv v) i < hv v + 1 := by exact_mod_cast this
    omega

end MRCN.Ringel
