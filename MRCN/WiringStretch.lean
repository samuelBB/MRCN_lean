import MRCN.WiringSnap
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Straight lines drawing a raw wiring diagram

Wire `i` is drawn as the non-vertical line `y = slope i * x + icept i`. The
diagram's events happen at strictly increasing sweep times. Snapshot `s` is
the rank map after the first `s` letters of the word, and it must give the
vertical order of the lines at every abscissa strictly between the `s`th and
the `s+1`st event times (before all events for `s = 0`, after all for
`s = n choose 2`). Positions count from the bottom, matching `Sweep.below`.

Since only the pair exchanged at an event changes order there, and two lines
meet at most once, such lines form a simple arrangement whose left-to-right
crossing sequence is the word: this is the paper's stretching of the labeled
wiring diagram, oriented left to right.
-/

set_option autoImplicit false
namespace MRCN.Arrangement.Sweep.Raw
open Finset

variable {n : ℕ}

/-- Rank snapshot after the first `s` letters. -/
def snap (D : Diagram n) (s : ℕ) : Fin n ≃ Fin n := run D.initial (D.word.take s)

theorem snap_zero (D : Diagram n) : snap D 0 = D.initial := rfl

theorem snap_before (D : Diagram n) (e : Event n) : snap D e.val = D.before e := rfl

theorem snap_after (D : Diagram n) (e : Event n) : snap D (e.val + 1) = D.after e := rfl

/-- `x` lies strictly after the first `s` events and strictly before the rest. -/
def Inside (time : Event n → ℝ) (s : ℕ) (x : ℝ) : Prop :=
  (∀ e : Event n, e.val < s → time e < x) ∧ (∀ e : Event n, s ≤ e.val → x < time e)

/-- Straight lines drawing the raw diagram `D`. -/
structure Stretch (D : Diagram n) where
  slope : Fin n → ℝ
  icept : Fin n → ℝ
  time : Event n → ℝ
  mono : StrictMono time
  order : ∀ (s : ℕ) (x : ℝ), Inside time s x →
    ∀ i j, snap D s i < snap D s j → slope i * x + icept i < slope j * x + icept j

namespace Stretch
variable {D : Diagram n} (S : Stretch D)

/-- Height of line `i` at abscissa `x`. -/
def y (i : Fin n) (x : ℝ) : ℝ := S.slope i * x + S.icept i

theorem lt_of_rank {s : ℕ} {x : ℝ} (hx : Inside S.time s x) {i j : Fin n}
    (h : snap D s i < snap D s j) : S.y i x < S.y j x :=
  S.order s x hx i j h

/-- Every gap between consecutive events, and both unbounded ends, is nonempty. -/
theorem exists_inside {s : ℕ} (hs : s ≤ n.choose 2) : ∃ x, Inside S.time s x := by
  rcases Nat.eq_zero_or_pos s with rfl | pos
  · rcases Nat.eq_zero_or_pos (n.choose 2) with z | npos
    · refine ⟨0, fun e h => absurd h (Nat.not_lt_zero _), fun e _ => ?_⟩
      have := e.isLt
      omega
    · refine ⟨S.time ⟨0, npos⟩ - 1, fun e h => absurd h (Nat.not_lt_zero _), fun e _ => ?_⟩
      have a := S.mono.monotone (show (⟨0, npos⟩ : Event n) ≤ e from
        Fin.le_def.2 (Nat.zero_le _))
      linarith
  · have i0 : s - 1 < n.choose 2 := by omega
    rcases lt_or_eq_of_le hs with lt | eq
    · have b := S.mono (show (⟨s - 1, i0⟩ : Event n) < ⟨s, lt⟩ from
        Fin.lt_def.2 (by show s - 1 < s; omega))
      refine ⟨(S.time ⟨s - 1, i0⟩ + S.time ⟨s, lt⟩) / 2, fun e h => ?_, fun e h => ?_⟩
      · have a := S.mono.monotone (show e ≤ ⟨s - 1, i0⟩ from
          Fin.le_def.2 (by show e.val ≤ s - 1; omega))
        linarith
      · have a := S.mono.monotone (show (⟨s, lt⟩ : Event n) ≤ e from
          Fin.le_def.2 (by show s ≤ e.val; omega))
        linarith
    · refine ⟨S.time ⟨s - 1, i0⟩ + 1, fun e h => ?_, fun e h => ?_⟩
      · have a := S.mono.monotone (show e ≤ ⟨s - 1, i0⟩ from
          Fin.le_def.2 (by show e.val ≤ s - 1; omega))
        linarith
      · have := e.isLt
        omega

/-- Just before event `e` its lower wire is below its upper wire, and just
after it the two have exchanged. -/
theorem flip (e : Event n) :
    (∃ x, Inside S.time e.val x ∧ S.y (D.lo e) x < S.y (D.hi e) x) ∧
    (∃ x, Inside S.time (e.val + 1) x ∧ S.y (D.hi e) x < S.y (D.lo e) x) := by
  constructor
  · obtain ⟨x, hx⟩ := S.exists_inside (s := e.val) e.isLt.le
    refine ⟨x, hx, S.lt_of_rank hx ?_⟩
    rw [snap_before]
    have h := D.hit e
    unfold Hits at h
    rw [Fin.lt_def]
    omega
  · obtain ⟨x, hx⟩ := S.exists_inside (s := e.val + 1) e.isLt
    exact ⟨x, hx, S.lt_of_rank hx (by rw [snap_after]; exact D.swapped e)⟩

theorem le_of_rank {s : ℕ} {x : ℝ} (hx : Inside S.time s x) {i j : Fin n}
    (h : (snap D s i).val ≤ (snap D s j).val) : S.y i x ≤ S.y j x := by
  rcases Nat.lt_or_eq_of_le h with lt | eq
  · exact (S.lt_of_rank hx (Fin.lt_def.2 lt)).le
  · rw [(snap D s).injective (Fin.ext eq)]

/-- At an abscissa inside gap `s`, some height separates the lines at the
`c` lowest positions from the others, avoiding every line. -/
theorem cut {s : ℕ} {x : ℝ} (hx : Inside S.time s x) (c : ℕ) :
    ∃ y, ∀ i, (S.y i x < y ↔ (snap D s i).val < c) ∧ S.y i x ≠ y := by
  have bound : ∀ i, |S.y i x| ≤ ∑ j, |S.y j x| := fun i =>
    single_le_sum (fun j _ => abs_nonneg (S.y j x)) (mem_univ i)
  rcases Nat.eq_zero_or_pos c with rfl | cpos
  · refine ⟨-(∑ j, |S.y j x|) - 1, fun i => ?_⟩
    have a := bound i
    have b := neg_abs_le (S.y i x)
    exact ⟨iff_of_false (by linarith) (Nat.not_lt_zero _), (by linarith : -(∑ j, |S.y j x|) - 1 < S.y i x).ne'⟩
  rcases le_or_gt n c with big | small
  · refine ⟨(∑ j, |S.y j x|) + 1, fun i => ?_⟩
    have a := bound i
    have b := le_abs_self (S.y i x)
    have c' := (snap D s i).isLt
    exact ⟨iff_of_true (by linarith) (by omega), (by linarith : S.y i x < (∑ j, |S.y j x|) + 1).ne⟩
  obtain ⟨lo, hlo⟩ : ∃ lo, (snap D s lo).val = c - 1 :=
    ⟨(snap D s).symm ⟨c - 1, by omega⟩, by simp⟩
  obtain ⟨hi, hhi⟩ : ∃ hi, (snap D s hi).val = c :=
    ⟨(snap D s).symm ⟨c, small⟩, by simp⟩
  have gap : S.y lo x < S.y hi x := S.lt_of_rank hx (by rw [Fin.lt_def, hlo, hhi]; omega)
  refine ⟨(S.y lo x + S.y hi x) / 2, fun i => ?_⟩
  by_cases hc : (snap D s i).val < c
  · have a := S.le_of_rank hx (i := i) (j := lo) (by rw [hlo]; omega)
    exact ⟨iff_of_true (by linarith) hc, (by linarith : S.y i x < (S.y lo x + S.y hi x) / 2).ne⟩
  · have a := S.le_of_rank hx (i := hi) (j := i) (by rw [hhi]; omega)
    exact ⟨iff_of_false (by linarith) hc, (by linarith : (S.y lo x + S.y hi x) / 2 < S.y i x).ne'⟩

/-- Every snapshot cell of the diagram contains a point off all lines, with
the prescribed lines below it. -/
theorem point (top : Fin n → Bool) (v : Cell n) :
    ∃ z : Pt, ∀ i, (S.y i z.1 < z.2 ↔ below (D.wiring top) v i = true) ∧ S.y i z.1 ≠ z.2 := by
  cases v with
  | inl k =>
    obtain ⟨x, hx⟩ := S.exists_inside (s := 0) (Nat.zero_le _)
    obtain ⟨y, hy⟩ := S.cut hx k.val
    refine ⟨(x, y), fun i => ?_⟩
    show (S.y i x < y ↔ decide ((D.initial i).val < k.val) = true) ∧ S.y i x ≠ y
    rw [(hy i).1, snap_zero, decide_eq_true_iff]
    exact ⟨Iff.rfl, (hy i).2⟩
  | inr e =>
    obtain ⟨x, hx⟩ := S.exists_inside (s := e.val + 1) e.isLt
    obtain ⟨y, hy⟩ := S.cut hx ((D.after e (D.hi e)).val + 1)
    refine ⟨(x, y), fun i => ?_⟩
    show (S.y i x < y ↔ decide (D.after e i ≤ D.after e (D.hi e)) = true) ∧ S.y i x ≠ y
    rw [(hy i).1, snap_after, decide_eq_true_iff, Fin.le_def]
    exact ⟨by omega, (hy i).2⟩

/-- Line `i` as a form, positive on the side marked by `top i`. -/
def form (top : Fin n → Bool) (i : Fin n) : Form :=
  if top i then ⟨-S.slope i, 1, -S.icept i⟩ else ⟨S.slope i, -1, S.icept i⟩

theorem form_val (top : Fin n → Bool) (i : Fin n) (p : Pt) :
    (S.form top i).val p = if top i then p.2 - S.y i p.1 else S.y i p.1 - p.2 := by
  unfold form
  split_ifs <;> simp only [Form.val, y] <;> ring

/-- The drawing realizes the marked snapshot sign table. -/
theorem realizes (top : Fin n → Bool) : fits (table (D.wiring top)) (S.form top) := by
  choose z hz using S.point top
  refine ⟨z, fun v i => ?_⟩
  obtain ⟨hiff, hne⟩ := hz v i
  have up : below (D.wiring top) v i = true → S.y i (z v).1 < (z v).2 := hiff.2
  have down : below (D.wiring top) v i = false → (z v).2 < S.y i (z v).1 := fun h =>
    lt_of_le_of_ne (not_lt.1 fun l => by simp [hiff.1 l] at h) hne.symm
  rw [form_val]
  show Strict (below (D.wiring top) v i == top i) _
  cases hb : below (D.wiring top) v i <;> cases ht : top i <;> simp [Strict] <;>
    first | linarith [up hb] | linarith [down hb]

/-- Equality of the marked tope system with that of the drawn lines. -/
theorem topes_eq (top : Fin n → Bool) :
    homogeneous (S.form top) = topes (patterns (table (D.wiring top))) :=
  ((complete (D.wiring top)).projective (S.form top)).1 (S.realizes top)

include S in
/-- A straight drawing of a raw diagram reaches the straight crossing
threshold of its bipolarized encoding, for every choice of marked sides. -/
theorem threshold [NeZero n] (top : Fin n → Bool) :
    let W := rows (table (D.wiring top)) (upper n)
    target W ≤ (Split.opt Split.straight (Graph.ends W (.inr true) (.inr false)) : ℝ) :=
  (maximum_iff (D.wiring top)).1 ⟨_, S.topes_eq top⟩

end Stretch
end MRCN.Arrangement.Sweep.Raw
