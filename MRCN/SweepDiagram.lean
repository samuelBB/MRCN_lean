import MRCN.SweepLines
import Mathlib.Data.Finset.Sort

/-!
# Every generic family of lines draws a raw wiring diagram

A family of lines is generic when slopes are distinct and distinct pairs
meet at distinct abscissae. Its `n choose 2` meeting abscissae, in increasing
order, are the event times. Sweeping a point between consecutive times, the
rank permutation changes by one adjacent exchange per event (`rho_flip`), so
the exchanged positions form the word of a raw diagram `diagram L G` whose
snapshots are the vertical orders of the lines (`snap_eq`). Each pair is
exchanged exactly once, which gives the reversal law, and the lines are a
`Stretch` of that diagram (`stretch`). Hence a generic straight drawing
always yields a raw diagram that meets the crossing threshold
(`sweep_threshold`).
-/

set_option autoImplicit false
noncomputable section
namespace MRCN.Arrangement.Sweep.Raw
open Finset

variable {n : ℕ}

theorem inside_exists (time : Event n → ℝ) (mono : StrictMono time) {s : ℕ}
    (hs : s ≤ n.choose 2) : ∃ x, Inside time s x := by
  rcases Nat.eq_zero_or_pos s with rfl | pos
  · rcases Nat.eq_zero_or_pos (n.choose 2) with z | npos
    · refine ⟨0, fun e h => absurd h (Nat.not_lt_zero _), fun e _ => ?_⟩
      have := e.isLt
      omega
    · refine ⟨time ⟨0, npos⟩ - 1, fun e h => absurd h (Nat.not_lt_zero _), fun e _ => ?_⟩
      have a := mono.monotone (show (⟨0, npos⟩ : Event n) ≤ e from
        Fin.le_def.2 (Nat.zero_le _))
      linarith
  · have i0 : s - 1 < n.choose 2 := by omega
    rcases lt_or_eq_of_le hs with lt | eq
    · have b := mono (show (⟨s - 1, i0⟩ : Event n) < ⟨s, lt⟩ from
        Fin.lt_def.2 (by show s - 1 < s; omega))
      refine ⟨(time ⟨s - 1, i0⟩ + time ⟨s, lt⟩) / 2, fun e h => ?_, fun e h => ?_⟩
      · have a := mono.monotone (show e ≤ ⟨s - 1, i0⟩ from
          Fin.le_def.2 (by show e.val ≤ s - 1; omega))
        linarith
      · have a := mono.monotone (show (⟨s, lt⟩ : Event n) ≤ e from
          Fin.le_def.2 (by show s ≤ e.val; omega))
        linarith
    · refine ⟨time ⟨s - 1, i0⟩ + 1, fun e h => ?_, fun e h => ?_⟩
      · have a := mono.monotone (show e ≤ ⟨s - 1, i0⟩ from
          Fin.le_def.2 (by show e.val ≤ s - 1; omega))
        linarith
      · have := e.isLt
        omega

namespace Lines
variable (L : Lines n)

/-- Distinct slopes, and distinct pairs meet at distinct abscissae. -/
structure Generic : Prop where
  slope : Function.Injective L.slope
  cross : ∀ a b a' b' : Fin n, a < b → a' < b' → L.cx a b = L.cx a' b' → a = a' ∧ b = b'

variable {L} (G : L.Generic)

/-- All meeting abscissae. -/
def times (L : Lines n) : Finset ℝ := (pairs n).image fun z => L.cx z.1 z.2

include G in
theorem card_times : (times L).card = n.choose 2 := by
  unfold times
  rw [card_image_of_injOn, card_pairs]
  intro z hz z' hz' e
  simp only [pairs, coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hz hz'
  obtain ⟨a, b⟩ := G.cross _ _ _ _ hz hz' e
  exact Prod.ext a b

/-- Event times: the meeting abscissae in increasing order. -/
def time (e : Event n) : ℝ := (times L).orderEmbOfFin (card_times G) e

theorem time_mono : StrictMono (time G) := ((times L).orderEmbOfFin (card_times G)).strictMono

theorem cx_mem {a b : Fin n} (h : a ≠ b) : L.cx a b ∈ times L := by
  rcases lt_or_gt_of_ne h with lt | gt
  · exact mem_image_of_mem (fun z : Fin n × Fin n => L.cx z.1 z.2)
      (show (a, b) ∈ pairs n by simp [pairs, lt])
  · rw [cx_comm]
    exact mem_image_of_mem (fun z : Fin n × Fin n => L.cx z.1 z.2)
      (show (b, a) ∈ pairs n by simp [pairs, gt])

theorem exists_time {c : ℝ} (h : c ∈ times L) : ∃ e, time G e = c := by
  have : c ∈ Set.range ((times L).orderEmbOfFin (card_times G)) := by
    rw [range_orderEmbOfFin]
    exact h
  exact this

include G in
theorem slope_ne {a b : Fin n} (h : a ≠ b) : L.slope a ≠ L.slope b := fun e => h (G.slope e)

/-- No meeting abscissa lies strictly between two points of one gap. -/
theorem not_between {s : ℕ} {x x' c : ℝ} (hx : Inside (time G) s x) (hx' : Inside (time G) s x')
    (hc : c ∈ times L) (a : x < c) (b : c < x') : False := by
  obtain ⟨e, rfl⟩ := exists_time G hc
  by_cases h : e.val < s
  · linarith [hx.1 e h]
  · linarith [hx'.2 e (not_lt.1 h)]

theorem good_of_inside {s : ℕ} {x : ℝ} (hx : Inside (time G) s x) : L.Good x := by
  intro a b h e
  have hc := (L.meet_iff (slope_ne G h) x).1 e
  obtain ⟨t, ht⟩ := exists_time G (cx_mem (L := L) h)
  rw [← hc] at ht
  subst ht
  by_cases h' : t.val < s
  · exact lt_irrefl _ (hx.1 t h')
  · exact lt_irrefl _ (hx.2 t (not_lt.1 h'))

/-- Two points of one gap see the lines in the same order. -/
theorem same_order {s : ℕ} {x x' : ℝ} (hx : Inside (time G) s x) (hx' : Inside (time G) s x')
    {a b : Fin n} (h : L.y a x < L.y b x) : L.y a x' < L.y b x' := by
  have ab : a ≠ b := by rintro rfl; exact lt_irrefl _ h
  by_contra c
  have c' : L.y b x' < L.y a x' :=
    lt_of_le_of_ne (not_lt.1 c) (good_of_inside G hx' b a ab.symm)
  rcases lt_trichotomy x x' with lt | rfl | gt
  · obtain ⟨u, v⟩ := L.flip_between (slope_ne G ab) lt h c'
    exact not_between G hx hx' (cx_mem ab) u v
  · exact c h
  · obtain ⟨u, v⟩ := L.flip_between (slope_ne G ab.symm) gt c' h
    rw [cx_comm] at u v
    exact not_between G hx' hx (cx_mem ab) u v

include G in
/-- A pair meeting strictly between two points changes order there. -/
theorem crosses {a b : Fin n} (ab : a ≠ b) {x x' : ℝ} (u : x < L.cx a b) (v : L.cx a b < x')
    (h : L.y a x < L.y b x) : L.y b x' < L.y a x' := by
  have hs := slope_ne G ab
  have e := L.diff_eq hs x
  have e' := L.diff_eq hs x'
  have d : 0 < L.slope a - L.slope b := by
    by_contra hd
    push_neg at hd
    nlinarith
  nlinarith

/-- Sample abscissa in gap `s`. -/
def pt (s : ℕ) : ℝ :=
  if h : s ≤ n.choose 2 then Classical.choose (inside_exists (time G) (time_mono G) h) else 0

theorem pt_inside {s : ℕ} (h : s ≤ n.choose 2) : Inside (time G) s (pt G s) := by
  unfold pt
  rw [dif_pos h]
  exact Classical.choose_spec (inside_exists (time G) (time_mono G) h)

theorem pt_good {s : ℕ} (h : s ≤ n.choose 2) : L.Good (pt G s) := good_of_inside G (pt_inside G h)

/-- Between gaps `s` and `s+1` exactly one pair changes order. -/
theorem onlyFlip_exists (e : Event n) :
    ∃ i j, L.OnlyFlip (pt G e.val) (pt G (e.val + 1)) i j := by
  have h0 : e.val ≤ n.choose 2 := e.isLt.le
  have h1 : e.val + 1 ≤ n.choose 2 := e.isLt
  have I0 := pt_inside G h0
  have I1 := pt_inside G h1
  obtain ⟨z, hz, hze⟩ := mem_image.1 (orderEmbOfFin_mem (times L) (card_times G) e)
  simp only [pairs, mem_filter, mem_univ, true_and] at hz
  have u : pt G e.val < L.cx z.1 z.2 := by
    rw [hze]
    exact I0.2 e le_rfl
  have v : L.cx z.1 z.2 < pt G (e.val + 1) := by
    rw [hze]
    exact I1.1 e (Nat.lt_succ_self _)
  have hne : z.1 ≠ z.2 := ne_of_lt hz
  -- every pair meeting in the gap is `z`
  have only : ∀ a b, a ≠ b → pt G e.val < L.cx a b → L.cx a b < pt G (e.val + 1) →
      (a = z.1 ∧ b = z.2) ∨ (a = z.2 ∧ b = z.1) := by
    intro a b ab ha hb
    obtain ⟨t, ht⟩ := exists_time G (cx_mem (L := L) ab)
    have te : t = e := by
      rcases lt_trichotomy t.val e.val with lt | eq | gt
      · exact absurd (I0.1 t lt) (by rw [ht]; exact not_lt.2 ha.le)
      · exact Fin.ext eq
      · exact absurd (I1.2 t gt) (by rw [ht]; exact not_lt.2 hb.le)
    subst te
    have hc : L.cx a b = L.cx z.1 z.2 := ht.symm.trans hze.symm
    rcases lt_or_gt_of_ne ab with lt | gt
    · exact Or.inl (G.cross _ _ _ _ lt hz hc)
    · rw [cx_comm] at hc
      obtain ⟨p, q⟩ := G.cross _ _ _ _ gt hz hc
      exact Or.inr ⟨q, p⟩
  have g0 := pt_good G h0
  have g1 := pt_good G h1
  have keep : ∀ a b, a ≠ b → ¬((a = z.1 ∧ b = z.2) ∨ (a = z.2 ∧ b = z.1)) →
      (L.y a (pt G e.val) < L.y b (pt G e.val) ↔ L.y a (pt G (e.val + 1)) < L.y b (pt G (e.val + 1))) := by
    intro a b ab np
    have lt01 : pt G e.val < pt G (e.val + 1) := u.trans v
    constructor
    · intro h
      by_contra c
      have c' := lt_of_le_of_ne (not_lt.1 c) (g1 b a ab.symm)
      obtain ⟨p, q⟩ := L.flip_between (slope_ne G ab) lt01 h c'
      exact np (only a b ab p q)
    · intro h
      by_contra c
      have c' := lt_of_le_of_ne (not_lt.1 c) (g0 b a ab.symm)
      obtain ⟨p, q⟩ := L.flip_between (slope_ne G ab.symm) lt01 c' h
      rw [cx_comm] at p q
      exact np (only a b ab p q)
  rcases lt_or_gt_of_ne (g0 z.1 z.2 hne) with lo | hi
  · exact ⟨z.1, z.2, hne, lo, crosses G hne u v lo, keep⟩
  · rw [cx_comm] at u v
    refine ⟨z.2, z.1, hne.symm, hi, crosses G hne.symm u v hi, fun a b ab np => keep a b ab ?_⟩
    tauto

/-- The exchanged position at event `e`. -/
def letter (e : Event n) : Pos n :=
  pos (Classical.choose_spec (Classical.choose_spec (onlyFlip_exists G e)))
    (pt_good G e.isLt.le) (pt_good G e.isLt)

def word : List (Pos n) := List.ofFn (letter G)

theorem run_take {s : ℕ} (h : s ≤ n.choose 2) :
    run (L.rho (pt G 0) (pt_good G (Nat.zero_le _))) ((word G).take s) = L.rho (pt G s) (pt_good G h) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have hs : s < n.choose 2 := h
    rw [List.take_succ, run_append, ih hs.le]
    have get : (word G)[s]? = some (letter G ⟨s, hs⟩) := by
      simp [word, hs]
    rw [get]
    exact (rho_flip (Classical.choose_spec (Classical.choose_spec (onlyFlip_exists G ⟨s, hs⟩)))
      (pt_good G hs.le) (pt_good G hs)).symm

theorem word_length : (word G).length = n.choose 2 := List.length_ofFn

/-- The raw wiring diagram drawn by a generic family of lines. -/
def diagram : Diagram n where
  initial := L.rho (pt G 0) (pt_good G (Nat.zero_le _))
  word := word G
  length := word_length G
  reverses := by
    intro i j ij
    have full := run_take G (s := n.choose 2) le_rfl
    rw [List.take_of_length_le (word_length G).le] at full
    rw [full, rho_lt_iff, rho_lt_iff]
    have I0 := pt_inside G (Nat.zero_le (n.choose 2))
    have I1 := pt_inside G (le_refl (n.choose 2))
    obtain ⟨t, ht⟩ := exists_time G (cx_mem (L := L) ij)
    have u : pt G 0 < L.cx i j := ht ▸ I0.2 t (Nat.zero_le _)
    have v : L.cx i j < pt G (n.choose 2) := ht ▸ I1.1 t t.isLt
    constructor
    · intro h
      by_contra c
      have c' := lt_of_le_of_ne (not_lt.1 c) (pt_good G (Nat.zero_le _) i j ij)
      exact lt_asymm h (crosses G ij u v c')
    · intro h
      rw [cx_comm] at u v
      exact crosses G ij.symm u v h

theorem snap_eq {s : ℕ} (h : s ≤ n.choose 2) : snap (diagram G) s = L.rho (pt G s) (pt_good G h) :=
  run_take G h

/-- The lines are a straight drawing of the diagram they sweep out. -/
def stretch : Stretch (diagram G) where
  slope := L.slope
  icept := L.icept
  time := time G
  mono := time_mono G
  order := by
    intro s x hx i j hij
    have hm : min s (n.choose 2) ≤ n.choose 2 := min_le_right _ _
    have snap_min : snap (diagram G) s = snap (diagram G) (min s (n.choose 2)) := by
      unfold snap
      rcases le_total s (n.choose 2) with le | le
      · rw [min_eq_left le]
      · have hl : (diagram G).word.length = n.choose 2 := word_length G
        rw [min_eq_right le, List.take_of_length_le (by rw [hl]; exact le),
          List.take_of_length_le hl.le]
    have hx' : Inside (time G) (min s (n.choose 2)) x := by
      refine ⟨fun e he => hx.1 e (lt_of_lt_of_le he (min_le_left _ _)), fun e he => hx.2 e ?_⟩
      rcases le_total s (n.choose 2) with le | le
      · rwa [min_eq_left le] at he
      · rw [min_eq_right le] at he
        exact absurd e.isLt (not_lt.2 he)
    rw [snap_min, snap_eq G hm, rho_lt_iff] at hij
    exact same_order G (pt_inside G hm) hx' hij

/-- A generic straight drawing gives a raw diagram that meets the threshold. -/
theorem sweep_threshold [NeZero n] (top : Fin n → Bool) :
    let W := rows (table ((diagram G).wiring top)) (upper n)
    target W ≤ (Split.opt Split.straight (Graph.ends W (.inr true) (.inr false)) : ℝ) :=
  (stretch G).threshold top

end Lines
end MRCN.Arrangement.Sweep.Raw
