import MRCN.Poles
import Mathlib.Algebra.BigOperators.Fin

/-!
# Bounded incidence: the three geometric tests (Lemma C.2, soundness side)

Lemma C.2 replaces a sidedness specification by one with few signs per row,
using three kinds of tests. This file proves that each test forces what the
paper says it does.

* `read_line`: proper crossings `AB × P⁺P⁻` and `AB × vP^{-s}` put `v`
  strictly on side `s` of the line `AB`, oriented toward `P⁺`.
* `nest`: three rows realizing the seven patterns other than `+++` force
  every `---` point into each child triangle. Any form positive at the three
  corners of a child (patterns `-++, +-+, ++-`) is positive at the point.
* `cross_test`: if four points have strict separations for the six
  nontrivial bipartitions other than `ab|cd`, then `ab` and `cd` cross
  properly.

The tools are `z_nonneg`, a sign lemma for matrices with nonpositive
off-diagonal and positive column sums, and `dep_zero`: an affine dependence
compatible with a strict separation vanishes. Completeness (building the
copy trees outward) is a separate step.
-/

set_option autoImplicit false
noncomputable section
namespace MRCN.Incidence
open Finset

/-! ## A sign lemma -/

/-- Off-diagonal entries `≤ 0` and positive column sums: `M t ≥ 0` forces `t ≥ 0`. -/
theorem z_nonneg {ι : Type} [Fintype ι] (M : ι → ι → ℝ) (off : ∀ i j, i ≠ j → M i j ≤ 0)
    (col : ∀ j, 0 < ∑ i, M i j) (t : ι → ℝ) (ht : ∀ i, 0 ≤ ∑ j, M i j * t j) (j : ι) :
    0 ≤ t j := by
  classical
  by_contra hj
  push_neg at hj
  set S := univ.filter (fun i => t i < 0) with hS
  have h0 : 0 ≤ ∑ i ∈ S, ∑ k, M i k * t k := sum_nonneg fun i _ => ht i
  rw [sum_comm] at h0
  have term : ∀ k, ∑ i ∈ S, M i k * t k ≤ 0 ∧ (t k < 0 → ∑ i ∈ S, M i k * t k < 0) := by
    intro k
    rw [← sum_mul]
    by_cases hk : t k < 0
    · have split := sum_filter_add_sum_filter_not univ (fun i => t i < 0) (fun i => M i k)
      have rest : ∑ i ∈ univ.filter (fun i => ¬ t i < 0), M i k ≤ 0 :=
        sum_nonpos fun i hi => off i k fun e => by
          rw [mem_filter] at hi
          exact hi.2 (e ▸ hk)
      have pos : 0 < ∑ i ∈ S, M i k := by
        have := col k
        rw [hS]
        linarith
      exact ⟨(mul_neg_of_pos_of_neg pos hk).le, fun _ => mul_neg_of_pos_of_neg pos hk⟩
    · have neg : ∑ i ∈ S, M i k ≤ 0 :=
        sum_nonpos fun i hi => off i k fun e => by
          rw [hS, mem_filter] at hi
          exact hk (e ▸ hi.2)
      exact ⟨mul_nonpos_of_nonpos_of_nonneg neg (not_lt.1 hk), fun h => absurd h hk⟩
  have lt : ∑ k, ∑ i ∈ S, M i k * t k < ∑ k : ι, (0 : ℝ) :=
    sum_lt_sum (fun k _ => (term k).1) ⟨j, mem_univ _, (term j).2 hj⟩
  simp only [sum_const_zero] at lt
  linarith

/-! ## Reading a line from two crossings -/

theorem det_ne_of_cross {A B c d : Pt} (h : Cross A B c d) : det A B c ≠ 0 := by
  intro e
  have := h.1
  rw [e, zero_mul] at this
  exact lt_irrefl _ this

/-- The join of `A,B`, scaled by `det A B P⁺`. -/
def lineForm (A B P : Pt) : Form :=
  ⟨det A B P * (join A B).a, det A B P * (join A B).b, det A B P * (join A B).c⟩

theorem lineForm_val (A B P x : Pt) : (lineForm A B P).val x = det A B P * det A B x := by
  simp only [lineForm, Form.val, det]
  ring

theorem read_line {A B Pp Pm v : Pt} (hP : Cross A B Pp Pm) (s : Bool)
    (hv : Cross A B v (if s then Pm else Pp)) :
    Source.Genuine (lineForm A B Pp) ∧ 0 < (lineForm A B Pp).val Pp ∧
      if s then 0 < (lineForm A B Pp).val v else (lineForm A B Pp).val v < 0 := by
  have dp := det_ne_of_cross hP
  refine ⟨?_, ?_, ?_⟩
  · by_contra g
    simp only [Source.Genuine, not_or, not_not, lineForm, join, mul_eq_zero, dp, false_or] at g
    have : det A B Pp = 0 := by
      simp only [det, join, Form.val]
      have h1 : A.2 = B.2 := by linarith [g.1]
      have h2 : A.1 = B.1 := by linarith [g.2]
      rw [h1, h2]
      ring
    exact dp this
  · rw [lineForm_val]
    exact mul_self_pos.2 dp
  · rw [lineForm_val]
    have h1 := hP.1
    cases s
    · have h2 := hv.1
      simp only [Bool.false_eq_true, if_false] at h2 ⊢
      nlinarith [mul_self_pos.2 dp]
    · have h2 := hv.1
      simp only [if_true] at h2 ⊢
      have dm : det A B Pm ≠ 0 := fun e => by rw [e, mul_zero] at h1; exact lt_irrefl _ h1
      nlinarith [mul_self_pos.2 dm]

/-! ## Nesting -/

/-- `x` has sign pattern `σ` for the three rows `f`. -/
def Pattern (f : Fin 3 → Form) (σ : Fin 3 → Bool) (x : Pt) : Prop :=
  ∀ i, if σ i then 0 < (f i).val x else (f i).val x < 0

theorem dependent (f : Fin 3 → Form) (g : Source.Genuine (f 0)) :
    ∃ l : Fin 3 → ℝ, (∃ i, l i ≠ 0) ∧ ∑ i, l i * (f i).a = 0 ∧ ∑ i, l i * (f i).b = 0 := by
  simp only [Fin.sum_univ_three]
  set a0 := (f 0).a; set a1 := (f 1).a; set a2 := (f 2).a
  set b0 := (f 0).b; set b1 := (f 1).b; set b2 := (f 2).b
  by_cases h : a1 * b2 - a2 * b1 = 0 ∧ a2 * b0 - a0 * b2 = 0 ∧ a0 * b1 - a1 * b0 = 0
  · obtain ⟨h0, h1, h2⟩ := h
    rcases g with g | g
    · refine ⟨![a1, -a0, 0], ⟨1, by simpa using g⟩, ?_, ?_⟩
      · simp
        ring
      · simp
        linear_combination -h2
    · refine ⟨![b1, -b0, 0], ⟨1, by simpa using g⟩, ?_, ?_⟩
      · simp
        linear_combination h2
      · simp
        ring
  · refine ⟨![a1 * b2 - a2 * b1, a2 * b0 - a0 * b2, a0 * b1 - a1 * b0], ?_, ?_, ?_⟩
    · by_contra z
      push_neg at z
      exact h ⟨by simpa using z 0, by simpa using z 1, by simpa using z 2⟩
    · simp
      ring
    · simp
      ring

theorem val_combo (f : Fin 3 → Form) (l : Fin 3 → ℝ) (ha : ∑ i, l i * (f i).a = 0)
    (hb : ∑ i, l i * (f i).b = 0) (x : Pt) :
    ∑ i, l i * (f i).val x = ∑ i, l i * (f i).c := by
  simp only [Fin.sum_univ_three, Form.val] at ha hb ⊢
  linear_combination x.1 * ha + x.2 * hb

theorem term_sign (l y : ℝ) (b : Bool) (h : if b then 0 < y else y < 0) :
    (b = decide (0 < l) → 0 ≤ l * y ∧ (l ≠ 0 → 0 < l * y)) ∧
      (b = decide (l < 0) → l * y ≤ 0 ∧ (l ≠ 0 → l * y < 0)) := by
  constructor
  · rintro rfl
    by_cases p : 0 < l
    · simp only [p, decide_true, if_true] at h
      exact ⟨(mul_pos p h).le, fun _ => mul_pos p h⟩
    · simp only [p, decide_false, Bool.false_eq_true, if_false] at h
      exact ⟨mul_nonneg_of_nonpos_of_nonpos (not_lt.1 p) h.le,
        fun ne => mul_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.1 p) ne) h⟩
  · rintro rfl
    by_cases p : l < 0
    · simp only [p, decide_true, if_true] at h
      exact ⟨(mul_neg_of_neg_of_pos p h).le, fun _ => mul_neg_of_neg_of_pos p h⟩
    · simp only [p, decide_false, Bool.false_eq_true, if_false] at h
      exact ⟨mul_nonpos_of_nonneg_of_nonpos (not_lt.1 p) h.le,
        fun ne => mul_neg_of_pos_of_neg (lt_of_le_of_ne (not_lt.1 p) (Ne.symm ne)) h⟩

/-- Seven patterns force the dependence coefficients to share a strict sign. -/
theorem same_sign (f : Fin 3 → Form) (l : Fin 3 → ℝ) (hne : ∃ i, l i ≠ 0)
    (ha : ∑ i, l i * (f i).a = 0) (hb : ∑ i, l i * (f i).b = 0)
    (seven : ∀ σ : Fin 3 → Bool, σ ≠ (fun _ => true) → ∃ x, Pattern f σ x) :
    (∀ i, 0 < l i) ∨ (∀ i, l i < 0) := by
  by_contra h
  push_neg at h
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := h
  obtain ⟨k, hk⟩ := hne
  obtain ⟨x, hx⟩ := seven (fun i => decide (0 < l i)) fun e => by
    have := congrFun e i
    simp only [decide_eq_true_eq] at this
    linarith
  obtain ⟨y, hy⟩ := seven (fun i => decide (l i < 0)) fun e => by
    have := congrFun e j
    simp only [decide_eq_true_eq] at this
    linarith
  have px := val_combo f l ha hb x
  have py := val_combo f l ha hb y
  have tx := fun m => (term_sign (l m) _ _ (hx m)).1 rfl
  have ty := fun m => (term_sign (l m) _ _ (hy m)).2 rfl
  simp only [Fin.sum_univ_three] at px py
  have kx := (tx k).2 hk
  have ky := (ty k).2 hk
  fin_cases k <;> simp at kx ky <;>
    linarith [(tx 0).1, (tx 1).1, (tx 2).1, (ty 0).1, (ty 1).1, (ty 2).1]

/-- A positive dependence with negative constant. -/
theorem positive_dependence (f : Fin 3 → Form) (g : Source.Genuine (f 0))
    (seven : ∀ σ : Fin 3 → Bool, σ ≠ (fun _ => true) → ∃ x, Pattern f σ x) :
    ∃ l : Fin 3 → ℝ, (∀ i, 0 < l i) ∧ ∑ i, l i * (f i).a = 0 ∧ ∑ i, l i * (f i).b = 0 := by
  obtain ⟨l, ne, ha, hb⟩ := dependent f g
  rcases same_sign f l ne ha hb seven with p | n
  · exact ⟨l, p, ha, hb⟩
  · refine ⟨fun i => -l i, fun i => neg_pos.2 (n i), ?_, ?_⟩
    · simp only [neg_mul, sum_neg_distrib, ha, neg_zero]
    · simp only [neg_mul, sum_neg_distrib, hb, neg_zero]

/-- Nesting: a `---` point lies in the triangle of corners with patterns
`-++, +-+, ++-`, so every form positive at those corners is positive there. -/
theorem nest (f : Fin 3 → Form) (g0 : Source.Genuine (f 0))
    (seven : ∀ σ : Fin 3 → Bool, σ ≠ (fun _ => true) → ∃ x, Pattern f σ x)
    (x : Pt) (hx : Pattern f (fun _ => false) x)
    (c : Fin 3 → Pt) (hc : ∀ j, Pattern f (fun i => decide (i ≠ j)) (c j))
    (g : Form) (hg : ∀ j, 0 < g.val (c j)) : 0 < g.val x := by
  obtain ⟨l, lp, ha, hb⟩ := positive_dependence f g0 seven
  have fx : ∀ i, (f i).val x < 0 := fun i => by simpa using hx i
  have fc : ∀ i j, i ≠ j → 0 < (f i).val (c j) := fun i j ne => by
    have := hc j i
    simp only [ne_eq, ne, not_false_eq_true, decide_true, if_true] at this
    exact this
  set N : Fin 3 → Fin 3 → ℝ := fun i j => -(l i * (f i).val (c j)) with hN
  have off : ∀ i j, i ≠ j → N i j ≤ 0 := fun i j ne =>
    neg_nonpos.2 (mul_pos (lp i) (fc i j ne)).le
  have K := val_combo f l ha hb
  have Kx : ∑ i, l i * (f i).val x < 0 := by
    simp only [Fin.sum_univ_three]
    nlinarith [mul_neg_of_pos_of_neg (lp 0) (fx 0), mul_neg_of_pos_of_neg (lp 1) (fx 1),
      mul_neg_of_pos_of_neg (lp 2) (fx 2)]
  have col : ∀ j, 0 < ∑ i, N i j := fun j => by
    simp only [hN, sum_neg_distrib, K (c j)]
    rw [← K x]
    linarith
  -- a dependence among the corners vanishes
  have kill : ∀ v : Fin 3 → ℝ, ∑ j, v j = 0 → ∑ j, v j * (c j).1 = 0 →
      ∑ j, v j * (c j).2 = 0 → ∀ j, v j = 0 := by
    intro v s1 s2 s3
    have zero : ∀ w : Fin 3 → ℝ, ∑ j, w j = 0 → ∑ j, w j * (c j).1 = 0 →
        ∑ j, w j * (c j).2 = 0 → ∀ i, 0 ≤ ∑ j, N i j * w j := by
      intro w w1 w2 w3 i
      simp only [hN, Fin.sum_univ_three, Form.val] at w1 w2 w3 ⊢
      have : -(l i * ((f i).a * (c 0).1 + (f i).b * (c 0).2 + (f i).c)) * w 0 +
          -(l i * ((f i).a * (c 1).1 + (f i).b * (c 1).2 + (f i).c)) * w 1 +
          -(l i * ((f i).a * (c 2).1 + (f i).b * (c 2).2 + (f i).c)) * w 2 = 0 := by
        linear_combination (-(l i) * (f i).a) * w2 + (-(l i) * (f i).b) * w3 +
          (-(l i) * (f i).c) * w1
      rw [this]
    intro j
    have p := z_nonneg N off col v (zero v s1 s2 s3) j
    have m := z_nonneg N off col (fun j => -v j) (zero _ (by simp [sum_neg_distrib, s1])
      (by simp [neg_mul, sum_neg_distrib, s2]) (by simp [neg_mul, sum_neg_distrib, s3])) j
    simp only at m
    linarith
  set D := det (c 0) (c 1) (c 2) with hD
  have Dne : D ≠ 0 := by
    intro e
    have v1 := kill ![(c 1).1 - (c 2).1, (c 2).1 - (c 0).1, (c 0).1 - (c 1).1]
      (by simp [Fin.sum_univ_three]) (by simp [Fin.sum_univ_three]; ring)
      (by simp only [Fin.sum_univ_three]; simp; simp only [hD, det, join, Form.val] at e
          linear_combination -e)
    have v2 := kill ![(c 1).2 - (c 2).2, (c 2).2 - (c 0).2, (c 0).2 - (c 1).2]
      (by simp [Fin.sum_univ_three])
      (by simp only [Fin.sum_univ_three]; simp; simp only [hD, det, join, Form.val] at e
          linear_combination e)
      (by simp [Fin.sum_univ_three]; ring)
    have e1 : (c 0).1 = (c 1).1 := by have := v1 2; simp at this; linarith
    have e2 : (c 0).2 = (c 1).2 := by have := v2 2; simp at this; linarith
    have q : c 0 = c 1 := Prod.ext e1 e2
    have u := hc 0 0
    have w := fc 0 1 (by decide)
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false] at u
    rw [q] at u
    linarith
  set t : Fin 3 → ℝ := ![det x (c 1) (c 2) / D, det (c 0) x (c 2) / D, det (c 0) (c 1) x / D]
    with ht
  have tsum : ∑ j, t j = 1 := by
    simp only [ht, Fin.sum_univ_three]
    simp
    field_simp
    simp only [hD, det, join, Form.val]
    ring
  have t1 : ∑ j, t j * (c j).1 = x.1 := by
    simp only [ht, Fin.sum_univ_three]
    simp
    field_simp
    simp only [hD, det, join, Form.val]
    ring
  have t2 : ∑ j, t j * (c j).2 = x.2 := by
    simp only [ht, Fin.sum_univ_three]
    simp
    field_simp
    simp only [hD, det, join, Form.val]
    ring
  have affine : ∀ h : Form, ∑ j, t j * h.val (c j) = h.val x := by
    intro h
    simp only [Fin.sum_univ_three, Form.val] at tsum t1 t2 ⊢
    linear_combination h.a * t1 + h.b * t2 + h.c * tsum
  have tnn : ∀ j, 0 ≤ t j := z_nonneg N off col t fun i => by
    have e := affine (f i)
    have : ∑ j, N i j * t j = -(l i * (f i).val x) := by
      simp only [hN, Fin.sum_univ_three] at e ⊢
      linear_combination (-(l i)) * e
    rw [this]
    exact neg_nonneg.2 (mul_neg_of_pos_of_neg (lp i) (fx i)).le
  rw [← affine g]
  simp only [Fin.sum_univ_three] at tsum ⊢
  have a0 := mul_nonneg (tnn 0) (hg 0).le
  have a1 := mul_nonneg (tnn 1) (hg 1).le
  have a2 := mul_nonneg (tnn 2) (hg 2).le
  rcases (show 0 < t 0 ∨ 0 < t 1 ∨ 0 < t 2 by
      by_contra n; push_neg at n; linarith [tnn 0, tnn 1, tnn 2]) with p | p | p
  · linarith [mul_pos p (hg 0)]
  · linarith [mul_pos p (hg 1)]
  · linarith [mul_pos p (hg 2)]

/-! ## The crossing test -/

/-- A strict separation of the four points by the bipartition `s`. -/
def Sep (p : Fin 4 → Pt) (s : Fin 4 → Bool) : Prop :=
  ∃ g : Form, ∀ i, if s i then 0 < g.val (p i) else g.val (p i) < 0

/-- An affine dependence compatible with a strict separation vanishes. -/
theorem dep_zero (p : Fin 4 → Pt) (α : Fin 4 → ℝ) (s0 : ∑ i, α i = 0)
    (s1 : ∑ i, α i * (p i).1 = 0) (s2 : ∑ i, α i * (p i).2 = 0) (s : Fin 4 → Bool)
    (cp : ∀ i, (0 < α i → s i = true) ∧ (α i < 0 → s i = false)) (h : Sep p s) :
    ∀ i, α i = 0 := by
  obtain ⟨g, hg⟩ := h
  have nn : ∀ i, 0 ≤ α i * g.val (p i) ∧ (α i ≠ 0 → 0 < α i * g.val (p i)) := by
    intro i
    have gi := hg i
    rcases lt_trichotomy (α i) 0 with n | z | q
    · rw [(cp i).2 n] at gi
      simp only [Bool.false_eq_true, if_false] at gi
      exact ⟨(mul_pos_of_neg_of_neg n gi).le, fun _ => mul_pos_of_neg_of_neg n gi⟩
    · simp [z]
    · rw [(cp i).1 q] at gi
      simp only [if_true] at gi
      exact ⟨(mul_pos q gi).le, fun _ => mul_pos q gi⟩
  have total : ∑ i, α i * g.val (p i) = 0 := by
    simp only [Fin.sum_univ_four, Form.val] at s0 s1 s2 ⊢
    linear_combination g.a * s1 + g.b * s2 + g.c * s0
  intro i
  by_contra ne
  have := (nn i).2 ne
  simp only [Fin.sum_univ_four] at total
  fin_cases i <;> simp at this <;> linarith [(nn 0).1, (nn 1).1, (nn 2).1, (nn 3).1]

/-- Not among the six tested bipartitions. -/
def Excl (s : Fin 4 → Bool) : Prop := s 0 = s 1 ∧ s 2 = s 3

instance (s : Fin 4 → Bool) : Decidable (Excl s) := by unfold Excl; infer_instance

theorem flip_excl : ∀ (s : Fin 4 → Bool) (k : Fin 4),
    ¬ (Excl (Function.update s k true) ∧ Excl (Function.update s k false)) := by
  decide

/-- A dependence with a vanishing coefficient vanishes. -/
theorem zero_coord (p : Fin 4 → Pt) (six : ∀ s, ¬ Excl s → Sep p s) (α : Fin 4 → ℝ)
    (s0 : ∑ i, α i = 0) (s1 : ∑ i, α i * (p i).1 = 0) (s2 : ∑ i, α i * (p i).2 = 0)
    (k : Fin 4) (hk : α k = 0) : ∀ i, α i = 0 := by
  classical
  let base : Fin 4 → Bool := fun i => decide (0 < α i)
  have cp : ∀ b : Bool, ∀ i, (0 < α i → Function.update base k b i = true) ∧
      (α i < 0 → Function.update base k b i = false) := by
    intro b i
    by_cases e : i = k
    · subst e
      simp [hk]
    · simp only [Function.update_of_ne e, base]
      exact ⟨fun h => by simp [h], fun h => by simp [not_lt.2 h.le]⟩
  by_cases e : Excl (Function.update base k true)
  · have ne : ¬ Excl (Function.update base k false) := fun e' => flip_excl base k ⟨e, e'⟩
    exact dep_zero p α s0 s1 s2 _ (cp false) (six _ ne)
  · exact dep_zero p α s0 s1 s2 _ (cp true) (six _ e)

theorem prod_pos_of_same {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : decide (0 < a) = decide (0 < b)) : 0 < a * b := by
  rcases lt_or_gt_of_ne ha with x | x <;> rcases lt_or_gt_of_ne hb with y | y
  · exact mul_pos_of_neg_of_neg x y
  · simp [not_lt.2 x.le, y] at h
  · simp [not_lt.2 y.le, x] at h
  · exact mul_pos x y

/-- The six-bipartition test forces a proper crossing of `ab` and `cd`. -/
theorem cross_test (p : Fin 4 → Pt) (six : ∀ s, ¬ Excl s → Sep p s) :
    Cross (p 0) (p 1) (p 2) (p 3) := by
  -- the first three points are not collinear
  have nc : det (p 0) (p 1) (p 2) ≠ 0 := by
    intro e
    simp only [det, join, Form.val] at e
    have v1 := zero_coord p six ![(p 1).1 - (p 2).1, (p 2).1 - (p 0).1, (p 0).1 - (p 1).1, 0]
      (by simp [Fin.sum_univ_four]) (by simp [Fin.sum_univ_four]; ring)
      (by simp [Fin.sum_univ_four]; linear_combination -e) 3 (by simp)
    have v2 := zero_coord p six ![(p 1).2 - (p 2).2, (p 2).2 - (p 0).2, (p 0).2 - (p 1).2, 0]
      (by simp [Fin.sum_univ_four]) (by simp [Fin.sum_univ_four]; linear_combination e)
      (by simp [Fin.sum_univ_four]; ring) 3 (by simp)
    have e1 : (p 0).1 = (p 1).1 := by have := v1 2; simp at this; linarith
    have e2 : (p 0).2 = (p 1).2 := by have := v2 2; simp at this; linarith
    have one := zero_coord p six ![1, -1, 0, 0] (by simp [Fin.sum_univ_four])
      (by simp [Fin.sum_univ_four, e1]) (by simp [Fin.sum_univ_four, e2]) 3 (by simp) 0
    simp at one
  set α : Fin 4 → ℝ := ![det (p 1) (p 2) (p 3), -det (p 0) (p 2) (p 3),
    det (p 0) (p 1) (p 3), -det (p 0) (p 1) (p 2)] with hα
  have s0 : ∑ i, α i = 0 := by
    simp only [hα, Fin.sum_univ_four]; simp; simp only [det, join, Form.val]; ring
  have s1 : ∑ i, α i * (p i).1 = 0 := by
    simp only [hα, Fin.sum_univ_four]; simp; simp only [det, join, Form.val]; ring
  have s2 : ∑ i, α i * (p i).2 = 0 := by
    simp only [hα, Fin.sum_univ_four]; simp; simp only [det, join, Form.val]; ring
  have nz : ∀ i, α i ≠ 0 := by
    intro i e
    have := zero_coord p six α s0 s1 s2 i e 3
    simp [hα] at this
    exact nc this
  have ex : Excl (fun i => decide (0 < α i)) := by
    by_contra n
    have := dep_zero p α s0 s1 s2 _ (fun i => ⟨fun h => by simp [h],
      fun h => by simp [not_lt.2 h.le]⟩) (six _ n) 0
    exact nz 0 this
  have q1 := prod_pos_of_same (nz 0) (nz 1) ex.1
  have q2 := prod_pos_of_same (nz 2) (nz 3) ex.2
  simp only [hα] at q1 q2
  simp at q1 q2
  constructor
  · nlinarith
  · have c1 : det (p 2) (p 3) (p 0) = det (p 0) (p 2) (p 3) := by
      simp only [det, join, Form.val]; ring
    have c2 : det (p 2) (p 3) (p 1) = det (p 1) (p 2) (p 3) := by
      simp only [det, join, Form.val]; ring
    rw [c1, c2]
    nlinarith

end MRCN.Incidence
