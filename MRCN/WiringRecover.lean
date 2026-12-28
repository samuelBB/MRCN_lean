import MRCN.WiringCuts
import MRCN.WiringReduction

/-!
# A direct proof of `Raw.Recovers`

Let affine forms `F` realize the marked cell table of a raw diagram `D` at points
`Fit.pt` (`Fit`). The upper and lower cells give every form opposite signs
(`Fit.up`). Every pair of wires takes all four sign pairs, so no two lines are
parallel (`Fit.det_ne`). On every triple of wires each sign vector or its negation
occurs, so no three lines are concurrent (`Fit.no_concurrent`).
-/

set_option autoImplicit false
noncomputable section
namespace MRCN.Arrangement.Sweep.Raw
open Finset

variable {n : ℕ}

theorem strict_true (x : ℝ) : Strict true x ↔ 0 < x := Iff.rfl

theorem strict_false (x : ℝ) : Strict false x ↔ x < 0 := Iff.rfl

theorem Strict.ne_zero {b : Bool} {x : ℝ} (h : Strict b x) : x ≠ 0 := by
  cases b
  · exact ((strict_false x).1 h).ne
  · exact ((strict_true x).1 h).ne'

theorem strict_mul {b : Bool} {κ x : ℝ} (hκ : 0 < κ) : Strict b (κ * x) ↔ Strict b x := by
  cases b <;> simp only [strict_true, strict_false] <;> constructor <;> intro h <;> nlinarith

theorem strict_pos {α v : ℝ} (hα : α ≠ 0) (h : Strict (decide (0 < α)) v) : 0 < α * v := by
  rcases lt_or_gt_of_ne hα with a | a
  · rw [decide_eq_false (not_lt.2 a.le), strict_false] at h
    nlinarith
  · rw [decide_eq_true a, strict_true] at h
    nlinarith

theorem strict_neg {α v : ℝ} (hα : α ≠ 0) (h : Strict (!decide (0 < α)) v) : α * v < 0 := by
  rcases lt_or_gt_of_ne hα with a | a
  · rw [decide_eq_false (not_lt.2 a.le), Bool.not_false, strict_true] at h
    nlinarith
  · rw [decide_eq_true a, Bool.not_true, strict_false] at h
    nlinarith

theorem beq_beq (s t : Bool) : ((s == t) == t) = s := by cases s <;> cases t <;> rfl

theorem not_beq_beq (s t : Bool) : ((!(s == t)) == t) = !s := by cases s <;> cases t <;> rfl

namespace Diagram
variable (D : Diagram n)

/-- Every pair of wires takes all four cut patterns. -/
theorem pair_cuts {i j : Fin n} (h : i ≠ j) (a b : Bool) :
    ∃ c, D.cut c i = a ∧ D.cut c j = b := by
  have key : ∀ {i j : Fin n}, D.initial i < D.initial j → ∀ a b : Bool,
      ∃ c, D.cut c i = a ∧ D.cut c j = b := by
    intro i j hij a b
    have r : (D.initial i).val < (D.initial j).val := hij
    have bj := (D.initial j).isLt
    cases a <;> cases b
    · exact ⟨.inl 0, by simp [cut_inl], by simp [cut_inl]⟩
    · obtain ⟨e, h1, h2⟩ := D.exists_event hij
      have ad := D.adjacent h1 h2
      refine ⟨.inr e, ?_, ?_⟩ <;>
        simp only [cut_inr, h2, decide_eq_true_eq, decide_eq_false_iff_not, Fin.le_def] <;>
        omega
    · refine ⟨.inl ⟨(D.initial i).val + 1, by omega⟩, ?_, ?_⟩ <;>
        simp only [cut_inl, decide_eq_true_eq, decide_eq_false_iff_not] <;> omega
    · refine ⟨.inl (Fin.last n), ?_, ?_⟩ <;>
        simp only [cut_inl, Fin.val_last, decide_eq_true_eq] <;> omega
  rcases lt_or_gt_of_ne (D.initial.injective.ne h) with lt | lt
  · exact key lt a b
  · obtain ⟨c, h1, h2⟩ := key lt b a
    exact ⟨c, h2, h1⟩

/-- On a triple, each cut pattern or its complement occurs. -/
theorem Triple.occ_or_compl {D : Diagram n} {x y z : Fin n} (T : D.Triple x y z)
    (a b c : Bool) :
    D.Occ x y z a b c ∨ D.Occ x y z (!a) (!b) (!c) := by
  have f := T.occ_fixed
  cases a <;> cases b <;> cases c
  · exact Or.inl f.1
  · exact Or.inl f.2.2.2.2.1
  · rcases T.middle with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (T.occ_mid.2 (h1.trans h2))
    · exact Or.inr (T.occ_ends.2 (h1.trans h2))
  · exact Or.inl f.2.2.2.2.2
  · exact Or.inl f.2.2.1
  · rcases T.middle with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (T.occ_mid.2 (h1.trans h2))
    · exact Or.inl (T.occ_ends.2 (h1.trans h2))
  · exact Or.inl f.2.2.2.1
  · exact Or.inl f.2.1

end Diagram

/-- Forms `F` realizing the marked cell table of `D` at the points `pt`. -/
structure Fit (D : Diagram n) (top : Fin n → Bool) (F : Fin n → Form) where
  pt : Cell n → Pt
  sign : ∀ c i, Strict (D.cut c i == top i) ((F i).val (pt c))

theorem Fit.nonempty {D : Diagram n} {top : Fin n → Bool} {F : Fin n → Form}
    (h : fits (table (D.wiring top)) F) : Nonempty (Fit D top F) := by
  obtain ⟨z, hz⟩ := h
  refine ⟨⟨z, fun c i => ?_⟩⟩
  have := hz c i
  rw [table, D.below_wiring] at this
  exact this

/-- Three forms vanishing at one point satisfy the 2D vector identity. -/
theorem concurrent_comb {f g h : Form} {P : Pt} (hf : f.val P = 0) (hg : g.val P = 0)
    (hh : h.val P = 0) (X : Pt) :
    (g.a * h.b - h.a * g.b) * f.val X + (h.a * f.b - f.a * h.b) * g.val X +
      (f.a * g.b - g.a * f.b) * h.val X = 0 := by
  simp only [Form.val] at hf hg hh ⊢
  linear_combination (g.a * h.b - h.a * g.b) * hf + (h.a * f.b - f.a * h.b) * hg +
    (f.a * g.b - g.a * f.b) * hh

namespace Fit
variable {D : Diagram n} {top : Fin n → Bool} {F : Fin n → Form} (R : Fit D top F)
include R

/-- (G1) Each form is positive at the upper cell exactly on its marked side. -/
theorem up (i : Fin n) :
    Strict (top i) ((F i).val (R.pt (upper n)) - (F i).val (R.pt (lower n))) := by
  have hu := R.sign (upper n) i
  have hl := R.sign (lower n) i
  have cu : D.cut (upper n) i = true := by
    simp only [upper, Diagram.cut_inl, Fin.val_last, (D.initial i).isLt, decide_true]
  have cl : D.cut (lower n) i = false := by
    simp only [lower, Diagram.cut_inl, Fin.val_zero, Nat.not_lt_zero, decide_false]
  rw [cu] at hu
  rw [cl] at hl
  cases t : top i <;> rw [t] at hu hl
  · change Strict false _ at hu
    change Strict true _ at hl
    rw [strict_false] at hu ⊢
    rw [strict_true] at hl
    linarith
  · change Strict true _ at hu
    change Strict false _ at hl
    rw [strict_true] at hu ⊢
    rw [strict_false] at hl
    linarith

/-- Two distinct wires take all four sign pairs. -/
theorem pair {i j : Fin n} (h : i ≠ j) (si sj : Bool) :
    ∃ X, Strict si ((F i).val X) ∧ Strict sj ((F j).val X) := by
  obtain ⟨c, h1, h2⟩ := D.pair_cuts h (si == top i) (sj == top j)
  refine ⟨R.pt c, ?_, ?_⟩
  · have := R.sign c i
    rwa [h1, beq_beq] at this
  · have := R.sign c j
    rwa [h2, beq_beq] at this

theorem normal {i j : Fin n} (h : i ≠ j) : (F i).a ≠ 0 ∨ (F i).b ≠ 0 := by
  by_contra c
  push_neg at c
  obtain ⟨X, h1, -⟩ := R.pair h true true
  obtain ⟨Y, h2, -⟩ := R.pair h false false
  rw [strict_true] at h1
  rw [strict_false] at h2
  simp only [Form.val, c.1, c.2, zero_mul, zero_add] at h1 h2
  linarith

/-- (G2) No two lines are parallel. -/
theorem det_ne {i j : Fin n} (h : i ≠ j) : (F i).a * (F j).b - (F j).a * (F i).b ≠ 0 := by
  intro d
  -- a combination `α F_j + β F_i` with `α ≠ 0` is constant
  have comb : ∃ α β κ : ℝ, α ≠ 0 ∧ ∀ X, α * (F j).val X + β * (F i).val X = κ := by
    rcases R.normal h with ha | hb
    · refine ⟨(F i).a, -(F j).a, (F i).a * (F j).c - (F j).a * (F i).c, ha, fun X => ?_⟩
      simp only [Form.val]
      linear_combination X.2 * d
    · refine ⟨(F i).b, -(F j).b, (F i).b * (F j).c - (F j).b * (F i).c, hb, fun X => ?_⟩
      simp only [Form.val]
      linear_combination -X.1 * d
  obtain ⟨α, β, κ, hα, hc⟩ := comb
  obtain ⟨X1, a1, b1⟩ := R.pair h true true
  obtain ⟨X2, a2, b2⟩ := R.pair h false false
  obtain ⟨X3, a3, b3⟩ := R.pair h true false
  obtain ⟨X4, a4, b4⟩ := R.pair h false true
  simp only [strict_true, strict_false] at a1 b1 a2 b2 a3 b3 a4 b4
  have e1 := hc X1
  have e2 := hc X2
  have e3 := hc X3
  have e4 := hc X4
  rcases lt_or_gt_of_ne hα with p | p <;> rcases le_or_gt 0 β with q | q
  · nlinarith [mul_neg_of_neg_of_pos p b4, mul_nonpos_of_nonneg_of_nonpos q a4.le,
      mul_pos_of_neg_of_neg p b3, mul_nonneg q a3.le]
  · nlinarith [mul_pos_of_neg_of_neg p b2, mul_pos_of_neg_of_neg q a2,
      mul_neg_of_neg_of_pos p b1, mul_neg_of_neg_of_pos q a1]
  · nlinarith [mul_pos p b1, mul_nonneg q a1.le, mul_neg_of_pos_of_neg p b2,
      mul_nonpos_of_nonneg_of_nonpos q a2.le]
  · nlinarith [mul_pos p b4, mul_pos_of_neg_of_neg q a4, mul_neg_of_pos_of_neg p b3,
      mul_neg_of_neg_of_pos q a3]

/-- Each sign vector on a sorted triple, or its negation, occurs. -/
theorem triple {x y z : Fin n} (T : D.Triple x y z) (sx sy sz : Bool) : ∃ X,
    (Strict sx ((F x).val X) ∧ Strict sy ((F y).val X) ∧ Strict sz ((F z).val X)) ∨
    (Strict (!sx) ((F x).val X) ∧ Strict (!sy) ((F y).val X) ∧ Strict (!sz) ((F z).val X)) := by
  rcases T.occ_or_compl (sx == top x) (sy == top y) (sz == top z) with
    ⟨k, h1, h2, h3⟩ | ⟨k, h1, h2, h3⟩
  · refine ⟨R.pt k, Or.inl ⟨?_, ?_, ?_⟩⟩
    · have := R.sign k x
      rwa [h1, beq_beq] at this
    · have := R.sign k y
      rwa [h2, beq_beq] at this
    · have := R.sign k z
      rwa [h3, beq_beq] at this
  · refine ⟨R.pt k, Or.inr ⟨?_, ?_, ?_⟩⟩
    · have := R.sign k x
      rwa [h1, not_beq_beq] at this
    · have := R.sign k y
      rwa [h2, not_beq_beq] at this
    · have := R.sign k z
      rwa [h3, not_beq_beq] at this

theorem no_concurrent_sorted {x y z : Fin n} (T : D.Triple x y z) (P : Pt)
    (hx : (F x).val P = 0) (hy : (F y).val P = 0) (hz : (F z).val P = 0) : False := by
  have dyz := R.det_ne T.y_ne_z
  have dzx := R.det_ne T.x_ne_z.symm
  have dxy := R.det_ne T.x_ne_y
  obtain ⟨X, ⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩⟩ := R.triple T
    (decide (0 < (F y).a * (F z).b - (F z).a * (F y).b))
    (decide (0 < (F z).a * (F x).b - (F x).a * (F z).b))
    (decide (0 < (F x).a * (F y).b - (F y).a * (F x).b))
  · have := concurrent_comb hx hy hz X
    linarith [strict_pos dyz s1, strict_pos dzx s2, strict_pos dxy s3]
  · have := concurrent_comb hx hy hz X
    linarith [strict_neg dyz s1, strict_neg dzx s2, strict_neg dxy s3]

/-- (G3) No three lines are concurrent. -/
theorem no_concurrent {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (P : Pt)
    (hi : (F i).val P = 0) (hj : (F j).val P = 0) (hk : (F k).val P = 0) : False := by
  have n1 := ne_val D.initial hij
  have n2 := ne_val D.initial hjk
  have n3 := ne_val D.initial hik
  rcases Nat.lt_or_gt_of_ne n1 with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne n2 with h2 | h2 <;>
    rcases Nat.lt_or_gt_of_ne n3 with h3 | h3
  · obtain ⟨T⟩ := D.nonempty_triple (x := i) (y := j) (z := k) h1 h2
    exact R.no_concurrent_sorted T P hi hj hk
  · omega
  · obtain ⟨T⟩ := D.nonempty_triple (x := i) (y := k) (z := j) h3 h2
    exact R.no_concurrent_sorted T P hi hk hj
  · obtain ⟨T⟩ := D.nonempty_triple (x := k) (y := i) (z := j) h3 h1
    exact R.no_concurrent_sorted T P hk hi hj
  · obtain ⟨T⟩ := D.nonempty_triple (x := j) (y := i) (z := k) h1 h3
    exact R.no_concurrent_sorted T P hj hi hk
  · obtain ⟨T⟩ := D.nonempty_triple (x := j) (y := k) (z := i) h2 h3
    exact R.no_concurrent_sorted T P hj hk hi
  · omega
  · obtain ⟨T⟩ := D.nonempty_triple (x := k) (y := j) (z := i) h2 h1
    exact R.no_concurrent_sorted T P hk hj hi

end Fit

/-! ### Part B · A sheared frame in which the realizing lines are a generic sweep -/

/-- Intersection point of two non-parallel lines (Cramer's rule). -/
def cramer (f g : Form) : Pt :=
  ((f.b * g.c - g.b * f.c) / (f.a * g.b - g.a * f.b),
    (f.c * g.a - g.c * f.a) / (f.a * g.b - g.a * f.b))

theorem cramer_zero {f g : Form} (h : f.a * g.b - g.a * f.b ≠ 0) :
    f.val (cramer f g) = 0 ∧ g.val (cramer f g) = 0 := by
  have e1 : (cramer f g).1 * (f.a * g.b - g.a * f.b) = f.b * g.c - g.b * f.c :=
    div_mul_cancel₀ _ h
  have e2 : (cramer f g).2 * (f.a * g.b - g.a * f.b) = f.c * g.a - g.c * f.a :=
    div_mul_cancel₀ _ h
  constructor
  · refine (mul_eq_zero.1 (?_ : f.val (cramer f g) * (f.a * g.b - g.a * f.b) = 0)).resolve_right h
    simp only [Form.val]
    linear_combination f.a * e1 + f.b * e2
  · refine (mul_eq_zero.1 (?_ : g.val (cramer f g) * (f.a * g.b - g.a * f.b) = 0)).resolve_right h
    simp only [Form.val]
    linear_combination g.a * e1 + g.b * e2

theorem cramer_unique {f g : Form} (h : f.a * g.b - g.a * f.b ≠ 0) {X : Pt} (hf : f.val X = 0)
    (hg : g.val X = 0) : X = cramer f g := by
  simp only [Form.val] at hf hg
  refine Prod.ext ?_ ?_
  · show X.1 = (f.b * g.c - g.b * f.c) / (f.a * g.b - g.a * f.b)
    rw [eq_div_iff h]
    linear_combination g.b * hf - f.b * hg
  · show X.2 = (f.c * g.a - g.c * f.a) / (f.a * g.b - g.a * f.b)
    rw [eq_div_iff h]
    linear_combination f.a * hg - g.a * hf

/-- The one parameter at which direction `d + l·d⊥` is parallel to `w`. -/
def root (d w : Pt) : ℝ := -(w.1 * d.2 - w.2 * d.1) / (w.1 * d.1 + w.2 * d.2)

theorem wedge_ne {w d : Pt} {l : ℝ} (hw : w ≠ 0) (hd : d.1 ^ 2 + d.2 ^ 2 ≠ 0)
    (hl : l ≠ root d w) : w.1 * (d.2 + l * d.1) - w.2 * (d.1 - l * d.2) ≠ 0 := by
  intro h
  by_cases dot : w.1 * d.1 + w.2 * d.2 = 0
  · have wd : w.1 * d.2 - w.2 * d.1 = 0 := by linear_combination h - l * dot
    have h1 : w.1 * (d.1 ^ 2 + d.2 ^ 2) = 0 := by linear_combination d.1 * dot + d.2 * wd
    have h2 : w.2 * (d.1 ^ 2 + d.2 ^ 2) = 0 := by linear_combination d.2 * dot - d.1 * wd
    rcases mul_eq_zero.1 h1 with a | a
    · rcases mul_eq_zero.1 h2 with b | b
      · exact hw (Prod.ext a b)
      · exact hd b
    · exact hd a
  · apply hl
    unfold root
    rw [eq_div_iff dot]
    linear_combination h

/-- A parameter avoiding a finite set and keeping finitely many strict signs. -/
theorem exists_param (δ A : Fin n → ℝ) (s : Fin n → Bool) (h : ∀ i, Strict (s i) (δ i))
    (S : Finset ℝ) : ∃ l, l ∉ S ∧ ∀ i, Strict (s i) (δ i + l * A i) := by
  have ev : ∀ i, ∀ᶠ l in nhds (0 : ℝ), Strict (s i) (δ i + l * A i) := by
    intro i
    have hc : Continuous fun l : ℝ => δ i + l * A i := by fun_prop
    have t := hc.tendsto' 0 (δ i) (by simp)
    have hi := h i
    cases hs : s i
    · rw [hs, strict_false] at hi
      exact (t.eventually_lt_const hi).mono fun l hl => (strict_false _).2 hl
    · rw [hs, strict_true] at hi
      exact (t.eventually_const_lt hi).mono fun l hl => (strict_true _).2 hl
  obtain ⟨ε, hε, ball⟩ := Metric.eventually_nhds_iff.1 (Filter.eventually_all.2 ev)
  obtain ⟨l, hl, hS⟩ := (Set.Ioo_infinite hε).exists_notMem_finset S
  refine ⟨l, hS, ball ?_⟩
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨by linarith [hl.1], hl.2⟩

/-- The sheared frame: origin `q`, axes `d⊥` and `d + l·d⊥`. -/
def frame (q d : Pt) (l : ℝ) (p : Pt) : Pt :=
  (q.1 + p.1 * (-d.2) + p.2 * (d.1 - l * d.2), q.2 + p.1 * d.1 + p.2 * (d.2 + l * d.1))

def coefA (f : Form) (d : Pt) : ℝ := f.a * (-d.2) + f.b * d.1

def coefB (f : Form) (d : Pt) (l : ℝ) : ℝ := f.a * (d.1 - l * d.2) + f.b * (d.2 + l * d.1)

/-- The lines `F` in the sheared frame. -/
def frameLines (F : Fin n → Form) (q d : Pt) (l : ℝ) : Lines n :=
  ⟨fun i => -coefA (F i) d / coefB (F i) d l, fun i => -(F i).val q / coefB (F i) d l⟩

theorem val_frame (F : Fin n → Form) (q d : Pt) (l : ℝ) (i : Fin n) (h : coefB (F i) d l ≠ 0)
    (p : Pt) : (F i).val (frame q d l p) = coefB (F i) d l * (p.2 - (frameLines F q d l).y i p.1) := by
  have e1 : -coefA (F i) d / coefB (F i) d l * coefB (F i) d l = -coefA (F i) d :=
    div_mul_cancel₀ _ h
  have e2 : -(F i).val q / coefB (F i) d l * coefB (F i) d l = -(F i).val q :=
    div_mul_cancel₀ _ h
  simp only [Lines.y, frameLines]
  simp only [Form.val, frame, coefA, coefB] at e1 e2 ⊢
  linear_combination p.1 * e1 + e2

namespace Fit
variable {D : Diagram n} {top : Fin n → Bool} {F : Fin n → Form} (R : Fit D top F)
include R

/-- Difference of the upper and lower cell points. -/
def dir : Pt := ((R.pt (upper n)).1 - (R.pt (lower n)).1, (R.pt (upper n)).2 - (R.pt (lower n)).2)

theorem coefB_zero (i : Fin n) :
    coefB (F i) R.dir 0 = (F i).val (R.pt (upper n)) - (F i).val (R.pt (lower n)) := by
  simp only [coefB, dir, Form.val]
  ring

theorem dir_ne (i : Fin n) : R.dir.1 ^ 2 + R.dir.2 ^ 2 ≠ 0 := by
  intro h
  have u := R.up i
  rw [← R.coefB_zero] at u
  have h1 : R.dir.1 ^ 2 = 0 := by nlinarith [sq_nonneg R.dir.1, sq_nonneg R.dir.2]
  have h2 : R.dir.2 ^ 2 = 0 := by nlinarith [sq_nonneg R.dir.1, sq_nonneg R.dir.2]
  have z1 := pow_eq_zero_iff (two_ne_zero) |>.1 h1
  have z2 := pow_eq_zero_iff (two_ne_zero) |>.1 h2
  have e : coefB (F i) R.dir 0 = 0 := by
    simp only [coefB, z1, z2]
    ring
  exact Strict.ne_zero (b := top i) (x := coefB (F i) R.dir 0) u e

/-- Pairs of pairs of wires, for the finite set of excluded parameters. -/
def bad : Finset ℝ :=
  univ.image fun w : (Fin n × Fin n) × (Fin n × Fin n) =>
    root R.dir (cramer (F w.1.1) (F w.1.2) - cramer (F w.2.1) (F w.2.2))

theorem frame_slope_ne {l : ℝ} (ne : ∀ i, coefB (F i) R.dir l ≠ 0) {i j : Fin n} (ij : i ≠ j) :
    (frameLines F (R.pt (lower n)) R.dir l).slope i ≠
      (frameLines F (R.pt (lower n)) R.dir l).slope j := by
  intro e
  simp only [frameLines, neg_div] at e
  rw [neg_inj, div_eq_div_iff (ne i) (ne j)] at e
  have e' : ((F i).a * (F j).b - (F j).a * (F i).b) * (R.dir.1 ^ 2 + R.dir.2 ^ 2) = 0 := by
    simp only [coefA, coefB] at e
    linear_combination -e
  rcases mul_eq_zero.1 e' with z | z
  · exact R.det_ne ij z
  · exact R.dir_ne i z

theorem frame_bad {l : ℝ} (hl : l ∉ R.bad) (a b a' b' : Fin n) :
    l ≠ root R.dir (cramer (F a) (F b) - cramer (F a') (F b')) := by
  intro e
  apply hl
  rw [e]
  simp only [bad, mem_image, mem_univ, true_and]
  exact ⟨((a, b), (a', b')), rfl⟩

/-- Two crossings with the same abscissa in the frame are the same crossing. -/
theorem frame_cross {l : ℝ} (ne : ∀ i, coefB (F i) R.dir l ≠ 0) (hl : l ∉ R.bad)
    (a b a' b' : Fin n) (ab : a < b) (ab' : a' < b')
    (h : (frameLines F (R.pt (lower n)) R.dir l).cx a b =
      (frameLines F (R.pt (lower n)) R.dir l).cx a' b') : a = a' ∧ b = b' := by
  by_contra c
  set L := frameLines F (R.pt (lower n)) R.dir l
  set u := L.cx a b
  have m1 : L.y a u = L.y b u := (L.meet_iff (R.frame_slope_ne ne ab.ne) u).2 rfl
  have m2 : L.y a' u = L.y b' u := (L.meet_iff (R.frame_slope_ne ne ab'.ne) u).2 h
  have zero : ∀ {i j : Fin n} (t : ℝ), L.y i u = t → L.y j u = t →
      (F i).val (frame (R.pt (lower n)) R.dir l (u, t)) = 0 ∧
        (F j).val (frame (R.pt (lower n)) R.dir l (u, t)) = 0 := by
    intro i j t hi hj
    rw [val_frame F _ _ l i (ne i), val_frame F _ _ l j (ne j)]
    simp only [L] at hi hj
    rw [hi, hj, sub_self, mul_zero, mul_zero]
    exact ⟨rfl, rfl⟩
  obtain ⟨xa, xb⟩ := zero (L.y a u) rfl m1.symm
  obtain ⟨ya, yb⟩ := zero (L.y a' u) rfl m2.symm
  have PX := cramer_unique (R.det_ne ab.ne) xa xb
  have PY := cramer_unique (R.det_ne ab'.ne) ya yb
  by_cases same : cramer (F a) (F b) = cramer (F a') (F b')
  · -- four lines through one point: three distinct ones are concurrent
    obtain ⟨pa, pb⟩ := cramer_zero (R.det_ne ab.ne)
    obtain ⟨pa', pb'⟩ := cramer_zero (R.det_ne ab'.ne)
    rw [← same] at pa' pb'
    by_cases aa : a = a'
    · have bb : b ≠ b' := fun e => c ⟨aa, e⟩
      rw [← aa] at ab'
      exact R.no_concurrent ab.ne bb ab'.ne _ pa pb pb'
    · by_cases ba : a' = b
      · rw [ba] at ab'
        exact R.no_concurrent ab.ne ab'.ne (ab.trans ab').ne _ pa pb pb'
      · exact R.no_concurrent ab.ne (Ne.symm ba) aa _ pa pb pa'
  · -- otherwise the frame direction would be parallel to the joining segment
    have key : (cramer (F a) (F b) - cramer (F a') (F b')).1 * (R.dir.2 + l * R.dir.1) -
        (cramer (F a) (F b) - cramer (F a') (F b')).2 * (R.dir.1 - l * R.dir.2) = 0 := by
      rw [← PX, ← PY]
      simp only [frame, Prod.fst_sub, Prod.snd_sub]
      ring
    exact wedge_ne (sub_ne_zero.2 same) (R.dir_ne a) (R.frame_bad hl a b a' b') key

/-- (G4–G6) In a suitable sheared frame the lines `F` form a generic sweep. -/
theorem generic_frame : ∃ l : ℝ, (∀ i, Strict (top i) (coefB (F i) R.dir l)) ∧
    (frameLines F (R.pt (lower n)) R.dir l).Generic := by
  obtain ⟨l, hl, hs⟩ := exists_param (fun i => coefB (F i) R.dir 0) (fun i => coefA (F i) R.dir)
    top (fun i => by show Strict (top i) (coefB (F i) R.dir 0); rw [R.coefB_zero]; exact R.up i)
    R.bad
  have sg : ∀ i, Strict (top i) (coefB (F i) R.dir l) := by
    intro i
    have := hs i
    have e : coefB (F i) R.dir 0 + l * coefA (F i) R.dir = coefB (F i) R.dir l := by
      simp only [coefB, coefA]
      ring
    rwa [e] at this
  have ne : ∀ i, coefB (F i) R.dir l ≠ 0 := fun i h =>
    Strict.ne_zero (b := top i) (x := coefB (F i) R.dir l) (sg i) h
  refine ⟨l, sg, ⟨fun i j h => ?_, R.frame_cross ne hl⟩⟩
  by_contra ij
  exact R.frame_slope_ne ne ij h

end Fit

/-! ### Transfer, initial orders and reflection -/

theorem table_beq {D : Diagram n} {top : Fin n → Bool} (c : Cell n) (i : Fin n) :
    table (D.wiring top) c i = (D.cut c i == top i) := by
  rw [table, D.below_wiring]
  rfl

/-- (G7) A generic sweep in a frame where `F` is a positive multiple of its marked forms
has the same cut set as `D`. -/
theorem Fit.sameCuts {D : Diagram n} {top : Fin n → Bool} {F : Fin n → Form} (R : Fit D top F)
    {L : Lines n} (G : L.Generic) (Φ : Pt → Pt) (B : Fin n → ℝ) (hB : ∀ i, Strict (top i) (B i))
    (hΦ : ∀ i p, (F i).val (Φ p) = B i * (p.2 - L.y i p.1)) : D.SameCuts (Lines.diagram G) := by
  set E := Lines.diagram G
  have hD : fits (table (D.wiring top)) F :=
    ⟨R.pt, fun c i => by rw [table_beq]; exact R.sign c i⟩
  obtain ⟨z, hz⟩ := (Lines.stretch G).realizes top
  have hE : fits (table (E.wiring top)) F := by
    refine ⟨fun c => Φ (z c), fun c i => ?_⟩
    have h := hz c i
    rw [Stretch.form_val] at h
    rw [hΦ]
    have hb := hB i
    cases t : top i
    · rw [t] at hb h
      simp only [Bool.false_eq_true, if_false] at h
      rw [strict_false] at hb
      have e : B i * ((z c).2 - L.y i (z c).1) =
          (-B i) * ((Lines.stretch G).y i (z c).1 - (z c).2) := by
        simp only [Stretch.y, Lines.y, Lines.stretch]
        ring
      rw [e, strict_mul (by linarith)]
      exact h
    · rw [t] at hb h
      simp only [if_true] at h
      rw [strict_true] at hb
      have e : B i * ((z c).2 - L.y i (z c).1) = B i * ((z c).2 - (Lines.stretch G).y i (z c).1) :=
        rfl
      rw [e, strict_mul hb]
      exact h
  have pe : patterns (table (D.wiring top)) = patterns (table (E.wiring top)) :=
    ((complete (D.wiring top)).exact_cells hD).trans ((complete (E.wiring top)).exact_cells hE).symm
  have beq_cancel : ∀ {a b t : Bool}, (a == t) = (b == t) → a = b := by
    intro a b t; cases a <;> cases b <;> cases t <;> simp
  intro v
  constructor
  · rintro ⟨c, rfl⟩
    have : table (D.wiring top) c ∈ patterns (table (E.wiring top)) := by
      rw [← pe]; exact mem_image_of_mem _ (mem_univ c)
    obtain ⟨c', -, e⟩ := mem_image.1 this
    refine ⟨c', funext fun i => beq_cancel (t := top i) ?_⟩
    have := congrFun e i
    rwa [table_beq, table_beq] at this
  · rintro ⟨c, rfl⟩
    have : table (E.wiring top) c ∈ patterns (table (D.wiring top)) := by
      rw [pe]; exact mem_image_of_mem _ (mem_univ c)
    obtain ⟨c', -, e⟩ := mem_image.1 this
    refine ⟨c', funext fun i => beq_cancel (t := top i) ?_⟩
    have := congrFun e i
    rwa [table_beq, table_beq] at this

namespace Lines

/-- The swept diagram starts in order of decreasing slope. -/
theorem initial_lt_iff {L : Lines n} (G : L.Generic) (i j : Fin n) :
    (diagram G).initial i < (diagram G).initial j ↔ L.slope j < L.slope i := by
  by_cases ij : i = j
  · subst ij
    exact iff_of_false (lt_irrefl _) (lt_irrefl _)
  show L.rho (pt G 0) (pt_good G (Nat.zero_le _)) i <
    L.rho (pt G 0) (pt_good G (Nat.zero_le _)) j ↔ _
  rw [rho_lt_iff]
  have I0 := pt_inside G (Nat.zero_le (n.choose 2))
  obtain ⟨t, ht⟩ := exists_time G (cx_mem (L := L) ij)
  have u : pt G 0 < L.cx i j := ht ▸ I0.2 t (Nat.zero_le _)
  have d := L.diff_eq (slope_ne G ij) (pt G 0)
  constructor <;> intro h <;> nlinarith

/-- Lines reflected in the vertical axis. -/
def reflect (L : Lines n) : Lines n := ⟨fun i => -L.slope i, L.icept⟩

theorem reflect_y (L : Lines n) (i : Fin n) (x : ℝ) : L.reflect.y i x = L.y i (-x) := by
  simp only [reflect, y]
  ring

theorem reflect_cx (L : Lines n) (i j : Fin n) : L.reflect.cx i j = -L.cx i j := by
  simp only [reflect, cx]
  rw [show -L.slope i - -L.slope j = -(L.slope i - L.slope j) by ring, div_neg]

theorem Generic.reflect {L : Lines n} (G : L.Generic) : L.reflect.Generic where
  slope := fun i j h => G.slope (neg_inj.1 h)
  cross := fun a b a' b' ab ab' h => G.cross a b a' b' ab ab' (by
    rw [reflect_cx, reflect_cx] at h
    exact neg_inj.1 h)

end Lines

/-- Equivalences of `Fin n` inducing the same order are equal. -/
theorem rank_card (σ : Fin n ≃ Fin n) (i : Fin n) :
    (univ.filter fun j => σ j < σ i).card = (σ i).val := by
  rw [← Fin.card_Iio]
  apply Finset.card_nbij' (fun j => σ j) (fun k => σ.symm k)
  · intro j hj
    simpa using hj
  · intro k hk
    simpa using hk
  · intro j _
    simp
  · intro k _
    simp

theorem equiv_eq_of_lt_iff {σ τ : Fin n ≃ Fin n} (h : ∀ i j, σ i < σ j ↔ τ i < τ j) : σ = τ := by
  refine Equiv.ext fun i => Fin.ext ?_
  rw [← rank_card σ i, ← rank_card τ i]
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and, h]

/-! ### Assembly -/

/-- A realization of the cell signs can be swept generically with the original
initial ranks and the same crossing sequence on every labeled wire. -/
theorem Fit.generic_sequences {D : Diagram n} {top : Fin n → Bool} {F : Fin n → Form}
    (R : Fit D top F) :
    ∃ (L : Lines n) (G : L.Generic), D.initial = (Lines.diagram G).initial ∧
      ∀ i, loc D.initial D.word i = loc (Lines.diagram G).initial (Lines.diagram G).word i := by
  obtain ⟨l, sg, G⟩ := R.generic_frame
  have ne : ∀ i, coefB (F i) R.dir l ≠ 0 := fun i h =>
    Strict.ne_zero (b := top i) (x := coefB (F i) R.dir l) (sg i) h
  have hΦ : ∀ i p, (F i).val (frame (R.pt (lower n)) R.dir l p) =
      coefB (F i) R.dir l * (p.2 - (frameLines F (R.pt (lower n)) R.dir l).y i p.1) :=
    fun i p => val_frame F _ _ l i (ne i) p
  have done : ∀ {L' : Lines n} (G' : L'.Generic), D.SameCuts (Lines.diagram G') →
      (∀ i j, (Lines.diagram G').initial i < (Lines.diagram G').initial j ↔
        D.initial i < D.initial j) →
      ∃ (L : Lines n) (G : L.Generic), D.initial = (Lines.diagram G).initial ∧
        ∀ i, loc D.initial D.word i = loc (Lines.diagram G).initial (Lines.diagram G).word i := by
    intro L' G' hs ho
    have hi : D.initial = (Lines.diagram G').initial :=
      equiv_eq_of_lt_iff fun i j => (ho i j).symm
    exact ⟨L',G',hi,Diagram.loc_eq hs hi⟩
  have s1 := R.sameCuts G _ _ sg hΦ
  rcases Diagram.initial_dichotomy s1 with same | rev
  · exact done G s1 same
  · have s2 := R.sameCuts G.reflect (fun p => frame (R.pt (lower n)) R.dir l (-p.1, p.2)) _ sg
      (fun i p => by rw [hΦ, Lines.reflect_y])
    refine done G.reflect s2 fun i j => ?_
    rw [Lines.initial_lt_iff, ← rev j i, Lines.initial_lt_iff]
    simp only [Lines.reflect, neg_lt_neg_iff]

/-- `Raw.Recovers` holds for every raw diagram: a homogeneous realization of the
marked tope system yields a straight drawing of a commutation-equivalent diagram with
the same initial order. No oriented-matroid or Mandel theorem is used. -/
theorem recovers (D : Diagram n) (top : Fin n → Bool) : Recovers D top := by
  rintro ⟨F, hF⟩
  obtain ⟨R⟩ := Fit.nonempty (((complete (D.wiring top)).projective F).2 hF)
  obtain ⟨L,G,hi,hl⟩ := R.generic_sequences
  refine ⟨_,hi,comm_of_loc _ _ D.initial ?_,⟨Lines.stretch G⟩⟩
  exact fun i => by simpa only [← hi] using hl i

/-- The reduction of Section 5.2 for raw diagrams, without the recovery hypothesis: the
straight crossing threshold is reached exactly when a commutation-equivalent diagram
with the same initial order is stretchable. -/
theorem reduction_iff' [NeZero n] (D : Diagram n) (top : Fin n → Bool) :
    (∃ D' : Diagram n, D.initial = D'.initial ∧
      Relation.ReflTransGen FarSwap D.word D'.word ∧ Nonempty (Stretch D')) ↔
    (let W := rows (table (D.wiring top)) (upper n)
     target W ≤ (Split.opt Split.straight (Graph.ends W (.inr true) (.inr false)) : ℝ)) :=
  reduction_iff D top (recovers D top)

end MRCN.Arrangement.Sweep.Raw
