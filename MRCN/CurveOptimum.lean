import MRCN.CurveSides
import MRCN.SignTable
import MRCN.DiskOptimum
import MRCN.DiskFolding

/-! # Drawings with arbitrary supporting curves have the abstract optimum
Every pseudolinear drawing in the disk has an acyclic order type in which all
its crossing pairs still cross. So some x-monotone disk drawing of the same
graph has at least the same crossings, and every bound for the x-monotone
model holds for arbitrary supporting curves. No extension theorem is used.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace MRCN.Split.Pseudolinear
open Finset

namespace Wires
variable {I B X : Type} [LinearOrder I] [TopologicalSpace B] (W : Wires I B)

/-- Signs on the two sides of a common point are opposite. -/
theorem opposite {k l : I} (ne : k ≠ l) {p q r : Span} (pq : p < q) (qr : q < r)
    (h : W.sgn l (W.line k q) = 0) :
    (W.sgn l (W.line k p) = 1 ∧ W.sgn l (W.line k r) = -1) ∨
    (W.sgn l (W.line k p) = -1 ∧ W.sgn l (W.line k r) = 1) := by
  rcases lt_trichotomy (W.height k) (W.height l) with c | c | c
  · have e := (W.low_zero c q).1 h
    exact .inl ⟨(W.low _ _ c p).1.2 (e ▸ pq), (W.low _ _ c r).2.2 (e ▸ qr)⟩
  · rcases W.par k l ne c with a | a <;> rw [(a q).1] at h <;> exact absurd h (by decide)
  · have e := (W.high_zero c q).1 h
    exact .inr ⟨(W.high _ _ c p).2.2 (e ▸ pq), (W.high _ _ c r).1.2 (e ▸ qr)⟩

def val (s : SignType) : ℝ := if s = 1 then 1 else if s = -1 then -1 else 0

theorem val0 : val 0 = 0 := by
  rw [val, if_neg (by decide), if_neg (by decide)]

theorem val1 : val 1 = 1 := by rw [val, if_pos rfl]

theorem valm : val (-1) = -1 := by rw [val, if_neg (by decide), if_pos rfl]

theorem val_zero {s : SignType} : val s = 0 ↔ s = 0 := by
  have tri : ∀ s : SignType, s = 0 ∨ s = 1 ∨ s = -1 := by decide
  rcases tri s with rfl | rfl | rfl <;> simp [val]

theorem val_nonneg {s : SignType} : 0 ≤ val s ↔ 0 ≤ s := by
  have tri : ∀ s : SignType, s = 0 ∨ s = 1 ∨ s = -1 := by decide
  rcases tri s with rfl | rfl | rfl
  · rw [val0]; exact iff_of_true le_rfl le_rfl
  · rw [val1]; exact iff_of_true zero_le_one (by decide)
  · rw [valm]; exact iff_of_false (by norm_num) (by decide)

theorem val_nonpos {s : SignType} : val s ≤ 0 ↔ s ≤ 0 := by
  have tri : ∀ s : SignType, s = 0 ∨ s = 1 ∨ s = -1 := by decide
  rcases tri s with rfl | rfl | rfl
  · rw [val0]; exact iff_of_true le_rfl le_rfl
  · rw [val1]; exact iff_of_false (by norm_num) (by decide)
  · rw [valm]; exact iff_of_true (by norm_num) (by decide)

theorem val_opp {s t : SignType} (h : (s = 1 ∧ t = -1) ∨ (s = -1 ∧ t = 1)) :
    val s * val t < 0 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [val]

/-- The sign table of finitely many points. -/
def table [Fintype I] [Fintype X] (p : X → B) (inj : Function.Injective p) :
    Disk.SignTable X I where
  v := Disk.indexOf fun a => toLex (W.key (p a), Fintype.equivFin X a)
  v_inj := Disk.index_inj fun a b e =>
    (Fintype.equivFin X).injective (congrArg (fun x => (ofLex x).2) e)
  ht := Disk.indexOf (id : I → I)
  ht_inj := Disk.index_inj Function.injective_id
  gap i a := val (W.sgn i (p a))
  ordered := by
    intro i j a b ij ab ia ja ib jb
    rw [Disk.index_lt] at ij ab
    rw [val_nonneg] at ia jb
    rw [val_nonpos] at ja ib
    have ne : a ≠ b := by rintro rfl; exact lt_irrefl _ ab
    have lt := W.wedge_lt ij (inj.ne ne.symm) (c := p b) (b := p a) ⟨ib, jb⟩ ⟨ia, ja⟩
    rw [Prod.Lex.toLex_lt_toLex] at ab
    rcases ab with h | ⟨h, -⟩
    · exact lt_asymm h lt
    · exact lt.ne h.symm

end Wires

namespace Disk
open Antipodal
variable {R : ℝ}

namespace Curve
variable (C D : Curve R)

/-- The same curve read backwards. -/
def rev : Curve R where
  path := C.path.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩
  inj := C.inj.comp unitInterval.symm_bijective.injective
  rim := by simpa using C.rim0
  start := by simp [C.start]
  inner t h := C.inner _ ⟨unitInterval.symm_lt_symm.1 (by simpa using h.2) |> fun k => by
      simpa using unitInterval.symm_lt_symm.2 h.2,
    by simpa using unitInterval.symm_lt_symm.2 h.1⟩

variable {C D}

theorem Once.symm (h : C.Once D) : D.Once C := by
  rcases h with ⟨a, b, z, ⟨t, u, ht, hu, e, f⟩, uniq⟩ | ⟨a, b⟩
  · refine .inl ⟨a.symm, fun h => b ?_, z, ⟨u, t, hu, ht, f, e⟩, ?_⟩
    · rw [D.start, h, C.start, neg_neg]
    · rintro y ⟨u', t', hu', ht', f', e'⟩
      exact uniq y ⟨t', u', ht', hu', e', f'⟩
  · refine .inr ⟨a.imp Eq.symm fun h => ?_, fun t u ht hu e => b u t hu ht e.symm⟩
    rw [C.start, h, D.start, neg_neg]

private theorem symm_interior {t : unitInterval} (h : interior t) :
    interior (unitInterval.symm t) :=
  ⟨by simpa using unitInterval.symm_lt_symm.2 h.2, by simpa using unitInterval.symm_lt_symm.2 h.1⟩

theorem rev_path (t : unitInterval) : C.rev.path t = C.path (unitInterval.symm t) := rfl

theorem Once.rev_left (h : C.Once D) : C.rev.Once D := by
  have r1 : C.rev.path 1 = C.path 0 := by simp [rev_path]
  rcases h with ⟨a, b, z, ⟨t, u, ht, hu, e, f⟩, uniq⟩ | ⟨a, b⟩
  · refine .inl ⟨fun h => b ?_, fun h => a ?_, z, ⟨unitInterval.symm t, u, symm_interior ht, hu,
      by simpa [rev_path] using e, f⟩, ?_⟩
    · rw [D.start, ← h, r1, C.start, neg_neg]
    · rw [r1, C.start, D.start] at h; exact neg_injective h
    · rintro y ⟨t', u', ht', hu', e', f'⟩
      exact uniq y ⟨_, u', symm_interior ht', hu', e', f'⟩
  · refine .inr ⟨?_, fun t u ht hu => b _ u (symm_interior ht) hu⟩
    rw [r1]
    rcases a with a | a
    · right; rw [C.start, D.start, a]
    · left; rw [C.start, a, D.start, neg_neg]

open scoped Classical in
/-- Read a curve so that it ends on the right half of the circle. -/
def orient (C : Curve R) : Curve R := if RightEnd (C.path 1) then C else C.rev

theorem orient_right (hR : 0 < R) : RightEnd (C.orient.path 1) := by
  unfold orient
  split
  · assumption
  · rename_i h
    have r1 : C.rev.path 1 = -C.path 1 := by simp [rev_path, C.start]
    rw [r1]
    unfold RightEnd at h ⊢
    simp only [Prod.fst_neg, Prod.snd_neg]
    push_neg at h
    rcases h.1.eq_or_lt with a | a
    · right
      refine ⟨by rw [a, neg_zero], neg_pos.2 (lt_of_le_of_ne (h.2 a) fun b => ?_)⟩
      have := C.rim
      simp only [normSq, a, b] at this
      norm_num at this
      exact hR.ne this
    · exact .inl (neg_pos.2 a)

theorem Once.orient (h : C.Once D) : C.orient.Once D.orient := by
  unfold Curve.orient
  split <;> split
  · exact h
  · exact h.symm.rev_left.symm
  · exact h.rev_left
  · exact h.rev_left.symm.rev_left.symm

theorem orient_point {t : unitInterval} (h : interior t) :
    ∃ u, interior u ∧ C.orient.path u = C.path t := by
  unfold orient
  split
  · exact ⟨t, h, rfl⟩
  · exact ⟨unitInterval.symm t, symm_interior h, by simp [rev_path]⟩

/-- An arc on a curve moves along it in one direction. -/
theorem monotone_on {a : unitInterval → Pt} (ca : Continuous a) (ia : Function.Injective a)
    (on : ∀ t, ∃ u, interior u ∧ C.path u = a t) :
    ∃ f : unitInterval → Span, (∀ t, C.path (inn (f t)) = a t) ∧
      (StrictMono f ∨ StrictAnti f) := by
  choose u hu e using on
  have emb := (C.path.continuous.isClosedEmbedding C.inj).isEmbedding
  have cu : Continuous u := by
    rw [emb.continuous_iff]
    exact ca.congr fun t => (e t).symm
  have iu : Function.Injective u := fun s t h => ia (by rw [← e s, ← e t, h])
  refine ⟨fun t => ⟨u t, hu t⟩, e, ?_⟩
  rcases cu.strictMono_of_inj_boundedOrder' iu with m | m
  · exact .inl fun s t h => m h
  · exact .inr fun s t h => m h

end Curve

variable {X I : Type} [Fintype X] [Fintype I] {G : I → Pair X} {arc : I → unitInterval → Pt}

/-- Every crossing of a curved drawing survives in one acyclic order type. -/
theorem CurveDrawing.completion (D : CurveDrawing G arc) :
    ∃ t : Turns X, t.Acyclic ∧ ∀ i j, arcCross G arc i j → t.cross (G i) (G j) := by
  let K i := (D.curve i).orient
  let key : I → ℝ ×ₗ Fin (Fintype.card I) := fun i =>
    toLex (((K i).path 1).2, Fintype.equivFin I i)
  have ik : Function.Injective key := fun a b e =>
    (Fintype.equivFin I).injective (congrArg (fun x => (ofLex x).2) e)
  letI : LinearOrder I := LinearOrder.lift' key ik
  obtain ⟨W, sg, ln⟩ := curves_wires (J := I) D.pos K (fun i => Curve.orient_right D.pos)
    (fun i j ne => (D.once i j ne).orient) (fun i j h => by
      have h' : key i < key j := h
      rcases Prod.Lex.toLex_lt_toLex.1 h' with a | a
      · exact a.le
      · exact a.1.le)
  let p : X → Open D.radiusSq := fun a => ⟨D.pt a, D.inside a⟩
  have ip : Function.Injective p := fun a b e => D.inj (congrArg Subtype.val e)
  let T := W.table p ip
  have track (i : I) := Curve.monotone_on (C := K i) (D.cont i) (D.embedded i) fun t => by
    obtain ⟨u, hu, e⟩ := D.onCurve i t
    obtain ⟨w, hw, f⟩ := Curve.orient_point (C := D.curve i) hu
    exact ⟨w, hw, f.trans e.symm⟩
  choose f hf mono using track
  have at0 (i : I) : W.line i (f i 0) = p (G i).1 := Subtype.ext (by
    rw [ln, hf, D.start])
  have at1 (i : I) : W.line i (f i 1) = p (G i).2 := Subtype.ext (by
    rw [ln, hf, D.finish])
  have g0 (i : I) : T.gap i (G i).1 = 0 :=
    Wires.val_zero.2 ((W.zero i _).2 ⟨_, at0 i⟩)
  have g1 (i : I) : T.gap i (G i).2 = 0 :=
    Wires.val_zero.2 ((W.zero i _).2 ⟨_, at1 i⟩)
  have apart {i j : I} (ne : i ≠ j) {s t : unitInterval} (hs : interior s)
      (e : arc i s = arc j t) : T.gap j (G i).1 * T.gap j (G i).2 < 0 := by
    have z : W.sgn j (W.line i (f i s)) = 0 :=
      (W.zero j _).2 ⟨f j t, Subtype.ext (by rw [ln, ln, hf, hf, e])⟩
    change Wires.val (W.sgn j (p (G i).1)) * Wires.val (W.sgn j (p (G i).2)) < 0
    rw [← at0, ← at1]
    rcases mono i with m | m
    · exact Wires.val_opp (W.opposite ne (m hs.1) (m hs.2) z)
    · rw [mul_comm]
      exact Wires.val_opp (W.opposite ne (m hs.2) (m hs.1) z)
  refine ⟨T.rays.turns, T.acyclic, ?_⟩
  rintro i j ⟨sep, hi, hj, s, t, hs, ht, e⟩
  have ne : i ≠ j := by rintro rfl; exact sep.1 rfl
  exact T.crosses (i := i) (j := j) hi hj sep (g0 i) (g1 i) (g0 j) (g1 j)
    (apart ne hs e) (apart ne.symm ht e.symm)

/-- Some drawing with x-monotone supports keeps every crossing. -/
theorem CurveDrawing.dominated (D : CurveDrawing G arc) :
    ∃ a, ∃ _ : Drawing G a, ∀ i j, arcCross G arc i j → arcCross G a i j := by
  obtain ⟨t, ac, keep⟩ := D.completion
  obtain ⟨a, _, E, exactly⟩ := disk_representation D.simple t ac
  exact ⟨a, E, fun i j h => (E.proper_iff i j).1 ((exactly i j).2 (keep i j h))⟩

/-- The same comparison for every nonnegative weight. -/
theorem CurveDrawing.total_le (D : CurveDrawing G arc) :
    ∃ a, ∃ E : Drawing G a, ∀ w : I → ℝ, (∀ i, 0 ≤ w i) → arcTotal G arc w ≤ E.total w := by
  obtain ⟨a, E, keep⟩ := D.dominated
  refine ⟨a, E, fun w hw => ?_⟩
  rw [E.total_eq]
  unfold arcTotal
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases h : rank i < rank j
  · simp only [if_pos h]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw i) (hw j))
    by_cases q : arcCross G arc i j
    · simp [mark, q, keep i j q]
    · simpa [mark, q] using mark_nn (arcCross G a i j)
  · simp only [if_neg h, le_refl]

/-- Proposition 3.1 for pseudolinear drawings in a disk with arbitrary supporting
curves: the maximum equals the abstract optimum. -/
theorem curve_optimum (simple : Graph.Simple G) :
    IsGreatest (curveScores G (fun _ => 1)) (opt abstractOrders G : ℝ) := by
  obtain ⟨⟨a, E, e⟩, upper⟩ := optimum simple
  refine ⟨e ▸ E.mem_curve _, ?_⟩
  rintro _ ⟨b, ⟨D⟩, rfl⟩
  obtain ⟨c, F, h⟩ := D.total_le
  exact (h _ fun _ => zero_le_one).trans (upper ⟨c, F, rfl⟩)

/-- Proposition 6.1 for arbitrary supporting curves and nonnegative weights. -/
theorem CurveDrawing.folding (D : CurveDrawing G arc) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ d : X → Pt, Lattice.Generic d ∧ (∃ q, Function.Injective q ∧ Split.curve q d) ∧
      arcTotal G arc w ≤ 2 * Fold.total G w (geom d) := by
  obtain ⟨a, E, h⟩ := D.total_le
  obtain ⟨d, gd, c, k⟩ := E.folding w hw
  exact ⟨d, gd, c, (h w hw).trans k⟩

/-- Thresholds for curved drawings are thresholds for abstract order types. -/
theorem curve_threshold (simple : Graph.Simple G) (k : ℕ) :
    (∃ a, Nonempty (CurveDrawing G a) ∧ (k : ℝ) ≤ arcTotal G a (fun _ => 1)) ↔
      k ≤ opt abstractOrders G := by
  obtain ⟨⟨a, D, e⟩, upper⟩ := curve_optimum simple
  constructor
  · rintro ⟨b, E, h⟩
    exact Nat.cast_le.1 (h.trans (upper ⟨b, E, rfl⟩))
  · intro h
    exact ⟨a, D, by rw [e]; exact Nat.cast_le.2 h⟩

end Disk
end MRCN.Split.Pseudolinear
