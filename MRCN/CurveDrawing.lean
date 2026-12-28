import MRCN.MarkedOptimum
import MRCN.OrderMaximum

/-! # Pseudolinear drawings with arbitrary supporting curves
Each edge lies on its own simple curve across a round disk with antipodal
ends. Two supports share exactly one point of the projective plane: either
one interior point, or their common pair of terminals. No support has to be
the graph of a function of x. Theorem 1.4 holds for this definition, because
the drawing in the Lean disk model is one of these drawings.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk
open Antipodal
variable {X I : Type} {G : I → Pair X} {R : ℝ}

/-- A simple curve across the round disk with antipodal terminals. -/
structure Curve (R : ℝ) where
  path : C(unitInterval, Pt)
  inj : Function.Injective path
  rim : normSq (path 1) = R
  start : path 0 = -path 1
  inner : ∀ t, interior t → normSq (path t) < R

/-- One common point after antipodal terminals are identified. -/
def Curve.Once (c d : Curve R) : Prop :=
  (c.path 1 ≠ d.path 1 ∧ c.path 1 ≠ d.path 0 ∧
    ∃! z, ∃ t u, interior t ∧ interior u ∧ c.path t = z ∧ d.path u = z) ∨
  ((c.path 1 = d.path 1 ∨ c.path 1 = d.path 0) ∧
    ∀ t u, interior t → interior u → c.path t ≠ d.path u)

structure CurveDrawing (G : I → Pair X) (arc : I → unitInterval → Pt) where
  simple : Graph.Simple G
  radiusSq : ℝ
  pos : 0 < radiusSq
  curve : I → Curve radiusSq
  pt : X → Pt
  inj : Function.Injective pt
  inside : ∀ a, normSq (pt a) < radiusSq
  start : ∀ i, arc i 0 = pt (G i).1
  finish : ∀ i, arc i 1 = pt (G i).2
  cont : ∀ i, Continuous (arc i)
  embedded : ∀ i, Function.Injective (arc i)
  avoids : ∀ i t, interior t → ∀ a, arc i t ≠ pt a
  onCurve : ∀ i t, ∃ u, interior u ∧ arc i t = (curve i).path u
  once : ∀ i j, i ≠ j → (curve i).Once (curve j)

private theorem scale_abs {d : ℝ} (hd : 0 < d) {t : unitInterval} (ht : interior t) :
    |(2 * (t : ℝ) - 1) * d| < d := by
  have h0 : (0 : ℝ) < t := ht.1
  have h1 : (t : ℝ) < 1 := ht.2
  rw [abs_lt]
  constructor <;> nlinarith

/-- The chord read from left to right. -/
def Chord.toCurve (c : Chord R) : Curve R where
  path := ⟨fun t => ((2 * (t : ℝ) - 1) * c.d, c.fn ((2 * (t : ℝ) - 1) * c.d)), by fun_prop⟩
  inj := by
    intro s t e
    have h : (2 * (s : ℝ) - 1) * c.d = (2 * (t : ℝ) - 1) * c.d := congrArg Prod.fst e
    have := mul_right_cancel₀ c.pos.ne' h
    exact Subtype.ext (by linarith)
  rim := by
    have e : (2 * ((1 : unitInterval) : ℝ) - 1) * c.d = c.d := by norm_num
    simp only [ContinuousMap.coe_mk, normSq, e]
    exact c.boundary
  start := by
    have e : (2 * ((1 : unitInterval) : ℝ) - 1) * c.d = c.d := by norm_num
    have f : (2 * ((0 : unitInterval) : ℝ) - 1) * c.d = -c.d := by norm_num
    simp only [ContinuousMap.coe_mk, e, f, c.antipodal]
    rfl
  inner t ht := c.inside _ (scale_abs c.pos ht)

theorem Chord.path_one (c : Chord R) : c.toCurve.path 1 = (c.d, c.height) := by
  have e : (2 * ((1 : unitInterval) : ℝ) - 1) * c.d = c.d := by norm_num
  simp only [Chord.toCurve, ContinuousMap.coe_mk, e, Chord.height]

theorem Chord.reach (c : Chord R) {x : ℝ} (hx : |x| < c.d) :
    ∃ t, interior t ∧ c.toCurve.path t = (x, c.fn x) := by
  obtain ⟨l, r⟩ := abs_lt.mp hx
  have p := c.pos
  have a : 0 < (x / c.d + 1) / 2 := by
    have : -1 < x / c.d := by rw [lt_div_iff₀ p]; linarith
    linarith
  have b : (x / c.d + 1) / 2 < 1 := by
    have : x / c.d < 1 := by rw [div_lt_one p]; exact r
    linarith
  refine ⟨⟨(x / c.d + 1) / 2, a.le, b.le⟩, ⟨a, b⟩, ?_⟩
  have e : (2 * ((x / c.d + 1) / 2) - 1) * c.d = x := by
    field_simp
    ring
  simp only [Chord.toCurve, ContinuousMap.coe_mk, e]

theorem Chord.on_graph (c : Chord R) (t : unitInterval) :
    c.fn (c.toCurve.path t).1 = (c.toCurve.path t).2 := rfl

theorem CrossOnce.once {c d : Chord R} (h : CrossOnce c d) : c.toCurve.Once d.toCurve := by
  obtain ⟨z, s, zc, zd, ex, hs⟩ := h
  refine Or.inl ⟨?_, ?_, ?_⟩
  · rw [c.path_one, d.path_one]
    intro e
    have : c.height = d.height := congrArg Prod.snd e
    rw [this, sub_self, mul_zero] at hs
    exact lt_irrefl _ hs
  · rw [d.toCurve.start, c.path_one, d.path_one]
    intro e
    have : c.d = -d.d := congrArg Prod.fst e
    linarith [c.pos, d.pos]
  · obtain ⟨t, ht, et⟩ := c.reach zc
    obtain ⟨u, hu, eu⟩ := d.reach zd
    refine ⟨(z, c.fn z), ⟨t, u, ht, hu, et, by rw [eu, ex.meet]⟩, ?_⟩
    rintro y ⟨v, w, _, _, ev, ew⟩
    have hc := c.on_graph v
    have hd := d.on_graph w
    rw [ev] at hc
    rw [ew] at hd
    have x : y.1 = z := ex.unique (hc.trans hd.symm)
    exact Prod.ext x (by rw [← hc, x])

/-- Every drawing with x-monotone supports is a drawing with curved supports. -/
def Drawing.toCurve {arc : I → unitInterval → Pt} (D : Drawing G arc) : CurveDrawing G arc where
  simple := D.simple
  radiusSq := D.A.radiusSq
  pos := D.A.pos
  curve i := (D.A.line i).toCurve
  pt := D.pt
  inj := D.inj
  inside := D.inside
  start := D.start
  finish := D.finish
  cont := D.cont
  embedded := D.arc_injective
  avoids := D.avoids
  onCurve i t := by
    obtain ⟨u, hu, e⟩ := (D.A.line i).reach (D.onLine i t).1
    exact ⟨u, hu, by rw [e, (D.onLine i t).2]⟩
  once i j ne := (D.A.cross i j ne).once

variable [Fintype I]

/-- Crossing scores over any class of drawings have a maximum, since they
depend only on a finite Boolean crossing table. -/
theorem class_attained {Q : Type} (P : (I → unitInterval → Q) → Prop) {w : I → ℝ}
    (h : {v | ∃ a, P a ∧ arcTotal G a w = v}.Nonempty) :
    ∃ v, IsGreatest {v | ∃ a, P a ∧ arcTotal G a w = v} v := by
  classical
  let val (t : I → I → Bool) : ℝ :=
    ∑ i, ∑ j, if rank i < rank j then w i * w j * mark (t i j = true) else 0
  have finite : {v | ∃ a, P a ∧ arcTotal G a w = v}.Finite := by
    apply (Set.finite_range val).subset
    rintro _ ⟨a, _, rfl⟩
    refine ⟨fun i j => decide (arcCross G a i j), ?_⟩
    simp only [val, arcTotal, decide_eq_true_eq]
  obtain ⟨a, m⟩ := h
  obtain ⟨v, hv, best⟩ := Finset.exists_max_image finite.toFinset id
    ⟨a, finite.mem_toFinset.mpr m⟩
  exact ⟨v, finite.mem_toFinset.mp hv, fun y hy => best y (finite.mem_toFinset.mpr hy)⟩

/-- Total weight of the proper crossings, over all curved drawings. -/
def curveScores (G : I → Pair X) (w : I → ℝ) : Set ℝ :=
  {v | ∃ a, Nonempty (CurveDrawing G a) ∧ arcTotal G a w = v}

theorem Drawing.mem_curve {a : I → unitInterval → Pt} (D : Drawing G a) (w : I → ℝ) :
    D.total w ∈ curveScores G w :=
  ⟨a, ⟨D.toCurve⟩, (D.total_eq w).symm⟩

theorem curve_attained {w : I → ℝ} (h : (curveScores G w).Nonempty) :
    ∃ v, IsGreatest (curveScores G w) v := class_attained _ h

end MRCN.Split.Pseudolinear.Disk

namespace MRCN.Example.Witness
open Split Split.Pseudolinear

/-- The gap holds for every class of drawings that contains the drawings with
x-monotone supports. In particular it does not matter whether the definition
asks supports to cross or only to share exactly one point. -/
theorem class_separation (P : (Graph.Label fixed → unitInterval → Pt) → Prop)
    (h : ∀ a, Nonempty (Disk.Drawing (Graph.ends fixed 0 1) a) → P a) :
    ∃ p r : ℝ,
      IsGreatest {v | ∃ a, P a ∧ arcTotal (Graph.ends fixed 0 1) a (fun _ => 1) = v} p ∧
      IsGreatest (Set.range (Graph.properCount fixed 0 1)) r ∧ r + 104 ≤ p := by
  obtain ⟨_, r, ⟨⟨a, D, rfl⟩, _⟩, hr, _, gap⟩ := disk_optimum_gap
  have m : D.total (fun _ => 1) ∈
      {v | ∃ a, P a ∧ arcTotal (Graph.ends fixed 0 1) a (fun _ => 1) = v} :=
    ⟨a, h a ⟨D⟩, (D.total_eq _).symm⟩
  obtain ⟨p, hp⟩ := Disk.class_attained P ⟨_, m⟩
  exact ⟨p, r, hp, hr, gap.trans (hp.2 m)⟩

/-- Theorem 1.4 for pseudolinear drawings in a disk with arbitrary supporting
curves, together with the same gap between abstract and realizable orders. -/
theorem separation :
    Graph.Simple (Graph.ends fixed 0 1) ∧
    Fintype.card (Graph.Vertex fixed) = 1164 ∧ Fintype.card (Graph.Label fixed) = 41597 ∧
    (∃ p r : ℝ, IsGreatest (Disk.curveScores (Graph.ends fixed 0 1) (fun _ => 1)) p ∧
      IsGreatest (Set.range (Graph.properCount fixed 0 1)) r ∧ r + 104 ≤ p) ∧
    opt realOrders (Graph.ends fixed 0 1) + 104 ≤ opt abstractOrders (Graph.ends fixed 0 1) := by
  obtain ⟨simple, vertices, edges, _⟩ := graph_bound
  exact ⟨simple, vertices, edges,
    class_separation _ (fun _ ⟨D⟩ => ⟨D.toCurve⟩), abstract_gap⟩

end MRCN.Example.Witness
