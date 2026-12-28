import MRCN.PlanarClass
import MRCN.SatHard
import MRCN.CurveOptimum
import MRCN.PseudolinearNP
import MRCN.StarBounds

/-! # Bit-list statements for drawings with curved supports

The counted programs of 1.3, 3.3, 3.5 and 3.9 are stated for optima over
abstract order types. A pseudolinear drawing in the paper lies in a disk and
has arbitrary supporting curves. By `Disk.curve_optimum` the two optima agree
on simple graphs, so every one of these statements holds for such drawings. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Split
open StarOut DenseOut Charge Pseudolinear

section
variable {N : ℕ} {es : List (ℕ × ℕ)}

/-- Some disk drawing with arbitrary supporting curves has at least K crossings. -/
def Drawable (h : Plain N es) (K : ℕ) : Prop :=
  ∃ arc, Nonempty (Disk.CurveDrawing (table N es h.1) arc) ∧ (K:ℝ) ≤ arcTotal (table N es h.1) arc fun _ => 1

theorem drawable_iff (h : Plain N es) (K : ℕ) : Drawable h K ↔ K ≤ Kind.pseudolinear.best (table N es h.1) :=
  Disk.curve_threshold (table_simple h) K

/-- The pseudolinear optimum is the largest crossing number of such a drawing. -/
theorem curve_best (h : Plain N es) :
    IsGreatest (Disk.curveScores (table N es h.1) fun _ => 1) (Kind.pseudolinear.best (table N es h.1) : ℝ) :=
  Disk.curve_optimum (table_simple h)
end

/-- The pseudolinear crossing threshold for drawings in the disk. -/
def curveLanguage (y : Bits) : Prop := ∃ N K es, ∃ h : Plain N es, y = graphBits N K es ∧ Drawable h K

theorem curve_language : curveLanguage = crossLanguage .pseudolinear := by
  funext y
  simp only [curveLanguage, crossLanguage, drawable_iff]

/-- Corollary 3.3 on bit lists: certificates and a counted checker. -/
def curveVerifier : Cert.Verifier curveLanguage (Cert.verify Cert.orderF Cert.hitsC) :=
  curve_language ▸ Cert.pseudolinearVerifier

/-- Corollary 3.5 on bit lists: threshold MaxCut reduces to curved drawings. -/
def starCurve {q : ℕ} (hq : 0 < q) : Reduction StarOut.cutLanguage curveLanguage (StarOut.program q) :=
  curve_language ▸ starMap hq .pseudolinear

/-- The curved threshold on the two classes of Theorem 1.3. -/
def cubicCurve (d : ℕ) (y : Bits) : Prop := ∃ N K es, ∃ h : Plain N es,
  (d = 1 → ConnectedCubic (table N es h.1)) ∧ (d = 0 → TwoShort (table N es h.1)) ∧ y = graphBits N K es ∧ Drawable h K

theorem cubic_curve (d : ℕ) : cubicCurve d = Chain.Lists.cubicCross .pseudolinear d := by
  funext y
  simp only [cubicCurve, Chain.Lists.cubicCross, drawable_iff]

/-- Theorem 1.3 for curved drawings, from 3SAT, on every bit list. -/
theorem sat_curve {d : ℕ} (hd : d ≤ 1) (x : Bits) :
    Sat.satYes x ↔ cubicCurve d (chain Sat.program (Chain.Lists.Exact.program d) x).1 := by
  rw [cubic_curve]; exact Sat.exact_iff hd .pseudolinear x

/-- The curved threshold on the graphs of Theorem 3.9. -/
def planarCurve (y : Bits) : Prop := ∃ N K es, ∃ h : Plain N es,
  Planar.Shape (table N es h.1) ∧ y = graphBits N K es ∧ Drawable h K

theorem planar_curve : planarCurve = PlanarOut.planarCross .pseudolinear := by
  funext y
  simp only [planarCurve, PlanarOut.planarCross, drawable_iff]

/-- Theorem 3.9 for curved drawings, on bit lists. -/
def planarCurves : Chain.Lists.GapReduction PlanarOut.fasArcs (fun x => ¬PlanarOut.fasLanguage x) planarCurve PlanarOut.program :=
  planar_curve ▸ PlanarOut.planarShape .pseudolinear

end MRCN.Split
