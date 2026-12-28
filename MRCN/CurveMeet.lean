import MRCN.CrossingPaths
import MRCN.CurveDrawing

/-! # Crossing paths for curves in the disk model -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk
open Antipodal

/-- The planar cross product. -/
def cr (p q : Pt) : ℝ := p.1 * q.2 - p.2 * q.1

private def cx (p : Pt) : ℂ := ⟨p.1, p.2⟩

private theorem cx_eq (p : Pt) : cx p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [cx]

private theorem cx_cont : Continuous cx := by
  have h : Continuous fun p : Pt => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  exact h.congr fun p => (cx_eq p).symm

private theorem cx_neg (p : Pt) : cx (-p) = -cx p := by
  apply Complex.ext <;> simp [cx]

private theorem cx_inj {p q : Pt} (h : cx p = cx q) : p = q := by
  have a := congrArg Complex.re h
  have b := congrArg Complex.im h
  simp only [cx] at a b
  exact Prod.ext a b

private theorem cx_wedge (p q : Pt) : wedge (cx p) (cx q) = cr p q := by
  simp only [wedge, cx, cr]

/-- A curve across the disk is met by every path in the disk between circle
points on different sides of its ends. -/
theorem Curve.meets {R : ℝ} (C : Curve R) (e : C(unitInterval, Pt))
    (inside : ∀ t, normSq (e t) ≤ R) (e0 : normSq (e 0) = R) (e1 : normSq (e 1) = R)
    (w0 : 0 < cr (C.path 1) (e 0)) (w1 : cr (C.path 1) (e 1) < 0) :
    ∃ s t, C.path s = e t := by
  have n (p : Pt) : Complex.normSq (cx p) = normSq p := by
    simp only [Complex.normSq_apply, cx, normSq]; ring
  have rim0 : normSq (C.path 0) = R := by
    rw [C.start]; refine Eq.trans ?_ C.rim; simp only [normSq, Prod.fst_neg, Prod.snd_neg, neg_sq]
  have ins (t) : normSq (C.path t) ≤ R := by
    by_cases a : t = 0
    · rw [a, rim0]
    by_cases b : t = 1
    · rw [b, C.rim]
    exact (C.inner t ⟨unitInterval.pos_iff_ne_zero.2 a, unitInterval.lt_one_iff_ne_one.2 b⟩).le
  let c : C(unitInterval, ℂ) := ⟨fun t => cx (C.path t), cx_cont.comp C.path.continuous⟩
  let d : C(unitInterval, ℂ) := ⟨fun t => cx (e t), cx_cont.comp e.continuous⟩
  have hc (t) : c t = cx (C.path t) := by simp only [c, ContinuousMap.coe_mk]
  have hd (t) : d t = cx (e t) := by simp only [d, ContinuousMap.coe_mk]
  clear_value c d
  obtain ⟨s, t, h⟩ := paths_meet (R := R) c d (p := cx (C.path 1))
    (by rw [hc, C.start, cx_neg]) (hc 1) (by rw [n, C.rim])
    (fun s => by rw [hc, n]; exact ins s) (fun t => by rw [hd, n]; exact inside t)
    (by rw [hd, n, e0]) (by rw [hd, n, e1])
    (by rw [hd, cx_wedge]; exact w0) (by rw [hd, cx_wedge]; exact w1)
  rw [hc, hd] at h
  exact ⟨s, t, cx_inj h⟩

end MRCN.Split.Pseudolinear.Disk
