import MRCN.PlanarTape

/-! # NP-completeness on Turing machines (1.3 and 3.3)

`NPTime` is membership with a polynomial-time multitape verifier. `SatHard`
is hardness by a polynomial-time map from 3SAT. The Cook–Levin theorem, that
3SAT is NP-complete, is cited and not proved here. -/
set_option autoImplicit false
namespace MRCN.Num
open Split hiding no
open DenseOut StarOut Charge
open Split.Sat (satYes)
open Split.Chain.Lists (cubicCross)

/-- 3SAT reduces to L by a polynomial-time multitape Turing machine. -/
def SatHard (L : Bits → Prop) : Prop := ∃ f, PolyTime f ∧ ∀ x, satYes x ↔ L (f x)

/-- A threshold on all simple graphs is as hard as on the restricted class. -/
theorem exact_cross {d : ℕ} (hd : d ≤ 1) (κ : Kind) (x : Bits) :
    satYes x ↔ crossLanguage κ (chain Split.Sat.program (Split.Chain.Lists.Exact.program d) x).1 :=
  ⟨fun h => Split.Chain.Lists.cubic_cross ((Split.Sat.exact_iff hd κ x).mp h),
    fun h => (Split.Sat.correct x).mpr ((Split.Chain.Lists.Exact.correct hd κ _).2 h)⟩

/-- The exact half of Theorem 1.3. For d = 1 one Turing machine maps 3SAT to
connected cubic graphs, and for d = 0 to connected 2-degenerate graphs with
two vertices of degree two. The output is a yes instance on the class exactly
for satisfiable formulas, and exactly when it is a yes instance on all graphs.
Membership holds on all simple graphs, so the class is a promise there. -/
theorem restricted_complete {d : ℕ} (hd : d ≤ 1) :
    (∃ f, PolyTime f ∧ ∀ x, (satYes x ↔ cubicCross .convex d (f x)) ∧ (satYes x ↔ crossLanguage .convex (f x)) ∧
      (satYes x ↔ cubicCurve d (f x)) ∧ (satYes x ↔ curveLanguage (f x))) ∧
    NPTime (crossLanguage .convex) ∧ NPTime curveLanguage := by
  refine ⟨⟨_, (cubic_tape hd).1, fun x => ⟨(cubic_tape hd).2 .convex x, exact_cross hd .convex x, ?_, ?_⟩⟩, convex_np, curve_np⟩
  · exact sat_curve hd x
  · rw [curve_language]; exact exact_cross hd .pseudolinear x

/-- The convex threshold is NP-complete. -/
theorem convex_complete : NPTime (crossLanguage .convex) ∧ SatHard (crossLanguage .convex) :=
  ⟨convex_np, _, (cubic_tape le_rfl).1, exact_cross le_rfl .convex⟩

/-- The threshold for arbitrary pseudolinear curves is NP-complete. -/
theorem curve_complete : NPTime curveLanguage ∧ SatHard curveLanguage :=
  ⟨curve_np, _, (cubic_tape le_rfl).1, fun x => by rw [curve_language]; exact exact_cross le_rfl .pseudolinear x⟩
end MRCN.Num
