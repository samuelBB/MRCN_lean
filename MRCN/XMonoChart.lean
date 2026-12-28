import MRCN.OrderBridge

/-!
# x-monotone pseudolinear configurations

`XMono X` is a concrete model of a generalized configuration in `ℝ²`:
points with distinct abscissae and, for every pair, a curve `y = fn e x`
through both points. Two different curves meet, and their difference is
strictly monotone, so they cross exactly once and transversally. Graphs of
such functions form an x-monotone pseudoline arrangement (the wiring-diagram
model). `CurveOptimum` treats arbitrary supporting curves in the disk.

`XMono.chart` builds the `Chart` interface of PseudolinearSweep from these
data with no further hypotheses (`chart`). With a simple graph, uniformity
gives the `Extension` (`extension`), and `represents` discharges
`Represents G (drawn G) t` whenever the chart is compatible with `t` and
uniform. `drawing_gap_xmono` then gives the Theorem 1.4 gap for x-monotone
pseudolinear drawings from a single compatible uniform x-monotone
configuration of the witness order `orders.turns`. `CrossChart` relaxes the
strict monotonicity to a single sign change, and `Witness.separation` in
`CurveDrawing` proves the gap without a hypothesis.
-/

set_option autoImplicit false
noncomputable section
namespace MRCN.Split.Pseudolinear
open Set

/-- An x-monotone generalized configuration with pairwise monotone differences. -/
structure XMono (X : Type) where
  pt : X → ℝ × ℝ
  x_inj : Function.Injective fun a => (pt a).1
  fn : Pair X → C(ℝ, ℝ)
  swap : ∀ e, fn e.swap = fn e
  through : ∀ e, fn e (pt e.1).1 = (pt e.1).2
  meet : ∀ e f, fn e ≠ fn f → ∃ x, fn e x = fn f x
  mono : ∀ e f, fn e ≠ fn f →
    StrictMono (fun x => fn f x - fn e x) ∨ StrictAnti (fun x => fn f x - fn e x)

namespace XMono
variable {X : Type} (M : XMono X)

theorem through' (e : Pair X) : M.fn e (M.pt e.2).1 = (M.pt e.2).2 := by
  have := M.through e.swap
  rwa [M.swap] at this

/-- Abscissa along the join of `e` at parameter `t`. -/
def xof (e : Pair X) (t : ℝ) : ℝ := (1 - t) * (M.pt e.1).1 + t * (M.pt e.2).1

theorem xof_injective {e : Pair X} (h : e.1 ≠ e.2) : Function.Injective (M.xof e) := by
  intro s t hst
  have ne : (M.pt e.1).1 ≠ (M.pt e.2).1 := fun q => h (M.x_inj q)
  have : (s - t) * ((M.pt e.2).1 - (M.pt e.1).1) = 0 := by unfold xof at hst; linarith
  rcases mul_eq_zero.1 this with z | z
  · linarith
  · exact absurd (by linarith) ne

def joinMap (e : Pair X) : C(unitInterval, ℝ × ℝ) :=
  ⟨fun t => (M.xof e t, M.fn e (M.xof e t)), by unfold xof; fun_prop⟩

def sideMap (e : Pair X) : C(ℝ × ℝ, ℝ) := ⟨fun p => p.2 - M.fn e p.1, by fun_prop⟩

theorem side_swap (e : Pair X) : M.sideMap e.swap = M.sideMap e := by
  ext p
  simp [sideMap, M.swap]

theorem fn_ne_of {e f : Pair X} (h : M.sideMap e ≠ M.sideMap f) : M.fn e ≠ M.fn f := by
  intro q
  apply h
  ext p
  simp [sideMap, q]

theorem along (e f : Pair X) (t : unitInterval) :
    M.sideMap e (M.joinMap f t) = M.fn f (M.xof f t) - M.fn e (M.xof f t) := rfl

/-- The chart of an x-monotone configuration. -/
def chart : Chart X (ℝ × ℝ) where
  vertex := M.pt
  join := M.joinMap
  join_zero e := by
    simp only [joinMap, ContinuousMap.coe_mk, xof, Set.Icc.coe_zero]
    ext <;> simp [M.through]
  join_one e := by
    simp only [joinMap, ContinuousMap.coe_mk, xof, Set.Icc.coe_one]
    ext <;> simp [M.through']
  join_reverse e t := by
    simp only [joinMap, ContinuousMap.coe_mk, xof, unitInterval.coe_symm_eq, Prod.fst_swap,
      Prod.snd_swap, M.swap]
    have : (1 - (1 - (t : ℝ))) * (M.pt e.2).1 + (1 - t) * (M.pt e.1).1 =
        (1 - (t : ℝ)) * (M.pt e.1).1 + t * (M.pt e.2).1 := by ring
    rw [this]
  side := M.sideMap
  on_support e _ t := by
    show (M.joinMap e t).2 - M.fn e (M.joinMap e t).1 = 0
    simp [joinMap]
  support_reverse e := by rw [M.side_swap]
  unique_meeting e f _ _ hz p q hp hfp hq hfq := by
    have ne := M.fn_ne_of (fun h => hz (by rw [h]))
    change p.2 - M.fn e p.1 = 0 at hp
    change p.2 - M.fn f p.1 = 0 at hfp
    change q.2 - M.fn e q.1 = 0 at hq
    change q.2 - M.fn f q.1 = 0 at hfq
    have d1 : M.fn f p.1 - M.fn e p.1 = M.fn f q.1 - M.fn e q.1 := by linarith
    have x1 : p.1 = q.1 := by
      rcases M.mono e f ne with m | m
      · exact m.injective d1
      · exact m.injective d1
    exact Prod.ext x1 (by rw [x1] at hp; linarith)
  transverse e f _ hf hz _ := by
    have ne := M.fn_ne_of (fun h => hz (by rw [h]))
    intro s t hst
    simp only [along] at hst
    have xs := M.xof_injective hf
    have inj : Function.Injective (fun x => M.fn f x - M.fn e x) := by
      rcases M.mono e f ne with m | m
      · exact m.injective
      · exact m.injective
    exact Subtype.ext (xs (inj hst))
  sweep := ContinuousMap.fst
  sweep_injective e h s t hst := Subtype.ext (M.xof_injective h hst)

theorem chart_side (e : Pair X) (c : X) :
    M.chart.side e (M.chart.vertex c) = (M.pt c).2 - M.fn e (M.pt c).1 := rfl

theorem mem_support {e : Pair X} {p : ℝ × ℝ} (h : p.2 = M.fn e p.1) : p ∈ M.chart.support e := by
  show p.2 - M.fn e p.1 = 0
  rw [h, sub_self]

/-- Different pairs of a uniform configuration have different curves. -/
theorem support_ne (u : M.chart.Uniform) {e f : Pair X} (he : e.1 ≠ e.2)
    (out : f.1 ≠ e.1 ∧ f.1 ≠ e.2 ∨ f.2 ≠ e.1 ∧ f.2 ≠ e.2) :
    M.chart.support e ≠ M.chart.support f := by
  intro eq
  have on : ∀ c, c = f.1 ∨ c = f.2 → M.chart.side e (M.chart.vertex c) = 0 := by
    intro c hc
    have : M.pt c ∈ M.chart.support f := by
      apply M.mem_support
      rcases hc with rfl | rfl
      · exact (M.through f).symm
      · exact (M.through' f).symm
    rw [← eq] at this
    exact this
  rcases out with ⟨a, b⟩ | ⟨a, b⟩
  · exact u e.1 e.2 f.1 (by simp [he, Ne.symm a, Ne.symm b]) (on _ (Or.inl rfl))
  · exact u e.1 e.2 f.2 (by simp [he, Ne.symm a, Ne.symm b]) (on _ (Or.inr rfl))

end XMono

/-- Arcs drawn by an x-monotone pseudolinear configuration on the edges of `G`. -/
def drawn {I X : Type} (G : I → Pair X) (arc : I → unitInterval → ℝ × ℝ) : Prop :=
  ∃ M : XMono X, M.chart.Uniform ∧ arc = fun i => ⇑(M.chart.join (G i))

theorem represents {I X : Type} (G : I → Pair X) (simple : Graph.Simple G) (t : Turns X)
    (M : XMono X) (hc : M.chart.Compatible t) (hu : M.chart.Uniform) :
    Represents G (drawn G) t := by
  refine ⟨fun i => ⇑(M.chart.join (G i)), ⟨M, hu, rfl⟩, ℝ × ℝ, inferInstance, M.chart,
    ⟨⟨id, Function.injective_id, fun i => by simp, fun i j ij => ?_⟩⟩, hc, hu⟩
  obtain ⟨loop, inj, noswap⟩ := simple
  apply M.support_ne hu (loop i)
  by_contra h
  have p1 : (G j).1 = (G i).1 ∨ (G j).1 = (G i).2 := by
    by_contra c
    push_neg at c
    exact h (Or.inl c)
  have p2 : (G j).2 = (G i).1 ∨ (G j).2 = (G i).2 := by
    by_contra c
    push_neg at c
    exact h (Or.inr c)
  rcases p1 with p1 | p1 <;> rcases p2 with p2 | p2
  · exact loop j (p1.trans p2.symm)
  · exact ij (inj (Prod.ext p1.symm p2.symm))
  · exact noswap i j (Prod.ext p2.symm p1.symm)
  · exact loop j (p1.trans p2.symm)

end MRCN.Split.Pseudolinear

namespace MRCN.Example.Witness
open Split Split.Pseudolinear

/-- Theorem 1.4 for x-monotone pseudolinear drawings, from one compatible
uniform x-monotone configuration of the witness order. -/
theorem drawing_gap_xmono (M : XMono Node) (hc : M.chart.Compatible orders.turns)
    (hu : M.chart.Uniform) :
    ∃ arc, drawn (Graph.ends fixed 0 1) arc ∧ ∀ d : Node → Pt,
      Graph.properCount fixed 0 1 d + 104 ≤ arcTotal (Graph.ends fixed 0 1) arc (fun _ => 1) :=
  drawing_gap (represents _ (Graph.simple fixed 0 1 (by decide)) _ M hc hu)

end MRCN.Example.Witness
