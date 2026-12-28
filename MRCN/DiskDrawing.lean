import MRCN.DiskArrangement

/-! # Drawings inside a round disk
The bounded arcs are the input functions themselves. Each lies on a
continuous graph joining antipodal points and has injective x projection.
No vertex lies on an open arc. The definition uses no ambient XCross.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk

variable {X I : Type} {G : I → Pair X} {arc : I → unitInterval → Pt}

structure Drawing (G : I → Pair X) (arc : I → unitInterval → Pt) where
  simple : Graph.Simple G
  A : Arrangement I
  pt : X → Pt
  inj : Function.Injective pt
  inside : ∀ a, (pt a).1^2 + (pt a).2^2 < A.radiusSq
  start : ∀ i, arc i 0 = pt (G i).1
  finish : ∀ i, arc i 1 = pt (G i).2
  cont : ∀ i, Continuous (arc i)
  sweep : ∀ i, Function.Injective fun t => (arc i t).1
  onLine : ∀ i t, |(arc i t).1| < (A.line i).d ∧
    (A.line i).fn (arc i t).1 = (arc i t).2
  avoids : ∀ i t, interior t → ∀ a, arc i t ≠ pt a

theorem Drawing.arc_inside (D : Drawing G arc) (i : I) (t : unitInterval) :
    (arc i t).1^2 + (arc i t).2^2 < D.A.radiusSq := by
  have h := (D.A.line i).inside _ (D.onLine i t).1
  rwa [(D.onLine i t).2] at h

theorem Drawing.arc_injective (D : Drawing G arc) (i : I) : Function.Injective (arc i) :=
  fun _ _ e => D.sweep i (congrArg Prod.fst e)

/-- A meeting anywhere on two distinct drawn edges is the unique
sign-changing meeting of their full supports. -/
theorem Drawing.meeting (D : Drawing G arc) {i j : I} (ne : i ≠ j)
    {t u : unitInterval} (e : arc i t = arc j u) :
    ∃ s, Exchange (D.A.line i).fn (D.A.line j).fn (arc i t).1 s := by
  obtain ⟨z,s,_,_,h,_⟩ := D.A.cross i j ne
  have m : (D.A.line i).fn (arc i t).1 = (D.A.line j).fn (arc i t).1 := by
    rw [(D.onLine i t).2,e,(D.onLine j u).2]
  rw [h.unique m]
  exact ⟨s,h⟩

theorem Drawing.unique (D : Drawing G arc) {i j : I} (ne : i ≠ j)
    {t u v w : unitInterval} (e : arc i t = arc j u) (f : arc i v = arc j w) :
    t = v ∧ u = w := by
  obtain ⟨_,h⟩ := D.meeting ne e
  have eq : t = v := by
    apply D.sweep i
    change (arc i t).1 = (arc i v).1
    symm
    apply h.unique
    rw [(D.onLine i v).2,f,(D.onLine j w).2]
  exact ⟨eq,D.arc_injective j (e.symm.trans ((congrArg (arc i) eq).trans f))⟩

private theorem in_strip {M : XCross X} (E : Enclosure M) (e : Pair X) (t : unitInterval) :
    |M.xof e t| < E.B := by
  obtain ⟨a,b⟩ := abs_lt.mp (E.vertex e.1)
  obtain ⟨c,d⟩ := abs_lt.mp (E.vertex e.2)
  have t0 : (0 : ℝ) ≤ t := t.2.1
  have t1 : (t : ℝ) ≤ 1 := t.2.2
  unfold XCross.xof
  rcases t0.eq_or_lt with z|p
  · rw [← z]
    simpa using E.vertex e.1
  apply abs_lt.mpr
  constructor
  · linear_combination (mul_le_mul_of_nonneg_left a.le (sub_nonneg.mpr t1)) +
      (mul_lt_mul_of_pos_left c p)
  · linear_combination (mul_le_mul_of_nonneg_left b.le (sub_nonneg.mpr t1)) +
      (mul_lt_mul_of_pos_left d p)

private theorem avoids_vertex (M : XCross X) (u : M.chart.Uniform)
    (e : Pair X) (he : e.1 ≠ e.2) (t : unitInterval) (ht : interior t) (a : X) :
    M.chart.join e t ≠ M.pt a := by
  intro eq
  have n (v : unitInterval) (hv : M.chart.join e v = M.pt a) : t = v :=
    M.chart.sweep_injective e he (congrArg M.chart.sweep (eq.trans hv.symm))
  have l : e.1 ≠ a := by
    intro h
    exact ht.1.ne' (n 0 (by rw [M.chart.join_zero,h]; rfl))
  have r : e.2 ≠ a := by
    intro h
    exact ht.2.ne (n 1 (by rw [M.chart.join_one,h]; rfl))
  apply u e.1 e.2 a (by simp [he,l,r])
  change M.chart.side e (M.pt a) = 0
  rw [← eq]
  exact M.chart.on_support e he t

/-- A uniform finite XCross on a simple graph already draws the same
parametrized edges in the antipodal disk convention. -/
theorem of_crossDrawn [Fintype X] (simple : Graph.Simple G) (h : crossDrawn G arc) :
    Nonempty (Drawing G arc) := by
  obtain ⟨M,u,rfl⟩ := h
  obtain ⟨E⟩ := enclose M
  obtain ⟨ext⟩ := M.extension G simple u
  let A : Arrangement I := ⟨E.radiusSq,E.pos,fun i => E.line (G i),
    fun i j ne => E.cross _ _ (M.fn_ne_of (ext.supports i j ne))⟩
  refine ⟨⟨simple,A,M.pt,fun _ _ eq => M.x_inj (congrArg Prod.fst eq),?_,
    fun i => M.chart.join_zero (G i),fun i => M.chart.join_one (G i),
    fun i => (M.chart.join (G i)).continuous,
    fun i => M.chart.sweep_injective (G i) (simple.1 i),?_,
    fun i => avoids_vertex M u (G i) (simple.1 i)⟩⟩
  · intro a
    have w := (E.line (a,a)).inside _ ((E.vertex a).trans (E.wide _))
    rw [E.fixed _ _ (E.vertex a),M.through (a,a)] at w
    exact w
  · intro i t
    have hx := in_strip E (G i) t
    exact ⟨hx.trans (E.wide (G i)),E.fixed _ _ hx⟩

end MRCN.Split.Pseudolinear.Disk
