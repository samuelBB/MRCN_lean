import MRCN.PlaneWindow

/-! # The Euclidean plane is a topological affine plane

This shows that the definition in `TopPlane` is not empty. A line is given by
the orthogonal projection onto its normal direction, with entries a, b, c, and
by the foot (u, v) of the perpendicular from the origin. These five numbers
depend continuously on the line and determine it. -/
set_option autoImplicit false
namespace MRCN.Plane.Euclid
open Set Topology

/-- The five numbers of a line. -/
def IsLine (l : ℝ × ℝ × ℝ × ℝ × ℝ) : Prop :=
  l.1 + l.2.2.1 = 1 ∧ l.1 * l.2.2.1 = l.2.1^2 ∧ l.1 * l.2.2.2.1 + l.2.1 * l.2.2.2.2 = l.2.2.2.1 ∧
    l.2.1 * l.2.2.2.1 + l.2.2.1 * l.2.2.2.2 = l.2.2.2.2

abbrev Line := {l : ℝ × ℝ × ℝ × ℝ × ℝ // IsLine l}

def pts (L : Line) : Set (ℝ × ℝ) :=
  {p | L.1.1 * p.1 + L.1.2.1 * p.2 = L.1.2.2.2.1 ∧ L.1.2.1 * p.1 + L.1.2.2.1 * p.2 = L.1.2.2.2.2}

/-- The line with unit normal (n, m) at signed distance s from the origin. -/
theorem normal (L : Line) : ∃ n m s : ℝ, n^2 + m^2 = 1 ∧ L.1 = (n^2, n*m, m^2, n*s, m*s) ∧ ∀ p, p ∈ pts L ↔ n*p.1 + m*p.2 = s := by
  obtain ⟨⟨a, b, c, u, v⟩, h1, h2, h3, h4⟩ := L
  simp only at h1 h2 h3 h4
  have a0 : 0 ≤ a := by nlinarith [sq_nonneg b, sq_nonneg a]
  have c0 : 0 ≤ c := by nlinarith [sq_nonneg b, sq_nonneg c]
  obtain ⟨n, m, hn, hm, hb⟩ : ∃ n m : ℝ, n^2 = a ∧ m^2 = c ∧ n*m = b := by
    have e : (Real.sqrt a * Real.sqrt c)^2 = b^2 := by rw [mul_pow, Real.sq_sqrt a0, Real.sq_sqrt c0, h2]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e | e
    · exact ⟨_, _, Real.sq_sqrt a0, Real.sq_sqrt c0, e⟩
    · exact ⟨-Real.sqrt a, _, by rw [neg_sq, Real.sq_sqrt a0], Real.sq_sqrt c0, by rw [neg_mul, e, neg_neg]⟩
  subst hn hm hb
  have hu : u = n*(n*u + m*v) := by linear_combination -h3
  have hv : v = m*(n*u + m*v) := by linear_combination -h4
  refine ⟨n, m, n*u + m*v, h1, by simp only [← hu, ← hv], fun p => ?_⟩
  simp only [pts, mem_setOf_eq]
  constructor
  · rintro ⟨e1, e2⟩
    linear_combination n*e1 + m*e2 - (n*p.1 + m*p.2)*h1
  · intro e
    exact ⟨by linear_combination n*e - hu, by linear_combination m*e - hv⟩

theorem ext_normal {L M : Line} {n m s : ℝ} (h : L.1 = (n^2, n*m, m^2, n*s, m*s)) (g : M.1 = (n^2, n*m, m^2, n*s, m*s)) : L = M :=
  Subtype.ext (h.trans g.symm)

/-- The numbers of the line through p and q. -/
noncomputable def joinF (p q : ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  let x := q.1 - p.1
  let y := q.2 - p.2
  let N := x^2 + y^2
  (y^2/N, -(x*y)/N, x^2/N, (y^2*p.1 - x*y*p.2)/N, (x^2*p.2 - x*y*p.1)/N)

theorem dist_pos {p q : ℝ × ℝ} (h : p ≠ q) : 0 < (q.1 - p.1)^2 + (q.2 - p.2)^2 := by
  rcases eq_or_ne (q.1 - p.1) 0 with e | e
  · have : q.2 - p.2 ≠ 0 := fun f => h (Prod.ext (sub_eq_zero.mp e).symm (sub_eq_zero.mp f).symm)
    positivity
  · positivity

theorem join_line {p q : ℝ × ℝ} (h : p ≠ q) : IsLine (joinF p q) := by
  have := (dist_pos h).ne'
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [joinF] <;> field_simp <;> ring

noncomputable def level (p : ℝ × ℝ) : Line := ⟨(1, 0, 0, p.1, 0), by simp [IsLine]⟩

open Classical in
noncomputable def join (p q : ℝ × ℝ) : Line := if h : p ≠ q then ⟨joinF p q, join_line h⟩ else level p

theorem join_val {p q : ℝ × ℝ} (h : p ≠ q) : (join p q).1 = joinF p q := by rw [join, dif_pos h]

theorem join_mem {p q : ℝ × ℝ} (h : p ≠ q) : p ∈ pts (join p q) ∧ q ∈ pts (join p q) := by
  have := (dist_pos h).ne'
  simp only [pts, mem_setOf_eq, join_val h, joinF]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> field_simp <;> ring

theorem unique {p q : ℝ × ℝ} (h : p ≠ q) {L : Line} (hp : p ∈ pts L) (hq : q ∈ pts L) : L.1 = joinF p q := by
  have N := (dist_pos h).ne'
  obtain ⟨n, m, s, one, e, mem⟩ := normal L
  have hp := (mem p).mp hp
  have hq := (mem q).mp hq
  have z : n*(q.1-p.1) + m*(q.2-p.2) = 0 := by linear_combination hq - hp
  subst hp
  generalize hx : q.1 - p.1 = x at N z
  generalize hy : q.2 - p.2 = y at N z
  have a : n^2*(x^2+y^2) = y^2 := by linear_combination (n*x - m*y)*z + y^2*one
  have b : n*m*(x^2+y^2) = -(x*y) := by linear_combination (m*x + n*y)*z - x*y*one
  have c : m^2*(x^2+y^2) = x^2 := by linear_combination (m*y - n*x)*z + x^2*one
  rw [e]
  simp only [joinF, hx, hy, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [eq_div_iff N]
  · exact a
  · exact b
  · exact c
  · linear_combination p.1*a + p.2*b
  · linear_combination p.1*b + p.2*c

def parallel (L : Line) (p : ℝ × ℝ) : Line :=
  ⟨(L.1.1, L.1.2.1, L.1.2.2.1, L.1.1*p.1 + L.1.2.1*p.2, L.1.2.1*p.1 + L.1.2.2.1*p.2), by
    obtain ⟨⟨a, b, c, u, v⟩, h1, h2, -, -⟩ := L
    simp only at h1 h2
    refine ⟨h1, h2, ?_, ?_⟩ <;> simp only
    · linear_combination (a*p.1 + b*p.2)*h1 - p.1*h2
    · linear_combination (b*p.1 + c*p.2)*h1 - p.2*h2⟩

/-- Zero exactly for parallel lines. -/
def detF (l k : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ := (l.1 + k.1)*(l.2.2.1 + k.2.2.1) - (l.2.1 + k.2.1)^2

/-- The solution of the sum of the equations of two lines. -/
noncomputable def meetF (l k : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (((l.2.2.1 + k.2.2.1)*(l.2.2.2.1 + k.2.2.2.1) - (l.2.1 + k.2.1)*(l.2.2.2.2 + k.2.2.2.2))/
      detF l k,
    ((l.1 + k.1)*(l.2.2.2.2 + k.2.2.2.2) - (l.2.1 + k.2.1)*(l.2.2.2.1 + k.2.2.2.1))/
      detF l k)
noncomputable def meet (L M : Line) : ℝ × ℝ := meetF L.1 M.1

theorem detF_cont : Continuous fun q : (ℝ × ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ × ℝ) => detF q.1 q.2 := by unfold detF; fun_prop
theorem det_open : IsOpen {q : (ℝ × ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ × ℝ) | detF q.1 q.2 ≠ 0} := isOpen_ne_fun detF_cont continuous_const

theorem meetF_cont : ContinuousOn (fun q : (ℝ × ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ × ℝ) => meetF q.1 q.2)
    {q | detF q.1 q.2 ≠ 0} := by
  have c := detF_cont
  unfold meetF
  exact ContinuousOn.prodMk (ContinuousOn.div (by fun_prop) c.continuousOn fun _ h => h)
    (ContinuousOn.div (by fun_prop) c.continuousOn fun _ h => h)

/-- Lines with different normals have a common point, given by `meet`. -/
theorem det {L M : Line} {n m s n' m' s' : ℝ} (h : L.1 = (n^2, n*m, m^2, n*s, m*s)) (g : M.1 = (n'^2, n'*m', m'^2, n'*s', m'*s')) :
    detF L.1 M.1 = (n*m' - m*n')^2 := by
  rw [h, g, detF]; ring

theorem meet_or (L M : Line) : (meet L M ∈ pts L ∧ meet L M ∈ pts M ∧ detF L.1 M.1 ≠ 0) ∨
    ∀ p, p ∈ pts M → M = parallel L p := by
  obtain ⟨n, m, s, one, e, mem⟩ := normal L
  obtain ⟨n', m', s', one', e', mem'⟩ := normal M
  have d := det e e'
  by_cases z : n*m' - m*n' = 0
  · right
    intro p hp
    have a : n^2 = n'^2 := by linear_combination (n*m' + m*n')*z - n^2*one' + n'^2*one
    have c : m^2 = m'^2 := by linear_combination -(n*m' + m*n')*z - m^2*one' + m'^2*one
    have b : n*m = n'*m' := by
      linear_combination -(n*n' - m*m')*z - n*m*one' + n'*m'*one
    have hp : n'*p.1 + m'*p.2 = s' := (mem' p).mp hp
    refine Subtype.ext ?_
    simp only [parallel, e, e', Prod.mk.injEq]
    refine ⟨a.symm, b.symm, c.symm, ?_, ?_⟩
    · linear_combination -n'*hp - p.1*a - p.2*b
    · linear_combination -m'*hp - p.1*b - p.2*c
  · left
    have nz := pow_ne_zero 2 z
    refine ⟨(mem _).mpr ?_, (mem' _).mpr ?_, by rw [d]; exact nz⟩ <;>
    · simp only [meet, meetF, d]
      rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff nz]
      simp only [e, e']
      ring

theorem parallel_cont : Continuous fun p : Line × (ℝ × ℝ) => parallel p.1 p.2 := by
  unfold parallel
  refine Continuous.subtype_mk ?_ _
  fun_prop

theorem join_cont : ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => join p.1 p.2) {p | p.1 ≠ p.2} := by
  rw [IsInducing.subtypeVal.continuousOn_iff]
  have : ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => joinF p.1 p.2) {p | p.1 ≠ p.2} := by
    unfold joinF
    have nz (p : (ℝ × ℝ) × (ℝ × ℝ)) (h : p ∈ {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1 ≠ p.2}) := (dist_pos h).ne'
    refine ContinuousOn.prodMk ?_ (ContinuousOn.prodMk ?_ (ContinuousOn.prodMk ?_ (ContinuousOn.prodMk ?_ ?_))) <;>
      exact ContinuousOn.div (by fun_prop) (by fun_prop) nz
  exact this.congr fun p h => join_val h

theorem det_ne {L M : Line} (ne : L ≠ M) (h : ¬Disjoint (pts L) (pts M)) : detF L.1 M.1 ≠ 0 := by
  rcases meet_or L M with ⟨-, -, c⟩ | g
  · exact c
  obtain ⟨p, ⟨a, b⟩, c⟩ := not_disjoint_iff.mp h
  refine absurd ((g p c).trans (Subtype.ext ?_)).symm ne
  simp only [parallel, a, b]

theorem vals_cont : Continuous fun q : Line × Line => (q.1.1, q.2.1) :=
  (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)

theorem meet_cont : ContinuousOn (fun q : Line × Line => meet q.1 q.2) {q | q.1 ≠ q.2 ∧ ¬Disjoint (pts q.1) (pts q.2)} := by
  intro q hq
  have a : ContinuousAt (fun q : (ℝ × ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ × ℝ) => meetF q.1 q.2) (q.1.1, q.2.1) :=
    meetF_cont.continuousAt (det_open.mem_nhds (det_ne hq.1 hq.2))
  exact (ContinuousAt.comp (f := fun q : Line × Line => (q.1.1, q.2.1)) a vals_cont.continuousAt).continuousWithinAt

/-- The Euclidean plane as a topological affine plane. -/
noncomputable def plane : AffinePlane (ℝ × ℝ) where
  Line := Line
  top := inferInstance
  pts := pts
  join := join
  parallel := parallel
  meet := meet
  join_mem := join_mem
  join_unique h a b := Subtype.ext ((unique h a b).trans (join_val h).symm)
  parallel_mem L p := ⟨rfl, rfl⟩
  parallel_par L p := by
    rw [or_iff_not_imp_right, not_disjoint_iff]
    rintro ⟨q, ⟨a, b⟩, c, d⟩
    simp only [parallel] at a b
    refine Subtype.ext ?_
    simp only [parallel, ← a, ← b, c, d]
  parallel_unique {L M p} hp h := by
    rcases h with rfl | h
    · obtain ⟨a, b⟩ := hp
      exact Subtype.ext (by simp only [parallel, a, b])
    · rcases meet_or L M with ⟨a, b, -⟩ | g
      · exact absurd h (not_disjoint_iff.mpr ⟨_, b, a⟩)
      · exact g p hp
  meet_mem {L M} ne h := by
    rcases meet_or L M with ⟨a, b, -⟩ | g
    · exact ⟨a, b⟩
    · obtain ⟨p, ⟨a, b⟩, c⟩ := not_disjoint_iff.mp h
      refine absurd ((g p c).trans (Subtype.ext ?_)).symm ne
      simp only [parallel, a, b]
  chart L := by
    obtain ⟨n, m, s, one, -, mem⟩ := normal L
    refine ⟨fun t => (n*s - m*t, m*s + n*t), ?_, ?_⟩
    · refine Function.LeftInverse.isEmbedding (f := fun p : ℝ × ℝ => n*p.2 - m*p.1) (fun t => ?_) (by fun_prop) (by fun_prop)
      linear_combination t*one
    · ext p
      rw [mem p]
      constructor
      · rintro ⟨t, rfl⟩; linear_combination s*one
      · rintro rfl
        refine ⟨n*p.2 - m*p.1, Prod.ext ?_ ?_⟩
        · linear_combination p.1*one
        · linear_combination p.2*one
  triangle := by
    refine ⟨(0, 0), (1, 0), (0, 1), by simp, ?_⟩
    simp [pts, join_val, joinF]
  join_cont := join_cont
  meet_cont := meet_cont
  parallel_cont := parallel_cont

end MRCN.Plane.Euclid
