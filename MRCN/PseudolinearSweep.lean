import MRCN.RuntimeEntry
import Mathlib.Topology.UnitInterval

set_option autoImplicit false
noncomputable section
namespace MRCN.Split.Pseudolinear

open Set Finset
open scoped Classical

variable {X P I Q : Type} [TopologicalSpace P]

private def zeros (f : C(P, ℝ)) : Set P := {p | f p = 0}

def interior (t : unitInterval) : Prop := 0 < t ∧ t < 1

/-- Data to extract from a topological affine chart. Each side coordinate is a
parallel sweep in the direction of its zero line. A transverse join meets
each fiber at most once. The last coordinate uses one direction transverse
to every join of distinct labeled points. -/
structure Chart (X P : Type) [TopologicalSpace P] where
  vertex : X → P
  join : Pair X → C(unitInterval, P)
  join_zero : ∀ e, join e 0 = vertex e.1
  join_one : ∀ e, join e 1 = vertex e.2
  join_reverse : ∀ e t, join e.swap (unitInterval.symm t) = join e t
  side : Pair X → C(P, ℝ)
  on_support : ∀ e, e.1 ≠ e.2 → ∀ t, side e (join e t) = 0
  support_reverse : ∀ e, zeros (side e.swap) = zeros (side e)
  unique_meeting : ∀ e f, e.1 ≠ e.2 → f.1 ≠ f.2 →
    zeros (side e) ≠ zeros (side f) → ∀ p q : P,
      side e p = 0 → side f p = 0 → side e q = 0 → side f q = 0 → p = q
  transverse : ∀ e f, e.1 ≠ e.2 → f.1 ≠ f.2 →
    zeros (side e) ≠ zeros (side f) → (∃ p, side e p = 0 ∧ side f p = 0) →
    Function.Injective (fun t => side e (join f t))
  sweep : C(P, ℝ)
  sweep_injective : ∀ e, e.1 ≠ e.2 → Function.Injective (fun t => sweep (join e t))

namespace Chart

variable (A : Chart X P)

def support (e : Pair X) : Set P := zeros (A.side e)

/-- Count a meeting only in distinct supports and in both open joins. -/
def crosses (e f : Pair X) : Prop :=
  separate e f ∧ e.1 ≠ e.2 ∧ f.1 ≠ f.2 ∧ A.support e ≠ A.support f ∧
    ∃ s t, interior s ∧ interior t ∧ A.join e s = A.join f t

theorem crosses_symm (e f : Pair X) : A.crosses e f ↔ A.crosses f e := by
  constructor <;> rintro ⟨h,he,hf,hd,s,t,hs,ht,eq⟩
  · exact ⟨(separate_comm e f).mp h,hf,he,hd.symm,t,s,ht,hs,eq.symm⟩
  · exact ⟨(separate_comm e f).mpr h,hf,he,hd.symm,t,s,ht,hs,eq.symm⟩

private theorem interior_reverse {t : unitInterval} (h : interior t) :
    interior (unitInterval.symm t) := by
  exact ⟨by simpa using unitInterval.strictAnti_symm h.2,
    by simpa using unitInterval.strictAnti_symm h.1⟩

theorem crosses_swap_left (e f : Pair X) : A.crosses e.swap f ↔ A.crosses e f := by
  have forward (u : Pair X) (h : A.crosses u f) : A.crosses u.swap f := by
    obtain ⟨h,he,hf,hd,s,t,hs,ht,eq⟩ := h
    refine ⟨⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩,he.symm,hf,?_,unitInterval.symm s,t,
      interior_reverse hs,ht,?_⟩
    · simpa only [support,A.support_reverse] using hd
    · rwa [A.join_reverse]
  exact ⟨fun h => by simpa using forward e.swap h,forward e⟩

theorem crosses_swap_right (e f : Pair X) : A.crosses e f.swap ↔ A.crosses e f :=
  (A.crosses_symm e f.swap).trans ((A.crosses_swap_left f e).trans (A.crosses_symm f e))

private theorem between_endpoints {v : unitInterval → ℝ} (hc : Continuous v)
    (hi : Function.Injective v) {t : unitInterval} (ht : interior t) :
    (v 0 < v t ∧ v t < v 1) ∨ (v 1 < v t ∧ v t < v 0) := by
  rcases hc.strictMono_of_inj_boundedOrder' hi with mono | anti
  · exact Or.inl ⟨mono ht.1,mono ht.2⟩
  · exact Or.inr ⟨anti ht.2,anti ht.1⟩

private theorem interior_zero {v : unitInterval → ℝ} (hc : Continuous v)
    (opposite : v 0 * v 1 < 0) : ∃ t, interior t ∧ v t = 0 := by
  have a : v 0 ≠ 0 := fun h => by simpa [h] using opposite
  have b : v 1 ≠ 0 := fun h => by simpa [h] using opposite
  have zero : (0 : ℝ) ∈ Set.uIcc (v 0) (v 1) := by
    rcases mul_neg_iff.mp opposite with h | h
    · exact Set.mem_uIcc.mpr (Or.inr ⟨h.2.le,h.1.le⟩)
    · exact Set.mem_uIcc.mpr (Or.inl ⟨h.1.le,h.2.le⟩)
  obtain ⟨t,_,ht⟩ := intermediate_value_uIcc hc.continuousOn zero
  have h0 : t ≠ 0 := fun e => a (e ▸ ht)
  have h1 : t ≠ 1 := fun e => b (e ▸ ht)
  exact ⟨t,⟨lt_of_le_of_ne bot_le h0.symm,lt_of_le_of_ne le_top h1⟩,ht⟩

def opposite (e f : Pair X) : Prop :=
  A.side e (A.vertex f.1) * A.side e (A.vertex f.2) < 0

private theorem opposite_of_meeting {e f : Pair X} (he : e.1 ≠ e.2) (hf : f.1 ≠ f.2)
    (hd : A.support e ≠ A.support f) (t : unitInterval) (ht : interior t)
    (hz : A.side e (A.join f t) = 0) : A.opposite e f := by
  have hi := A.transverse e f he hf hd ⟨A.join f t,hz,A.on_support f hf t⟩
  -- The two strict endpoint inequalities follow from monotonicity on this join.
  have h := between_endpoints ((A.side e).continuous.comp (A.join f).continuous) hi ht
  simp only [Function.comp_apply,hz,A.join_zero,A.join_one] at h
  rcases h with u | u
  · exact mul_neg_of_neg_of_pos u.1 u.2
  · exact mul_neg_of_pos_of_neg u.2 u.1

/-- Mutual strict side separation is exactly proper intersection in the
affine chart, even when other triples of vertices are collinear. -/
theorem crosses_iff_opposite (e f : Pair X) (he : e.1 ≠ e.2) (hf : f.1 ≠ f.2)
    (apart : separate e f) : A.crosses e f ↔ A.opposite e f ∧ A.opposite f e := by
  constructor
  · rintro ⟨_,_,_,hd,s,t,hs,ht,eq⟩
    exact ⟨A.opposite_of_meeting he hf hd t ht (eq ▸ A.on_support e he s),
      A.opposite_of_meeting hf he hd.symm s hs (eq.symm ▸ A.on_support f hf t)⟩
  · rintro ⟨ab,cd⟩
    have hd : A.support e ≠ A.support f := by
      intro eq
      have h : A.vertex f.1 ∈ A.support f := by
        change A.side f (A.vertex f.1) = 0
        rw [← A.join_zero f]
        exact A.on_support f hf 0
      rw [← eq] at h
      change A.side e (A.vertex f.1) = 0 at h
      simp [opposite,h] at ab
    have h₁ : A.side e (A.join f 0) * A.side e (A.join f 1) < 0 := by
      simpa only [A.join_zero,A.join_one] using ab
    have h₂ : A.side f (A.join e 0) * A.side f (A.join e 1) < 0 := by
      simpa only [A.join_zero,A.join_one] using cd
    obtain ⟨t,ht,hz⟩ := interior_zero ((A.side e).continuous.comp (A.join f).continuous) h₁
    obtain ⟨s,hs,hz'⟩ := interior_zero ((A.side f).continuous.comp (A.join e).continuous) h₂
    exact ⟨apart,he,hf,hd,s,t,hs,ht,A.unique_meeting e f he hf hd _ _
      (A.on_support e he s) hz' hz (A.on_support f hf t)⟩

/-- The sign of the supporting line supplies the cut used by the approximation. -/
theorem crossing_law : Law A.crosses := by
  refine ⟨A.crosses_symm,fun _ _ h => h.1,?_⟩
  intro e
  refine ⟨fun x => decide (0 < A.side e (A.vertex x)),?_⟩
  intro f h
  have ab := ((A.crosses_iff_opposite e f h.2.1 h.2.2.1 h.1).mp h).1
  rcases mul_neg_iff.mp ab with z | z
  · simp [z.1,z.2.not_gt]
  · simp [z.1.not_gt,z.2]

private theorem sweep_vertex_injective : Function.Injective (fun x => A.sweep (A.vertex x)) := by
  intro x y eq
  by_contra apart
  have h : A.sweep (A.join (x,y) 0) = A.sweep (A.join (x,y) 1) := by
    simpa only [A.join_zero,A.join_one] using eq
  exact (show (0 : unitInterval) ≠ 1 by norm_num) (A.sweep_injective (x,y) apart h)

private theorem sweep_between {e : Pair X} (he : e.1 ≠ e.2) (t : unitInterval) (ht : interior t) :
    (A.sweep (A.vertex e.1) < A.sweep (A.join e t) ∧ A.sweep (A.join e t) < A.sweep (A.vertex e.2)) ∨
    (A.sweep (A.vertex e.2) < A.sweep (A.join e t) ∧ A.sweep (A.join e t) < A.sweep (A.vertex e.1)) := by
  simpa only [Function.comp_apply,A.join_zero,A.join_one] using
    between_endpoints (A.sweep.continuous.comp (A.join e).continuous) (A.sweep_injective e he) ht

theorem exists_sweep [Fintype X] : ∃ r, Fold.Sweeps r A.crosses := by
  letI : LinearOrder X := LinearOrder.lift' (fun x => A.sweep (A.vertex x)) A.sweep_vertex_injective
  let order := (Fintype.orderIsoFinOfCardEq X rfl).symm
  let r (x : X) := (order x).val
  have earlier (a b : X) (h : r a < r b) : A.sweep (A.vertex a) < A.sweep (A.vertex b) :=
    order.lt_iff_lt.mp h
  have no_gap (e f : Pair X) (h : A.crosses e f) (separated : Fold.before r e f) : False := by
    obtain ⟨_,he,hf,_,s,t,hs,ht,meet⟩ := h
    have left := A.sweep_between he s hs
    have right := A.sweep_between hf t ht
    rw [meet] at left
    obtain ⟨a,b,c,d⟩ := separated
    have a := earlier _ _ a
    have b := earlier _ _ b
    have c := earlier _ _ c
    have d := earlier _ _ d
    rcases left with u | u <;> rcases right with v | v <;> linarith
  exact ⟨r,fun _ _ h => order.injective (Fin.ext h),fun e f h =>
    ⟨h.1,h.2.1,h.2.2.1,no_gap e f h,no_gap f e ((A.crosses_symm e f).mp h)⟩⟩

end Chart

/-- The proper crossings of the original graph drawing, expressed using the
interiors of its edge arcs. Pairwise intersection is counted once. -/
def arcCross (G : I → Pair X) (arc : I → unitInterval → Q) (i j : I) : Prop :=
  separate (G i) (G j) ∧ (G i).1 ≠ (G i).2 ∧ (G j).1 ≠ (G j).2 ∧
    ∃ s t, interior s ∧ interior t ∧ arc i s = arc j t

/-- The external chart extension must preserve the open bounded arcs and
the distinct supports of drawn edges. These geometric hypotheses give
pointwise agreement of the two crossing tests. -/
theorem arcCross_iff (G : I → Pair X) (arc : I → unitInterval → Q) (A : Chart X P)
    (place : Q → P) (inj : Function.Injective place)
    (arcs : ∀ i, (A.join (G i)) '' {s | interior s} = place '' (arc i '' {s | interior s}))
    (supports : ∀ i j, i ≠ j → A.support (G i) ≠ A.support (G j)) (i j : I) :
    arcCross G arc i j ↔ A.crosses (G i) (G j) := by
  constructor
  · rintro ⟨sep,he,hf,s,t,hs,ht,h⟩
    have hij : i ≠ j := by rintro rfl; exact sep.1 rfl
    have a : place (arc i s) ∈ (A.join (G i)) '' {u | interior u} := by
      rw [arcs i]
      exact ⟨_,⟨s,hs,rfl⟩,rfl⟩
    have b : place (arc j t) ∈ (A.join (G j)) '' {u | interior u} := by
      rw [arcs j]
      exact ⟨_,⟨t,ht,rfl⟩,rfl⟩
    obtain ⟨a,ha,ea⟩ := a
    obtain ⟨b,hb,eb⟩ := b
    exact ⟨sep,he,hf,supports i j hij,a,b,ha,hb,ea.trans ((congrArg place h).trans eb.symm)⟩
  · rintro ⟨sep,he,hf,_,s,t,hs,ht,h⟩
    have a : A.join (G i) s ∈ place '' (arc i '' {u | interior u}) := by
      rw [← arcs i]
      exact ⟨s,hs,rfl⟩
    have b : A.join (G j) t ∈ place '' (arc j '' {u | interior u}) := by
      rw [← arcs j]
      exact ⟨t,ht,rfl⟩
    obtain ⟨_,⟨a,ha,rfl⟩,ea⟩ := a
    obtain ⟨_,⟨b,hb,rfl⟩,eb⟩ := b
    exact ⟨sep,he,hf,a,b,ha,hb,inj (ea.trans (h.trans eb.symm))⟩

variable [Fintype I]

/-- A fixed edge-index order chooses one representative of each unordered pair. -/
def arcTotal (G : I → Pair X) (arc : I → unitInterval → Q) (w : I → ℝ) : ℝ :=
  ∑ i, ∑ j, if rank i < rank j then w i*w j*mark (arcCross G arc i j) else 0

theorem arcTotal_eq (G : I → Pair X) (arc : I → unitInterval → Q) (w : I → ℝ) (A : Chart X P)
    (place : Q → P) (inj : Function.Injective place)
    (arcs : ∀ i, (A.join (G i)) '' {s | interior s} = place '' (arc i '' {s | interior s}))
    (supports : ∀ i j, i ≠ j → A.support (G i) ≠ A.support (G j)) :
    arcTotal G arc w = Fold.total G w A.crosses := by
  let f (i j : I) := w i*w j*mark (A.crosses (G i) (G j))
  let h (i j : I) := if rank i < rank j then f i j else 0
  have pair (i j : I) : f i j = h i j + h j i := by
    rcases lt_trichotomy (rank i) (rank j) with less | equal | greater
    · simp [h,less,less.not_gt]
    · obtain rfl := rank_inj equal
      have diag : ¬ A.crosses (G i) (G i) := fun x => x.1.1 rfl
      simp [h,f,diag,mark]
    · simp [h,greater,greater.not_gt,f,mul_comm,A.crosses_symm (G i) (G j)]
  have sum : (∑ i, ∑ j, f i j) = 2 * (∑ i, ∑ j, h i j) := by
    simp_rw [pair,sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => h j i),two_mul]
  unfold arcTotal Fold.total
  simp_rw [arcCross_iff G arc A place inj arcs supports]
  change (∑ i, ∑ j, h i j) = (∑ i, ∑ j, f i j) / 2
  rw [sum]
  ring

theorem arcCount_eq (G : I → Pair X) (arc : I → unitInterval → Q) (A : Chart X P)
    (place : Q → P) (inj : Function.Injective place)
    (arcs : ∀ i, (A.join (G i)) '' {s | interior s} = place '' (arc i '' {s | interior s}))
    (supports : ∀ i j, i ≠ j → A.support (G i) ≠ A.support (G j)) :
    arcTotal G arc (fun _ => 1) = score G A.crosses := by
  rw [arcTotal_eq G arc _ A place inj arcs supports,Fold.total_unit _ _ A.crossing_law]

theorem folding [Fintype X] (G : I → Pair X) (arc : I → unitInterval → Q)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (A : Chart X P)
    (place : Q → P) (inj : Function.Injective place)
    (arcs : ∀ i, (A.join (G i)) '' {s | interior s} = place '' (arc i '' {s | interior s}))
    (supports : ∀ i j, i ≠ j → A.support (G i) ≠ A.support (G j)) :
    ∃ d : X → Pt, Lattice.Generic d ∧ (∃ q, Function.Injective q ∧ curve q d) ∧
      arcTotal G arc w ≤ 2 * Fold.total G w (geom d) := by
  rw [arcTotal_eq G arc w A place inj arcs supports]
  obtain ⟨_,h⟩ := A.exists_sweep
  exact Fold.folding G w hw h

end MRCN.Split.Pseudolinear
