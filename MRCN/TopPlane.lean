import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic

/-! # Topological affine planes

The definition used in Lemmas 4.3 and 4.4 of the paper: an affine plane whose
lines are copies of the real line, with continuous joins, intersections and
parallels. `Sweep` is the family of all lines parallel to one line, with a real
parameter. Two sweeps in different directions are coordinates. -/
set_option autoImplicit false
namespace MRCN.Plane
open Set Topology

/-- A topological affine plane on the point space A. -/
structure AffinePlane (A : Type) [TopologicalSpace A] where
  Line : Type
  top : TopologicalSpace Line
  pts : Line → Set A
  join : A → A → Line
  parallel : Line → A → Line
  meet : Line → Line → A
  /-- Two points lie on exactly one line. -/
  join_mem : ∀ {p q}, p ≠ q → p ∈ pts (join p q) ∧ q ∈ pts (join p q)
  join_unique : ∀ {p q L}, p ≠ q → p ∈ pts L → q ∈ pts L → L = join p q
  /-- Each point lies on exactly one parallel to a line. -/
  parallel_mem : ∀ L p, p ∈ pts (parallel L p)
  parallel_par : ∀ L p, parallel L p = L ∨ Disjoint (pts (parallel L p)) (pts L)
  parallel_unique : ∀ {L M p}, p ∈ pts M → (M = L ∨ Disjoint (pts M) (pts L)) → M = parallel L p
  meet_mem : ∀ {L M}, L ≠ M → ¬Disjoint (pts L) (pts M) → meet L M ∈ pts L ∧ meet L M ∈ pts M
  /-- Every line is a copy of the real line. -/
  chart : ∀ L, ∃ φ : ℝ → A, IsEmbedding φ ∧ range φ = pts L
  triangle : ∃ p q r, p ≠ q ∧ r ∉ pts (join p q)
  /-- The three operations are continuous where they are defined. -/
  join_cont : ContinuousOn (fun p : A × A => join p.1 p.2) {p | p.1 ≠ p.2}
  meet_cont : ContinuousOn (fun p : Line × Line => meet p.1 p.2) {p | p.1 ≠ p.2 ∧ ¬Disjoint (pts p.1) (pts p.2)}
  parallel_cont : Continuous fun p : Line × A => parallel p.1 p.2

namespace AffinePlane
variable {A : Type} [TopologicalSpace A] (P : AffinePlane A)
attribute [instance] AffinePlane.top

def Par (L M : P.Line) : Prop := L = M ∨ Disjoint (P.pts L) (P.pts M)

section
variable {P} {L M N D E : P.Line} {p q r : A}

theorem Par.symm (h : P.Par L M) : P.Par M L := h.imp Eq.symm fun h => h.symm
theorem Par.eq (h : P.Par L M) (a : p ∈ P.pts L) (b : p ∈ P.pts M) : L = M :=
  h.resolve_right (not_disjoint_iff.mpr ⟨p, a, b⟩)
theorem Par.trans (h : P.Par L M) (g : P.Par M N) : P.Par L N := by
  by_contra n
  rw [Par, not_or, not_disjoint_iff] at n
  obtain ⟨ne, p, a, b⟩ := n
  exact ne ((P.parallel_unique a h).trans (P.parallel_unique b g.symm).symm)
theorem par_parallel (L : P.Line) (p : A) : P.Par (P.parallel L p) L := P.parallel_par L p

theorem meet_both (h : ¬P.Par L M) : P.meet L M ∈ P.pts L ∧ P.meet L M ∈ P.pts M := by
  rw [Par, not_or] at h; exact P.meet_mem h.1 h.2
theorem only (h : L ≠ M) (a : p ∈ P.pts L) (b : p ∈ P.pts M) (c : q ∈ P.pts L) (d : q ∈ P.pts M) : p = q := by
  by_contra n
  exact h ((P.join_unique n a c).trans (P.join_unique n b d).symm)
theorem meet_eq (h : ¬P.Par L M) (a : p ∈ P.pts L) (b : p ∈ P.pts M) : P.meet L M = p :=
  only (fun e => h (.inl e)) (meet_both h).1 (meet_both h).2 a b
theorem not_par (h : L ≠ M) (a : p ∈ P.pts L) (b : p ∈ P.pts M) : ¬P.Par L M := fun g => h (g.eq a b)

theorem join_comm (p q : A) (h : p ≠ q) : P.join p q = P.join q p :=
  P.join_unique h.symm (P.join_mem h).2 (P.join_mem h).1

theorem parallel_eq (h : p ∈ P.pts L) : P.parallel L p = L := (P.parallel_unique h (.inl rfl)).symm
theorem parallel_eq_iff : P.parallel L p = P.parallel L q ↔ q ∈ P.pts (P.parallel L p) :=
  ⟨fun h => h ▸ P.parallel_mem L q, fun h => P.parallel_unique h (P.parallel_par L p)⟩

theorem nonempty (L : P.Line) : ∃ p, p ∈ P.pts L := by
  obtain ⟨φ, -, e⟩ := P.chart L
  exact ⟨φ 0, e ▸ mem_range_self 0⟩

/-- Every line misses some point. -/
theorem exists_off (L : P.Line) : ∃ p, p ∉ P.pts L := by
  obtain ⟨p, q, r, ne, h⟩ := P.triangle
  by_contra! n
  exact h (P.join_unique ne (n p) (n q) ▸ n r)

theorem exists_not_par (D : P.Line) : ∃ X, ¬P.Par X D := by
  obtain ⟨p, hp⟩ := nonempty D
  obtain ⟨q, hq⟩ := exists_off D
  have ne : p ≠ q := fun e => hq (e ▸ hp)
  exact ⟨P.join p q, not_par (fun e => hq (e ▸ (P.join_mem ne).2)) (P.join_mem ne).1 hp⟩
end

/-! ## Parallel sweeps -/

/-- A real parameter for the lines parallel to D, with one point on each. -/
structure Sweep (D : P.Line) where
  f : A → ℝ
  cont : Continuous f
  same : ∀ p q, f p = f q ↔ P.parallel D p = P.parallel D q
  tr : ℝ → A
  tr_cont : Continuous tr
  f_tr : ∀ c, f (tr c) = c

theorem exists_sweep (D : P.Line) : Nonempty (P.Sweep D) := by
  obtain ⟨X, hX⟩ := exists_not_par D
  obtain ⟨φ, emb, rg⟩ := P.chart X
  have np (p : A) : ¬P.Par (P.parallel D p) X := fun h => hX (h.symm.trans (par_parallel D p))
  let π : A → A := fun p => P.meet (P.parallel D p) X
  have mem (p : A) : π p ∈ range φ := rg ▸ (meet_both (np p)).2
  have cπ : Continuous π := by
    have : Continuous fun p : A => (P.parallel D p, X) := (P.parallel_cont.comp (by fun_prop : Continuous fun p : A => (D, p))).prodMk continuous_const
    exact P.meet_cont.comp_continuous this fun p => not_or.mp (np p)
  let e := emb.toHomeomorph
  have key (p : A) : φ (e.symm ⟨π p, mem p⟩) = π p := congrArg Subtype.val (e.apply_symm_apply ⟨π p, mem p⟩)
  have inX (c : ℝ) : φ c ∈ P.pts X := rg ▸ mem_range_self c
  refine ⟨⟨fun p => e.symm ⟨π p, mem p⟩, e.symm.continuous.comp (cπ.subtype_mk mem), fun p q => ?_, φ, emb.continuous, fun c => ?_⟩⟩
  · constructor
    · intro h
      have h : π p = π q := (key p).symm.trans ((congrArg φ h).trans (key q))
      have a := (meet_both (np p)).1
      have b := (meet_both (np q)).1
      change π p ∈ _ at a
      change π q ∈ _ at b
      rw [← h] at b
      exact ((par_parallel D p).trans (par_parallel D q).symm).eq a b
    · intro h; simp only [π, h]
  · apply emb.injective
    beta_reduce
    rw [key]
    exact meet_eq (np _) (P.parallel_mem _ _) (inX c)

namespace Sweep
variable {P} {D : P.Line} (w : P.Sweep D) {L M : P.Line} {p q : A}

theorem mem_iff : q ∈ P.pts (P.parallel D p) ↔ w.f p = w.f q := by rw [w.same, parallel_eq_iff]
theorem on_iff (h : p ∈ P.pts D) : q ∈ P.pts D ↔ w.f q = w.f p := by
  rw [eq_comm, ← w.mem_iff, parallel_eq h]

/-- The reversed parameter. -/
def neg : P.Sweep D where
  f p := -w.f p
  cont := w.cont.neg
  same p q := by rw [neg_inj, w.same]
  tr c := w.tr (-c)
  tr_cont := w.tr_cont.comp continuous_neg
  f_tr c := by rw [w.f_tr, neg_neg]

/-- The point of L with parameter c. -/
def on (L : P.Line) (c : ℝ) : A := P.meet L (P.parallel D (w.tr c))

theorem on_np (h : ¬P.Par L D) (p : A) : ¬P.Par L (P.parallel D p) := fun g => h (g.trans (par_parallel D _))
theorem on_mem (h : ¬P.Par L D) (c : ℝ) : w.on L c ∈ P.pts L := (meet_both (on_np h _)).1
theorem f_on (h : ¬P.Par L D) (c : ℝ) : w.f (w.on L c) = c := by
  exact (w.mem_iff.mp (meet_both (on_np h (w.tr c))).2).symm.trans (w.f_tr c)
theorem inj_on (h : ¬P.Par L D) (a : p ∈ P.pts L) (b : q ∈ P.pts L) (e : w.f p = w.f q) : p = q :=
  only (fun e => on_np h p (.inl e)) a (P.parallel_mem D p) b (w.mem_iff.mpr e)
theorem on_f (h : ¬P.Par L D) (a : p ∈ P.pts L) : w.on L (w.f p) = p :=
  w.inj_on h (w.on_mem h _) a (w.f_on h _)

theorem on_cont : ContinuousOn (fun q : P.Line × ℝ => w.on q.1 q.2) {q | ¬P.Par q.1 D} := by
  have : Continuous fun q : P.Line × ℝ => (q.1, P.parallel D (w.tr q.2)) :=
    continuous_fst.prodMk (P.parallel_cont.comp (continuous_const.prodMk (w.tr_cont.comp continuous_snd)))
  exact P.meet_cont.comp this.continuousOn fun q h => not_or.mp (on_np h _)
theorem on_line (h : ¬P.Par L D) : Continuous (w.on L) :=
  w.on_cont.comp_continuous (Continuous.prodMk_right L) fun _ => h
end Sweep

/-! ## Two sweeps are coordinates -/

section
variable {P} {D E : P.Line} (x : P.Sweep D) (y : P.Sweep E) (h : ¬P.Par D E)
include h
theorem pair_inj {p q : A} (a : x.f p = x.f q) (b : y.f p = y.f q) : p = q :=
  y.inj_on (L := P.parallel D p) (fun g => h ((par_parallel D p).symm.trans g)) (P.parallel_mem D p) (x.mem_iff.mpr a) b

/-- The coordinates form a homeomorphism to the plane ℝ². -/
def coords : A ≃ₜ ℝ × ℝ where
  toFun p := (x.f p, y.f p)
  invFun c := y.on (P.parallel D (x.tr c.1)) c.2
  left_inv p := by
    have np (p : A) : ¬P.Par (P.parallel D p) E := fun g => h ((par_parallel D p).symm.trans g)
    refine pair_inj x y h ?_ (y.f_on (np _) _)
    rw [← x.mem_iff.mp (y.on_mem (np _) _), x.f_tr]
  right_inv c := by
    have np (p : A) : ¬P.Par (P.parallel D p) E := fun g => h ((par_parallel D p).symm.trans g)
    refine Prod.ext ?_ (y.f_on (np _) _)
    change x.f _ = _
    rw [← x.mem_iff.mp (y.on_mem (np _) _), x.f_tr]
  continuous_toFun := x.cont.prodMk y.cont
  continuous_invFun := by
    refine y.on_cont.comp_continuous (f := fun c : ℝ × ℝ => (P.parallel D (x.tr c.1), c.2)) ?_ fun c g => h ((par_parallel D _).symm.trans g)
    exact (P.parallel_cont.comp (continuous_const.prodMk (x.tr_cont.comp continuous_fst))).prodMk continuous_snd
end

include P in
theorem t2 : T2Space A := by
  obtain ⟨D⟩ : Nonempty P.Line := ⟨P.join P.triangle.choose P.triangle.choose⟩
  obtain ⟨E, h⟩ := exists_not_par D
  obtain ⟨x⟩ := P.exists_sweep D
  obtain ⟨y⟩ := P.exists_sweep E
  exact (coords x y fun g => h g.symm).symm.t2Space

end AffinePlane
end MRCN.Plane
