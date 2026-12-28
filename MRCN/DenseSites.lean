import MRCN.SiteBounds
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace MRCN.Expansion.Chart
open Strip
variable {I V : Type} [Fintype I] {H : ℕ} (C : Chart I V H)
  (W : I → Row V) (skip : I → Bool)

def Fits := ∀ i, skip i = false → ∀ v ∈ (W i).R, Record.Strict ((W i).pos v) (C.res i v)

theorem nz (i : I) (v : V) {x y : ℝ} (hx : small H x) (hy : small H y) :
    det (C.left i x) (C.right i y) (C.witness v) ≠ 0 := by
  have e := C.preserve i v hx hy
  split at e
  · exact e.ne
  · exact e.ne'

theorem sign (i : I) (v : V) {x y : ℝ} (hx : small H x) (hy : small H y)
    {b : Bool} (s : Record.Strict b (C.res i v)) :
    Record.Strict b (det (C.left i x) (C.right i y) (C.witness v)) := by
  have e := C.preserve i v hx hy
  unfold Record.Strict at *
  split at s
  · rw [if_neg s.not_gt] at e
    rw [if_pos ‹b = true›];exact e
  · rw [if_pos s] at e
    rw [if_neg ‹¬ b = true›];exact e

theorem extreme {k : ℕ} (x : ℝ) (b : Bool) (i : Ix k) (h : i ≠ .inl b) :
    if b then x-rank (Sum.inl (α:=Bool) (β:=Fin k) b) < x-rank i
         else x-rank i < x-rank (Sum.inl (α:=Bool) (β:=Fin k) b) := by
  have ne : rank i ≠ rank (.inl (β:=Fin k) b) := fun e => h (rank_inj e)
  have r := rank_bounds i
  cases b
  · change rank i ≠ 1 at ne
    exact sub_lt_sub_left (Nat.cast_lt.mpr (show rank (.inl (β:=Fin k) false) < rank i by
      change 1 < rank i;omega)) x
  · change rank i ≠ k+2 at ne
    exact sub_lt_sub_left (Nat.cast_lt.mpr (show rank i < rank (.inl (β:=Fin k) true) by
      change rank i < k+2;omega)) x

theorem kept {U : Row V} {v : V} {b : Bool} (e : v ∈ (relaxed U b).R) :
    b = false ∧ v ∈ U.R := by
  cases b <;> simp_all [relaxed]

theorem preliminary (p m : V) (valid : ∀ i, Valid (W i) p m)
    (size : ∀ i, (W i).k+2 ≤ H) (fit : C.Fits W skip) :
    ∃ d : Graph.Vertex W → Pt, (∀ u, LargeSite H (d u)) ∧
      target W ≤ Precision.crossings (Graph.ends W p m) d + missing W skip := by
  let A := fun i (u : Ix (W i).k) => C.left i (rank u)
  let D := fun i (u : Ix (W i).k) => C.right i (rank u)
  let U := relabel W A D
  have sm (i : I) (u : Ix (W i).k) : small H (rank u) :=
    ⟨by exact_mod_cast (rank_bounds u).1,Nat.cast_le.mpr ((rank_bounds u).2.trans (size i))⟩
  have ready : Partial U C.witness skip (T H) := by
    refine ⟨C.ht,?_,C.inside,fun i u v t => C.nz i t (sm i u) (sm i v),
      fun i j ne u v r s => C.cross ne (sm i u) (sm i v) (sm j r) (sm j s)⟩
    intro i
    refine ⟨fun _ _ => ⟨rfl,rfl⟩,?_,?_,fun v _ => C.inside v,?_,?_,?_⟩
    · intro u v ne e
      exact ne (rank_inj (Nat.cast_injective (R:=ℝ) (sub_right_inj.mp e)))
    · intro u v ne e
      exact ne (rank_inj (Nat.cast_injective (R:=ℝ) (sub_right_inj.mp e)))
    · intro u v t ht
      obtain ⟨e,f⟩ := kept ht
      exact C.sign i t (sm i u) (sm i v) (fit i e t f)
    · intro v _ u ne
      exact extreme (-T H*(S H*C.a i)+S H*C.b i-J H i) ((W i).pos v) u ne
    · intro v _ u ne
      exact extreme (T H*(S H*C.a i)+S H*C.b i+J H i) ((W i).pos v) u ne
  let d := Graph.place U C.witness
  refine ⟨d,?_,?_⟩
  · rintro (v|⟨i,(_|_),u⟩)
    · exact (C.witness_ok v).large
    · exact (C.sites i (sm i u) (zn _)).2.large
    · exact (C.sites i (sm i u) (zn _)).1.large
  · change target W ≤ Graph.properCount W p m d + missing W skip
    rw [Graph.counted,← Graph.count_relabel W p m A D]
    have e := Graph.ungroup U C.witness p m
    change Graph.count U p m d = _ at e
    rw [e]
    exact ready.lower p m valid
end MRCN.Expansion.Chart
