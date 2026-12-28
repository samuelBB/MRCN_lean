import MRCN.CurveOptimum
import MRCN.EndTable
import MRCN.EndCount
import MRCN.Reduction

/-! # Completeness for pseudolinear realizations in the disk
A sign specification is realized by points and oriented curves across a disk,
two curves sharing exactly one point. Then the dense graph of the
specification has a pseudolinear drawing with at least the threshold number
of crossings. This is the pseudolinear half of 4.5. It uses neither a convex
chain nor a window in a topological plane (4.3 and 4.4).
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace MRCN.Split
open Finset

namespace Turns
variable {X Y : Type}

/-- The order type of points chosen from a larger order type. -/
def along (t : Turns Y) {f : X → Y} (inj : Function.Injective f) : Turns X where
  side a b c := t.side (f a) (f b) (f c)
  rev a b c h := t.rev _ _ _ (by simpa using h.map inj)
  cyc a b c h := t.cyc _ _ _ (by simpa using h.map inj)
  gp p q a b c h := t.gp _ _ _ _ _ (by simpa using h.map inj)

theorem along_acyclic {t : Turns Y} {f : X → Y} (inj : Function.Injective f) (h : t.Acyclic) :
    (t.along inj).Acyclic := fun a b c d nd =>
  h (f a) (f b) (f c) (f d) (by simpa using nd.map inj)

theorem along_extreme {t : Turns Y} {f : X → Y} (inj : Function.Injective f) {p : X}
    (h : t.extreme (f p)) : (t.along inj).extreme p := fun a b c nd =>
  h (f a) (f b) (f c) (by simpa using nd.map inj)

end Turns

namespace Pseudolinear.Disk
open Antipodal
variable {R : ℝ}

namespace Curve
variable (C : Curve R)

/-- The side of an oriented curve that contains the circle on its left. -/
def OnLeft (x : Pt) : Prop := C.Above x
/-- The side of an oriented curve that contains the circle on its right. -/
def OnRight (x : Pt) : Prop := C.rev.Above x

theorem rev_off : C.rev.off = C.off := by
  ext x
  constructor
  · rintro ⟨a, b⟩
    exact ⟨a, fun t e => b (unitInterval.symm t) (by rw [rev_path, unitInterval.symm_symm, e])⟩
  · rintro ⟨a, b⟩
    exact ⟨a, fun t e => b (unitInterval.symm t) (by rw [← rev_path, e])⟩

theorem rev_one : C.rev.path 1 = -C.path 1 := by simp [rev_path, C.start]

theorem rev_right {x : Pt} (h : C.OnLeft x) : C.rev.OnRight x := by
  unfold OnRight Above
  rw [rev_off, rev_off, rev_one, rev_one, neg_neg]
  exact h

variable {C}

theorem OnLeft.sgn {x : Pt} (h : C.OnLeft x) : C.sgn x = 1 := by
  have a : C.Above x := h
  rw [Curve.sgn, if_neg (fun ⟨t, e⟩ => a.source_mem.2 t e), if_pos a]

theorem OnRight.sgn (hR : 0 < R) {x : Pt} (h : C.OnRight x) : C.sgn x = -1 := by
  have e : turnLeft (C.rev.path 1) = -turnLeft (C.path 1) := by
    rw [rev_one]; simp [turnLeft]
  unfold OnRight Above at h
  rw [rev_off, e] at h
  rw [C.sgn_joined h]
  refine C.sgn_down hR ?_ (by rw [cr_neg, C.left_cr]; exact neg_lt_zero.2 hR)
  have := C.left_rim
  simp only [normSq, Prod.fst_neg, Prod.snd_neg, neg_sq] at this ⊢
  exact this

/-- Reading the curve towards the right half of the circle keeps or exchanges
the two sides. -/
theorem orient_sgn (hR : 0 < R) (C : Curve R) : ∃ s : Bool, ∀ x,
    (C.OnLeft x → C.orient.sgn x = if s then 1 else -1) ∧
    (C.OnRight x → C.orient.sgn x = if s then -1 else 1) := by
  unfold orient
  split
  · exact ⟨true, fun x => ⟨fun h => h.sgn, fun h => h.sgn hR⟩⟩
  · refine ⟨false, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact (C.rev_right h).sgn hR
    · exact OnLeft.sgn (C := C.rev) h

end Curve

end Pseudolinear.Disk
end MRCN.Split

namespace MRCN.Dense
open Split Finset Graph Split.Pseudolinear Split.Pseudolinear.Disk Split.Pseudolinear.Disk.Antipodal
variable {I V : Type}

/-- Points in a disk and one oriented curve across the disk for every row.
Two curves share exactly one point, and the readers of a row lie on the
prescribed sides of its curve. Other points may lie anywhere, also on curves. -/
structure Realization (W : I → Row V) where
  radiusSq : ℝ
  pos : 0 < radiusSq
  curve : I → Curve radiusSq
  once : ∀ i j, i ≠ j → (curve i).Once (curve j)
  pt : V → Pt
  inj : Function.Injective pt
  inside : ∀ v, normSq (pt v) < radiusSq
  sign : ∀ i, ∀ v ∈ (W i).R,
    if (W i).pos v then (curve i).OnLeft (pt v) else (curve i).OnRight (pt v)

section
variable (W : I → Row V) (s : I → Bool)

/-- The place of a site in its cluster. Flipped rows are listed backwards. -/
def place (i : I) (u : Ix (W i).k) : ℕ :=
  if s i then siteRank u else (W i).k + 1 - siteRank u

theorem place_lt {i : I} {u x : Ix (W i).k} (ne : u ≠ x) :
    decide (place W s i u < place W s i x) = (decide (siteRank u < siteRank x) == s i) := by
  have a := siteRank_lt u
  have b := siteRank_lt x
  have c : siteRank u ≠ siteRank x := siteRank_inj.ne ne
  unfold place
  cases s i
  · by_cases h : siteRank u < siteRank x
    · simp only [Bool.false_eq_true, if_false, decide_eq_true h]
      exact decide_eq_false (by omega)
    · simp only [Bool.false_eq_true, if_false, decide_eq_false h]
      exact decide_eq_true (by omega)
  · simp only [if_true, beq_true]

theorem place_inj {i : I} : Function.Injective (place W s i) := by
  intro u x h
  by_contra ne
  have a := place_lt W s ne
  have b := place_lt W s (Ne.symm ne)
  have c : siteRank u ≠ siteRank x := siteRank_inj.ne ne
  rw [h, decide_eq_false (lt_irrefl _)] at a b
  rcases lt_or_gt_of_ne c with l | l
  · rw [decide_eq_true l] at a; rw [decide_eq_false l.not_gt] at b
    revert a b; cases s i <;> decide
  · rw [decide_eq_false l.not_gt] at a; rw [decide_eq_true l] at b
    revert a b; cases s i <;> decide

variable [Fintype I]

/-- A common size for all clusters. -/
def width : ℕ := (∑ i, (W i).k) + 2

theorem place_small (i : I) (u : Ix (W i).k) : place W s i u < width W := by
  have a := siteRank_lt u
  have b : (W i).k ≤ ∑ j, (W j).k :=
    single_le_sum (f := fun j => (W j).k) (fun _ _ => Nat.zero_le _) (mem_univ i)
  unfold place width
  split <;> omega

def spot (i : I) (u : Ix (W i).k) : Fin (width W) := ⟨place W s i u, place_small W s i u⟩

theorem spot_lt {i : I} {u x : Ix (W i).k} (ne : u ≠ x) :
    decide (spot W s i u < spot W s i x) = (decide (siteRank u < siteRank x) == s i) := by
  rw [← place_lt W s ne]
  exact decide_eq_decide.2 Fin.lt_def

theorem spot_inj {i : I} : Function.Injective (spot W s i) := fun _ _ h =>
  place_inj W s (congrArg Fin.val h)

/-- The vertices of the dense graph among the points and ends. -/
def node : Vertex W → EndNode V I (Fin (width W))
  | .inl v => .apex v
  | .inr ⟨i, true, u⟩ => .left i (spot W s i u)
  | .inr ⟨i, false, u⟩ => .right i (spot W s i u)

theorem node_inj : Function.Injective (node W s) := by
  rintro (v | ⟨i, _ | _, u⟩) (w | ⟨j, _ | _, x⟩) h
  · have h' : (.apex v : EndNode V I (Fin (width W))) = .apex w := h
    injection h' with h'; rw [h']
  · have h' : (.apex v : EndNode V I (Fin (width W))) = .right j (spot W s j x) := h
    cases h'
  · have h' : (.apex v : EndNode V I (Fin (width W))) = .left j (spot W s j x) := h
    cases h'
  · have h' : (.right i (spot W s i u) : EndNode V I (Fin (width W))) = .apex w := h
    cases h'
  · have h' : (.right i (spot W s i u) : EndNode V I (Fin (width W))) = .right j (spot W s j x) := h
    injection h' with h1 h2; subst h1; rw [spot_inj W s h2]
  · have h' : (.right i (spot W s i u) : EndNode V I (Fin (width W))) = .left j (spot W s j x) := h
    cases h'
  · have h' : (.left i (spot W s i u) : EndNode V I (Fin (width W))) = .apex w := h
    cases h'
  · have h' : (.left i (spot W s i u) : EndNode V I (Fin (width W))) = .right j (spot W s j x) := h
    cases h'
  · have h' : (.left i (spot W s i u) : EndNode V I (Fin (width W))) = .left j (spot W s j x) := h
    injection h' with h1 h2; subst h1; rw [spot_inj W s h2]

end

variable [Fintype I] [Fintype V] {W : I → Row V}

/-- Rows with the right signs, one flip per row allowed, give the end signs. -/
theorem end_signs [LinearOrder I] (S : Disk.Rows V I) (s : I → Bool)
    (sign : ∀ i, ∀ v ∈ (W i).R, S.above i v ↔ (W i).pos v = s i) :
    EndSigns W ((S.turns (U := Fin (width W))).along (node_inj W s)) s := by
  classical
  have big : 2 ≤ Fintype.card (Fin (width W)) := by rw [Fintype.card_fin]; unfold width; omega
  constructor
  · rintro i (_ | _) u
    · exact Turns.along_extreme _ (S.right_extreme big i _)
    · exact Turns.along_extreme _ (S.left_extreme big i _)
  · intro i u v z hz
    refine (S.side_apex i (spot W s i u) (spot W s i v) z).trans ?_
    rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]
    exact sign i z hz
  · intro i u v x ne
    have d : Disk.Rows.lo i (spot W s i u) ≠ Disk.Rows.lo i (spot W s i x) := fun e =>
      ne (spot_inj W s (Disk.Rows.lo_inj e).2)
    refine (S.side_left (w := spot W s i v) d).trans ?_
    rw [← spot_lt W s ne]
    refine decide_eq_decide.2 (Disk.Rows.lo_lt.trans ?_)
    simp
  · intro i u v y ne
    have d : Disk.Rows.hi i (spot W s i v) ≠ Disk.Rows.hi i (spot W s i y) := fun e =>
      ne (spot_inj W s (Disk.Rows.hi_inj e).2)
    refine (S.side_right (u := spot W s i u) d).trans ?_
    rw [← spot_lt W s ne]
    refine decide_eq_decide.2 (Disk.Rows.hi_lt.trans ?_)
    simp
  · intro i j ne u v
    refine ⟨decide (j < i), ?_⟩
    rintro (_ | _) x
    · have d : Disk.Rows.hi i (spot W s i v) ≠ Disk.Rows.hi j (spot W s j x) := fun e => ne (Disk.Rows.hi_inj e).1
      refine (S.side_right (u := spot W s i u) d).trans ?_
      have k : Disk.Rows.hi i (spot W s i v) < Disk.Rows.hi j (spot W s j x) ↔ ¬j < i := by
        rw [Disk.Rows.hi_lt, not_lt]
        exact ⟨fun h => h.elim le_of_lt fun h => (ne h.1).elim, fun h => .inl (lt_of_le_of_ne h ne)⟩
      rw [decide_eq_decide.2 k, decide_not]
      cases decide (j < i) <;> rfl
    · have d : Disk.Rows.lo i (spot W s i u) ≠ Disk.Rows.lo j (spot W s j x) := fun e => ne (Disk.Rows.lo_inj e).1
      refine (S.side_left (w := spot W s i v) d).trans ?_
      have k : Disk.Rows.lo i (spot W s i u) < Disk.Rows.lo j (spot W s j x) ↔ j < i := by
        rw [Disk.Rows.lo_lt]
        exact ⟨fun h => h.elim id fun h => (ne h.1).elim, .inl⟩
      rw [decide_eq_decide.2 k, beq_true]

namespace Realization
variable (D : Realization W)
include D

/-- The points of a realization have an order that fits the rows. -/
theorem rows : ∃ (_ : LinearOrder I) (S : Disk.Rows V I) (s : I → Bool),
    ∀ i, ∀ v ∈ (W i).R, S.above i v ↔ (W i).pos v = s i := by
  let K i := (D.curve i).orient
  let key : I → ℝ ×ₗ Fin (Fintype.card I) := fun i =>
    toLex (((K i).path 1).2, Fintype.equivFin I i)
  have ik : Function.Injective key := fun a b e =>
    (Fintype.equivFin I).injective (congrArg (fun x => (ofLex x).2) e)
  letI L : LinearOrder I := LinearOrder.lift' key ik
  obtain ⟨A, sg, -⟩ := curves_wires (J := I) D.pos K (fun i => Curve.orient_right D.pos)
    (fun i j ne => (D.once i j ne).orient) (fun i j h => by
      have h' : key i < key j := h
      rcases Prod.Lex.toLex_lt_toLex.1 h' with a | a
      · exact a.le
      · exact a.1.le)
  let p : V → Open D.radiusSq := fun a => ⟨D.pt a, D.inside a⟩
  have ip : Function.Injective p := fun a b e => D.inj (congrArg Subtype.val e)
  let T := A.table p ip
  have up (i : I) (a : V) : 0 ≤ T.gap i a ↔ 0 ≤ A.sgn i (p a) := Wires.val_nonneg
  let S : Disk.Rows V I :=
    { above := fun i a => 0 ≤ T.gap i a
      vp := T.v
      inj := T.v_inj
      sep := by
        intro i j a b ij ab ia ja ib jb
        have hi : T.ht i < T.ht j := (index_lt (f := (id : I → I))).2 ij
        have ja' : ¬0 ≤ T.gap j a := ja
        have ib' : ¬0 ≤ T.gap i b := ib
        exact T.ordered hi ab ia (not_le.1 ja').le (not_le.1 ib').le jb }
  choose s hs using fun i => Curve.orient_sgn D.pos (D.curve i)
  refine ⟨L, S, s, fun i v hv => ?_⟩
  refine (up i v).trans ?_
  rw [sg]
  have h := D.sign i v hv
  change 0 ≤ (D.curve i).orient.sgn (D.pt v) ↔ _
  cases hp : (W i).pos v
  · rw [hp, if_neg (by decide)] at h
    rw [(hs i _).2 h]
    cases s i <;> decide
  · rw [hp, if_pos rfl] at h
    rw [(hs i _).1 h]
    cases s i <;> decide

variable {p m : V}

/-- A realization gives an acyclic order type with at least the threshold
number of crossings. -/
theorem order_type (valid : ∀ i, Valid (W i) p m) : ∃ t : Turns (Vertex W), t.Acyclic ∧
    target W ≤ (Split.score (ends W p m) t.cross : ℝ) := by
  obtain ⟨L, S, s, sign⟩ := D.rows
  exact ⟨_, Turns.along_acyclic (node_inj W s) S.turns_acyclic,
    target_le W p m (end_signs S s sign) valid⟩

/-- The threshold is at most the abstract optimum of the dense graph. -/
theorem le_abstract (valid : ∀ i, Valid (W i) p m) :
    target W ≤ (opt abstractOrders (ends W p m) : ℝ) := by
  obtain ⟨t, ac, h⟩ := D.order_type valid
  exact h.trans (Nat.cast_le.2 (le_opt abstractOrders _ ⟨t, ac, trivial, rfl⟩))

/-- The pseudolinear half of 4.5: some drawing of the dense graph with
x-monotone supports reaches the threshold. -/
theorem completeness (ne : p ≠ m) (valid : ∀ i, Valid (W i) p m) :
    Graph.Simple (ends W p m) ∧ ∃ a, ∃ E : Disk.Drawing (ends W p m) a,
      target W ≤ E.total (fun _ => 1) := by
  have simple := Graph.simple W p m ne
  obtain ⟨⟨a, E, e⟩, -⟩ := Disk.optimum simple
  exact ⟨simple, a, E, by rw [e]; exact D.le_abstract valid⟩

/-- The maximum over all pseudolinear drawings in a disk, with arbitrary
supporting curves, is at least the threshold. -/
theorem maximum (ne : p ≠ m) (valid : ∀ i, Valid (W i) p m) :
    ∃ v, IsGreatest (curveScores (ends W p m) (fun _ => 1)) v ∧ target W ≤ v :=
  ⟨_, curve_optimum (Graph.simple W p m ne), D.le_abstract valid⟩

end Realization
end MRCN.Dense
