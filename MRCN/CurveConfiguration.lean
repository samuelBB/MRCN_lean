import MRCN.CurveOptimum

/-! # The crossing criterion for a generalized configuration in the disk
Finitely many points lie in a round disk, with one curve across the disk
through every two of them, no third point on it, and any two curves meeting
once. The sides of these curves form an acyclic order type, and two joining
arcs cross exactly when both side tests of the paper hold.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace MRCN.Split.Pseudolinear

namespace Wires
variable {I B X : Type} [LinearOrder I] [TopologicalSpace B] (W : Wires I B)
  [Fintype I] [Fintype X] {p : X → B} (inj : Function.Injective p)

theorem table_dir {a b : X} {i : I} {s t : Span} (ha : W.line i s = p a) (hb : W.line i t = p b)
    (ne : a ≠ b) : (W.table p inj).dir a b = decide (s < t) := by
  have lt {a b : X} {s t : Span} (ha : W.line i s = p a) (hb : W.line i t = p b) (st : s < t) :
      (W.table p inj).v a < (W.table p inj).v b := by
    refine Disk.index_lt.2 (Prod.Lex.toLex_lt_toLex.2 (.inl ?_))
    change W.key (p a) < W.key (p b)
    rw [← ha, ← hb]
    exact W.line_lt i st
  unfold Disk.SignTable.dir
  rcases lt_trichotomy s t with h | h | h
  · simp [h, (lt ha hb h).le]
  · exact (ne (inj (by rw [← ha, ← hb, h]))).elim
  · simp [h.not_gt, (lt hb ha h).not_ge]

theorem gap_eq (i : I) (a : X) : (W.table p inj).gap i a = val (W.sgn i (p a)) := rfl

omit [Fintype I] in
/-- Curves that separate two points of each other meet between them. -/
theorem between {k l : I} (ne : k ≠ l) {p q : Span}
    (h : val (W.sgn l (W.line k p)) * val (W.sgn l (W.line k q)) < 0) :
    W.height k ≠ W.height l ∧
      ((p < W.meet k l ∧ W.meet k l < q) ∨ (q < W.meet k l ∧ W.meet k l < p)) := by
  have opp : ∀ s t : SignType, val s * val t < 0 → (s = 1 ∧ t = -1) ∨ (s = -1 ∧ t = 1) := by
    have tri : ∀ s : SignType, s = 0 ∨ s = 1 ∨ s = -1 := by decide
    intro s t h
    rcases tri s with rfl | rfl | rfl <;> rcases tri t with rfl | rfl | rfl <;>
      first
        | exact .inl ⟨rfl, rfl⟩
        | exact .inr ⟨rfl, rfl⟩
        | (exfalso; revert h; norm_num [val0, val1, valm])
  have o := opp _ _ h
  rcases lt_trichotomy (W.height k) (W.height l) with c | c | c
  · refine ⟨c.ne, ?_⟩
    rcases o with ⟨a, b⟩ | ⟨a, b⟩
    · exact .inl ⟨(W.low _ _ c p).1.1 a, (W.low _ _ c q).2.1 b⟩
    · exact .inr ⟨(W.low _ _ c q).1.1 b, (W.low _ _ c p).2.1 a⟩
  · rcases W.par k l ne c with a | a <;> rw [(a p).1, (a q).1] at o <;>
      exact absurd o (by decide)
  · refine ⟨c.ne', ?_⟩
    rcases o with ⟨a, b⟩ | ⟨a, b⟩
    · exact .inr ⟨(W.high _ _ c q).2.1 b, (W.high _ _ c p).1.1 a⟩
    · exact .inl ⟨(W.high _ _ c p).2.1 a, (W.high _ _ c q).1.1 b⟩

omit [Fintype I] in
theorem meets {k l : I} (h : W.height k ≠ W.height l) :
    W.line k (W.meet k l) = W.line l (W.meet l k) := by
  rcases lt_or_gt_of_ne h with c | c
  · exact W.common c
  · exact (W.common c).symm

end Wires

namespace Disk
open Antipodal

/-- Points in the disk with a curve through every two of them. Curves are
read towards the right half of the circle. -/
structure Configuration (X J : Type) where
  radiusSq : ℝ
  pos : 0 < radiusSq
  curve : J → Curve radiusSq
  right : ∀ i, RightEnd ((curve i).path 1)
  once : ∀ i j, i ≠ j → (curve i).Once (curve j)
  pt : X → Pt
  inj : Function.Injective pt
  inside : ∀ a, normSq (pt a) < radiusSq
  join : X → X → J
  swap : ∀ a b, join b a = join a b
  param : X → X → Span
  through : ∀ a b, a ≠ b → (curve (join a b)).path (inn (param a b)) = pt a
  alone : ∀ a b c, a ≠ b → (∃ t, (curve (join a b)).path t = pt c) → c = a ∨ c = b

namespace Configuration
variable {X J : Type} (P : Configuration X J)

/-- The point c lies on the left of the curve directed from a to b. -/
def Left (a b c : X) : Prop :=
  (P.param a b < P.param b a ∧ (P.curve (P.join a b)).sgn (P.pt c) = 1) ∨
  (P.param b a < P.param a b ∧ (P.curve (P.join a b)).sgn (P.pt c) = -1)

/-- Strictly between a and b on their curve. -/
def Between (a b : X) (t : Span) : Prop :=
  (P.param a b < t ∧ t < P.param b a) ∨ (P.param b a < t ∧ t < P.param a b)

/-- The open joining arcs of a, b and of c, d have a common point. -/
def Meet (a b c d : X) : Prop :=
  ∃ s t, P.Between a b s ∧ P.Between c d t ∧
    (P.curve (P.join a b)).path (inn s) = (P.curve (P.join c d)).path (inn t)

/-- Lemma 3.2 for a finite configuration in the disk. -/
theorem criterion [Fintype X] [Fintype J] :
    ∃ t : Turns X, t.Acyclic ∧
      (∀ a b c, [a, b, c].Nodup → (t.side a b c = true ↔ P.Left a b c)) ∧
      ∀ a b c d, [a, b, c, d].Nodup → (P.Meet a b c d ↔ t.cross (a, b) (c, d)) := by
  let key : J → ℝ ×ₗ Fin (Fintype.card J) := fun i =>
    toLex (((P.curve i).path 1).2, Fintype.equivFin J i)
  have ik : Function.Injective key := fun a b e =>
    (Fintype.equivFin J).injective (congrArg (fun x => (ofLex x).2) e)
  letI : LinearOrder J := LinearOrder.lift' key ik
  obtain ⟨W, sg, ln⟩ := curves_wires (J := J) P.pos P.curve P.right P.once (fun i j h => by
    have h' : key i < key j := h
    rcases Prod.Lex.toLex_lt_toLex.1 h' with a | a
    · exact a.le
    · exact a.1.le)
  let p : X → Open P.radiusSq := fun a => ⟨P.pt a, P.inside a⟩
  have ip : Function.Injective p := fun a b e => P.inj (congrArg Subtype.val e)
  let T := W.table p ip
  have l1 {a b : X} (ne : a ≠ b) : W.line (P.join a b) (P.param a b) = p a :=
    Subtype.ext ((ln _ _).trans (P.through a b ne))
  have l2 {a b : X} (ne : a ≠ b) : W.line (P.join a b) (P.param b a) = p b := by
    rw [← P.swap a b]; exact l1 ne.symm
  have z1 {a b : X} (ne : a ≠ b) : T.gap (P.join a b) a = 0 :=
    Wires.val_zero.2 ((W.zero _ _).2 ⟨_, l1 ne⟩)
  have z2 {a b : X} (ne : a ≠ b) : T.gap (P.join a b) b = 0 :=
    Wires.val_zero.2 ((W.zero _ _).2 ⟨_, l2 ne⟩)
  have off {a b c : X} (ne : a ≠ b) (ca : c ≠ a) (cb : c ≠ b) :
      W.sgn (P.join a b) (p c) ≠ 0 := by
    rw [sg]
    intro h
    exact ((P.alone a b c ne ((P.curve _).sgn_zero.1 h)).elim ca cb)
  have side {a b c : X} (ne : a ≠ b) (ca : c ≠ a) (cb : c ≠ b) :
      T.rays.turns.side a b c =
        (decide (P.param a b < P.param b a) == signBit (T.gap (P.join a b) c)) := by
    rw [T.reads ne (z1 ne) (z2 ne) fun h => off ne ca cb (Wires.val_zero.1 h),
      W.table_dir ip (l1 ne) (l2 ne) ne]
  have dist {a b : X} (ne : a ≠ b) : P.param a b ≠ P.param b a := fun h =>
    ne (ip (by rw [← l1 ne, ← l2 ne, h]))
  refine ⟨T.rays.turns, T.acyclic, ?_, ?_⟩
  · intro a b c nd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
    obtain ⟨⟨ab, ac⟩, bc, -⟩ := nd
    rw [side ab (Ne.symm ac) (Ne.symm bc), W.gap_eq, Left, ← sg _ (p c)]
    have o := off ab (Ne.symm ac) (Ne.symm bc)
    have tri : ∀ s : SignType, s ≠ 0 → s = 1 ∨ s = -1 := by decide
    rcases tri _ o with h | h <;> rcases lt_or_gt_of_ne (dist ab) with q | q <;>
      simp [h, q, q.not_gt, Wires.val, signBit]
  · intro a b c d nd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
    obtain ⟨⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd, -⟩ := nd
    have ne : P.join a b ≠ P.join c d := by
      intro h
      have := P.alone a b c ab ⟨inn (P.param c d), by rw [h]; exact P.through c d cd⟩
      exact this.elim (Ne.symm ac) (Ne.symm bc)
    constructor
    · rintro ⟨s, t, hs, ht, e⟩
      have e' : W.line (P.join a b) s = W.line (P.join c d) t :=
        Subtype.ext (by rw [ln, ln, e])
      have half {a b : X} {l : J} (ab : a ≠ b) (ne : P.join a b ≠ l) {s : Span}
          (hs : P.Between a b s) (z : W.sgn l (W.line (P.join a b) s) = 0) :
          T.gap l a * T.gap l b < 0 := by
        rw [W.gap_eq, W.gap_eq, ← l1 ab, ← l2 ab]
        rcases hs with h | h
        · exact Wires.val_opp (W.opposite ne h.1 h.2 z)
        · rw [mul_comm]
          exact Wires.val_opp (W.opposite ne h.1 h.2 z)
      exact T.crosses (e := (a, b)) (f := (c, d)) ab cd ⟨ac, ad, bc, bd⟩ (z1 ab) (z2 ab)
        (z1 cd) (z2 cd) (half ab ne hs ((W.zero _ _).2 ⟨t, e'.symm⟩))
        (half cd ne.symm ht ((W.zero _ _).2 ⟨s, e'⟩))
    · rintro ⟨-, h⟩
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
      have half {a b c d : X} (cd : c ≠ d) (ca : c ≠ a) (cb : c ≠ b) (da : d ≠ a) (db : d ≠ b)
          (h : (T.rays.turns.side c d a != T.rays.turns.side c d b) = true) :
          T.gap (P.join c d) a * T.gap (P.join c d) b < 0 := by
        rw [side cd (Ne.symm ca) (Ne.symm da), side cd (Ne.symm cb) (Ne.symm db)] at h
        have bits : ∀ k x y : Bool, ((k == x) != (k == y)) = (x != y) := by decide
        rw [bits] at h
        exact (bit_opp (fun z => off cd (Ne.symm ca) (Ne.symm da) (Wires.val_zero.1 z))
          (fun z => off cd (Ne.symm cb) (Ne.symm db) (Wires.val_zero.1 z))).mp h
      have g1 := half cd (Ne.symm ac) (Ne.symm bc) (Ne.symm ad) (Ne.symm bd) h1
      have g2 := half ab ac ad bc bd h2
      rw [W.gap_eq, W.gap_eq, ← l1 ab, ← l2 ab] at g1
      rw [W.gap_eq, W.gap_eq, ← l1 cd, ← l2 cd] at g2
      obtain ⟨ht, m1⟩ := W.between ne g1
      obtain ⟨-, m2⟩ := W.between ne.symm g2
      refine ⟨_, _, m1, m2, ?_⟩
      have := congrArg Subtype.val (W.meets ht)
      rwa [ln, ln] at this

end Configuration
end Disk
end MRCN.Split.Pseudolinear
