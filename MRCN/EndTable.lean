import MRCN.SignTable
import MRCN.ExtremeChord

/-! # Endpoint clusters on two convex chains
Finitely many points have signs against ordered rows. Each row gets a cluster
of left ends and a cluster of right ends. The table below has one curve for
every pair of a left and a right end of one row and one supporting curve
through every two consecutive left ends, and through every two consecutive
right ends. It is a sign table, so it has an acyclic order type in which all
these signs are read correctly and every end is extreme. This replaces the
convex chains, the window and the endpoint caps of 4.3 and 4.4.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace MRCN.Split

/-- A point is extreme when some line through it has all other points on one side. -/
theorem Turns.extreme_of_line {X : Type} (t : Turns X) {p q : X} (pq : p ≠ q) {s : Bool}
    (h : ∀ c, c ≠ p → c ≠ q → t.side p q c = s) : t.extreme p := by
  intro a b c nd
  have nd' := nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at nd'
  obtain ⟨⟨pa, pb, pc⟩, ⟨ab, ac⟩, bc⟩ := nd'
  by_contra bad
  rw [Bool.not_eq_false] at bad
  have b' := bad
  unfold inside at b'
  rw [t.cyc p a b (by simp; grind), t.cyc p b c (by simp; grind), t.cyc p c a (by simp; grind)] at b'
  have spin : ∀ {x y z : X}, [p, x, y, z].Nodup → q = x →
      three (t.side p x y) (t.side p y z) (t.side p z x) = true → False := by
    rintro x y z n rfl e
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true] at n
    obtain ⟨⟨px, py, pz⟩, ⟨xy, xz⟩, yz⟩ := n
    rw [t.last_rev p q z (by simp; grind), h y (Ne.symm py) (Ne.symm xy), h z (Ne.symm pz) (Ne.symm xz)] at e
    exact (show ∀ s u : Bool, three s u (!s) = true → False by decide) _ _ e
  have turn : ∀ x y z : Bool, three x y z = true → three y z x = true := by decide
  by_cases qa : q = a
  · exact spin nd qa b'
  by_cases qb : q = b
  · exact spin (by simp; grind) qb (turn _ _ _ b')
  by_cases qc : q = c
  · exact spin (by simp; grind) qc (turn _ _ _ (turn _ _ _ b'))
  have g := t.gp p q a b c (by simp; grind)
  rw [h a (Ne.symm pa) (Ne.symm qa), h b (Ne.symm pb) (Ne.symm qb), h c (Ne.symm pc) (Ne.symm qc),
    t.cyc p a b (by simp; grind), t.cyc p b c (by simp; grind), t.cyc p c a (by simp; grind)] at g
  unfold varied at g
  exact (show ∀ s x y z : Bool, three x y z = true → (x == s) ≠ (y == s) ∨ (y == s) ≠ (z == s) → False by decide)
    _ _ _ _ b' g

namespace Pseudolinear.Disk
open Finset

/-- Rows, points and their signs. A point on a row counts as above it. -/
structure Rows (V I : Type) [LinearOrder I] where
  above : I → V → Prop
  vp : V → ℕ
  inj : Function.Injective vp
  sep : ∀ {i j : I} {a b : V}, i < j → vp a < vp b → above i a → ¬above j a →
    ¬above i b → above j b → False

/-- Left ends, points and right ends. -/
inductive EndNode (V I U : Type)
  | left (i : I) (u : U)
  | apex (v : V)
  | right (i : I) (w : U)
deriving Fintype, DecidableEq

/-- Supports of the right chain, core curves, and supports of the left chain. -/
inductive Guide (I U : Type) (n : ℕ)
  | right (k : Fin n)
  | core (i : I) (u w : U)
  | left (k : Fin n)
deriving Fintype, DecidableEq

namespace Rows
variable {V I U : Type} [LinearOrder I] [LinearOrder U] [Fintype V] [Fintype I] [Fintype U]
  (S : Rows V I)

/-- The number of left ends, which is also the number of right ends. -/
abbrev ends (I U : Type) [Fintype I] [Fintype U] : ℕ := Fintype.card I * Fintype.card U

omit [LinearOrder I] [LinearOrder U] in
theorem ends_left : Fintype.card (Iᵒᵈ ×ₗ U) = ends I U := by
  rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_orderDual]

omit [LinearOrder I] [LinearOrder U] in
theorem ends_right : Fintype.card (I ×ₗ U) = ends I U := by
  rw [Fintype.card_lex, Fintype.card_prod]

def loIso : Fin (ends I U) ≃o (Iᵒᵈ ×ₗ U) := Fintype.orderIsoFinOfCardEq _ ends_left
def hiIso : Fin (ends I U) ≃o (I ×ₗ U) := Fintype.orderIsoFinOfCardEq _ ends_right

/-- Places on the left chain, from the bottom. Higher rows start lower. -/
def lo (i : I) (u : U) : ℕ := (loIso.symm (toLex (OrderDual.toDual i, u)) : Fin (ends I U)).val
/-- Places on the right chain, from the bottom. -/
def hi (i : I) (w : U) : ℕ := (hiIso.symm (toLex (i, w)) : Fin (ends I U)).val

theorem lo_lt {i j : I} {u v : U} : lo i u < lo j v ↔ j < i ∨ (i = j ∧ u < v) := by
  unfold lo
  rw [← Fin.lt_def, OrderIso.lt_iff_lt, Prod.Lex.toLex_lt_toLex]
  simp only [OrderDual.toDual_lt_toDual, EmbeddingLike.apply_eq_iff_eq]

theorem hi_lt {i j : I} {u v : U} : hi i u < hi j v ↔ i < j ∨ (i = j ∧ u < v) := by
  unfold hi
  rw [← Fin.lt_def, OrderIso.lt_iff_lt, Prod.Lex.toLex_lt_toLex]

theorem lo_inj {i j : I} {u v : U} (h : lo i u = lo j v) : i = j ∧ u = v := by
  have e := loIso.symm.injective (Fin.ext h)
  have f := toLex.injective e
  exact ⟨OrderDual.toDual.injective (congrArg Prod.fst f), congrArg Prod.snd f⟩

theorem hi_inj {i j : I} {u v : U} (h : hi i u = hi j v) : i = j ∧ u = v := by
  have e := hiIso.symm.injective (Fin.ext h)
  have f := toLex.injective e
  exact ⟨congrArg Prod.fst f, congrArg Prod.snd f⟩

theorem lo_small (i : I) (u : U) : lo i u < ends I U := Fin.isLt _
theorem hi_small (i : I) (u : U) : hi i u < ends I U := Fin.isLt _

theorem lo_onto {k : ℕ} (h : k < ends I U) : ∃ (i : I) (u : U), lo i u = k :=
  ⟨OrderDual.ofDual (ofLex (loIso ⟨k, h⟩)).1, (ofLex (loIso ⟨k, h⟩)).2, by
    unfold lo
    have : toLex (OrderDual.toDual (OrderDual.ofDual (ofLex (loIso (I := I) (U := U) ⟨k, h⟩)).1),
        (ofLex (loIso (I := I) (U := U) ⟨k, h⟩)).2) = loIso ⟨k, h⟩ := rfl
    rw [this, OrderIso.symm_apply_apply]⟩

theorem hi_onto {k : ℕ} (h : k < ends I U) : ∃ (i : I) (u : U), hi i u = k :=
  ⟨(ofLex (hiIso ⟨k, h⟩)).1, (ofLex (hiIso ⟨k, h⟩)).2, by
    unfold hi
    have : toLex ((ofLex (hiIso (I := I) (U := U) ⟨k, h⟩)).1,
        (ofLex (hiIso (I := I) (U := U) ⟨k, h⟩)).2) = hiIso ⟨k, h⟩ := rfl
    rw [this, OrderIso.symm_apply_apply]⟩

/-- Positions from left to right. -/
def spot : EndNode V I U → ℕ ×ₗ ℤ
  | .left i u => toLex (0, (lo i u : ℤ))
  | .apex v => toLex (1, (S.vp v : ℤ))
  | .right i w => toLex (2, -(hi i w : ℤ))

/-- Slopes, in increasing order. -/
def slope : Guide I U (ends I U) → ℕ ×ₗ (ℤ ×ₗ ℤ)
  | .right k => toLex (0, toLex ((k.val : ℤ), 0))
  | .core i u w => toLex (1, toLex ((hi i w : ℤ), -(lo i u : ℤ)))
  | .left k => toLex (2, toLex (-(k.val : ℤ), 0))

open scoped Classical in
/-- The sign of a point against a curve. -/
def side : Guide I U (ends I U) → EndNode V I U → ℝ
  | .right k, .right j y => if hi j y = k.val ∨ hi j y = k.val + 1 then 0 else -1
  | .right _, _ => -1
  | .left k, .left j x => if lo j x = k.val ∨ lo j x = k.val + 1 then 0 else -1
  | .left _, _ => -1
  | .core i u _, .left j x => (lo j x : ℝ) - lo i u
  | .core i _ _, .apex v => if S.above i v then 1 else -1
  | .core i _ w, .right j y => (hi j y : ℝ) - hi i w

section
variable {S}

omit [Fintype V] in
theorem apex_nonneg {i : I} {u w : U} {v : V} :
    0 ≤ S.side (.core i u w) (.apex v) ↔ S.above i v := by
  by_cases h : S.above i v
  · simp [side, h]
  · refine iff_of_false ?_ h
    simp only [side, if_neg h]; norm_num

omit [Fintype V] in
theorem apex_nonpos {i : I} {u w : U} {v : V} :
    S.side (.core i u w) (.apex v) ≤ 0 ↔ ¬S.above i v := by
  by_cases h : S.above i v
  · refine iff_of_false ?_ (not_not_intro h)
    simp only [side, if_pos h]; norm_num
  · simp [side, h]

omit [Fintype V] in
theorem left_nonneg {i j : I} {u w x : U} : 0 ≤ S.side (.core i u w) (.left j x) ↔ lo i u ≤ lo j x := by
  simp only [side, sub_nonneg, Nat.cast_le]
omit [Fintype V] in
theorem left_nonpos {i j : I} {u w x : U} : S.side (.core i u w) (.left j x) ≤ 0 ↔ lo j x ≤ lo i u := by
  simp only [side, sub_nonpos, Nat.cast_le]
omit [Fintype V] in
theorem right_nonneg {i j : I} {u w y : U} : 0 ≤ S.side (.core i u w) (.right j y) ↔ hi i w ≤ hi j y := by
  simp only [side, sub_nonneg, Nat.cast_le]
omit [Fintype V] in
theorem right_nonpos {i j : I} {u w y : U} : S.side (.core i u w) (.right j y) ≤ 0 ↔ hi j y ≤ hi i w := by
  simp only [side, sub_nonpos, Nat.cast_le]

omit [Fintype V] in
theorem on_left {k : Fin (ends I U)} {a : EndNode V I U} (h : 0 ≤ S.side (.left k) a) :
    ∃ j x, a = .left j x ∧ (lo j x = k.val ∨ lo j x = k.val + 1) := by
  rcases a with ⟨j, x⟩ | v | ⟨j, y⟩
  · by_cases e : lo j x = k.val ∨ lo j x = k.val + 1
    · exact ⟨j, x, rfl, e⟩
    · simp only [side, if_neg e] at h; norm_num at h
  all_goals simp only [side] at h; norm_num at h

omit [Fintype V] in
theorem on_right {k : Fin (ends I U)} {a : EndNode V I U} (h : 0 ≤ S.side (.right k) a) :
    ∃ j x, a = .right j x ∧ (hi j x = k.val ∨ hi j x = k.val + 1) := by
  rcases a with ⟨j, x⟩ | v | ⟨j, y⟩
  · simp only [side] at h; norm_num at h
  · simp only [side] at h; norm_num at h
  · by_cases e : hi j y = k.val ∨ hi j y = k.val + 1
    · exact ⟨j, y, rfl, e⟩
    · simp only [side, if_neg e] at h; norm_num at h

end

omit [Fintype V] in
theorem spot_left {i j : I} {u v : U} : S.spot (.left i u) < S.spot (.left j v) ↔ lo i u < lo j v := by
  simp [spot, Prod.Lex.toLex_lt_toLex]
omit [Fintype V] in
theorem spot_right {i j : I} {u v : U} : S.spot (.right i u) < S.spot (.right j v) ↔ hi j v < hi i u := by
  simp [spot, Prod.Lex.toLex_lt_toLex]
omit [Fintype V] in
theorem spot_apex {a b : V} : S.spot (.apex a : EndNode V I U) < S.spot (.apex b : EndNode V I U) ↔ S.vp a < S.vp b := by
  simp [spot, Prod.Lex.toLex_lt_toLex]

theorem core_slope {i j : I} {u w x y : U}
    (h : slope (.core i u w) < slope (.core j x y : Guide I U (ends I U))) :
    hi i w < hi j y ∨ (hi i w = hi j y ∧ lo j x < lo i u) := by
  simpa [slope, Prod.Lex.toLex_lt_toLex] using h

theorem core_ends {i j : I} {u w x y : U}
    (h : slope (.core i u w) < slope (.core j x y : Guide I U (ends I U)))
    (l : lo i u ≤ lo j x) (r : hi j y ≤ hi i w) : False := by
  rcases core_slope h with a | ⟨-, a⟩ <;> omega

theorem core_row {i j : I} {u w x y : U}
    (h : slope (.core i u w) < slope (.core j x y : Guide I U (ends I U))) : i ≤ j := by
  rcases core_slope h with a | ⟨a, -⟩
  · rcases hi_lt.1 a with b | b
    · exact b.le
    · exact b.1.le
  · exact (hi_inj a).1.le

omit [Fintype V] in
theorem spot_inj : Function.Injective (S.spot : EndNode V I U → _) := by
  rintro (⟨i, u⟩ | v | ⟨i, w⟩) (⟨j, x⟩ | v' | ⟨j, y⟩) h <;>
    simp only [spot, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  · obtain ⟨rfl, rfl⟩ := lo_inj (Nat.cast_injective h.2); rfl
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · obtain rfl := S.inj (Nat.cast_injective h.2); rfl
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · obtain ⟨rfl, rfl⟩ := hi_inj (Nat.cast_injective (neg_injective h.2)); rfl

theorem slope_inj : Function.Injective (slope : Guide I U (ends I U) → _) := by
  rintro (k | ⟨i, u, w⟩ | k) (l | ⟨j, x, y⟩ | l) h <;>
    simp only [slope, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  · rw [Fin.ext (Nat.cast_injective h.2.1)]
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · obtain ⟨rfl, rfl⟩ := hi_inj (Nat.cast_injective h.2.1)
    obtain ⟨-, rfl⟩ := lo_inj (Nat.cast_injective (neg_injective h.2.2)); rfl
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · rw [Fin.ext (Nat.cast_injective (neg_injective h.2.1))]

omit [Fintype V] in
theorem kinds {a b : EndNode V I U} (h : S.spot a < S.spot b) :
    match a, b with
    | .apex _, .left _ _ => False
    | .right _ _, .left _ _ => False
    | .right _ _, .apex _ => False
    | _, _ => True := by
  rcases a with ⟨i, u⟩ | v | ⟨i, w⟩ <;> rcases b with ⟨j, x⟩ | v' | ⟨j, y⟩ <;>
    simp [spot, Prod.Lex.toLex_lt_toLex] at h ⊢

omit [Fintype V] in
/-- Two core curves separate no two points in the wrong order. -/
theorem core_ordered {i j : I} {u w x y : U} {a b : EndNode V I U}
    (kl : slope (.core i u w) < slope (.core j x y : Guide I U (ends I U))) (ab : S.spot a < S.spot b)
    (ka : 0 ≤ S.side (.core i u w) a) (la : S.side (.core j x y) a ≤ 0)
    (kb : S.side (.core i u w) b ≤ 0) (lb : 0 ≤ S.side (.core j x y) b) : False := by
  have le := core_row kl
  rcases a with ⟨m, r⟩ | c | ⟨m, r⟩ <;> rcases b with ⟨n, s⟩ | d | ⟨n, s⟩
  · rw [left_nonneg] at ka; rw [left_nonpos] at kb; rw [spot_left] at ab; omega
  · rw [left_nonneg] at ka; rw [left_nonpos] at la; rw [apex_nonpos] at kb; rw [apex_nonneg] at lb
    have ne : i ≠ j := by rintro rfl; exact kb lb
    have := (lo_lt (u := x) (v := u)).2 (.inl (lt_of_le_of_ne le ne))
    omega
  · rw [left_nonneg] at ka; rw [left_nonpos] at la; rw [right_nonpos] at kb; rw [right_nonneg] at lb
    exact core_ends kl (ka.trans la) (lb.trans kb)
  · exact S.kinds ab
  · rw [apex_nonneg] at ka lb; rw [apex_nonpos] at la kb; rw [spot_apex] at ab
    have ne : i ≠ j := by rintro rfl; exact la ka
    exact S.sep (lt_of_le_of_ne le ne) ab ka la kb lb
  · rw [apex_nonneg] at ka; rw [apex_nonpos] at la; rw [right_nonpos] at kb; rw [right_nonneg] at lb
    have ne : i ≠ j := by rintro rfl; exact la ka
    have := (hi_lt (u := w) (v := y)).2 (.inl (lt_of_le_of_ne le ne))
    omega
  · exact S.kinds ab
  · exact S.kinds ab
  · rw [right_nonpos] at la; rw [right_nonneg] at lb; rw [spot_right] at ab; omega

omit [Fintype V] in
theorem ordered {k l : Guide I U (ends I U)} {a b : EndNode V I U} (kl : slope k < slope l)
    (ab : S.spot a < S.spot b) (ka : 0 ≤ S.side k a) (la : S.side l a ≤ 0) (kb : S.side k b ≤ 0)
    (lb : 0 ≤ S.side l b) : False := by
  rcases k with k | ⟨i, u, w⟩ | k <;> rcases l with l | ⟨j, x, y⟩ | l
  · obtain ⟨m, r, rfl, e⟩ := on_right ka
    obtain ⟨n, s, rfl, f⟩ := on_right lb
    rw [spot_right] at ab
    have : k.val < l.val := by simpa [slope, Prod.Lex.toLex_lt_toLex] using kl
    omega
  · obtain ⟨m, r, rfl, e⟩ := on_right ka
    rcases b with ⟨n, s⟩ | d | ⟨n, s⟩
    · exact S.kinds ab
    · exact S.kinds ab
    · rw [right_nonpos] at la; rw [right_nonneg] at lb; rw [spot_right] at ab; omega
  · obtain ⟨m, r, rfl, e⟩ := on_right ka
    obtain ⟨n, s, rfl, f⟩ := on_left lb
    exact S.kinds ab
  · simp [slope, Prod.Lex.toLex_lt_toLex] at kl
  · exact S.core_ordered kl ab ka la kb lb
  · obtain ⟨n, s, rfl, f⟩ := on_left lb
    rcases a with ⟨m, r⟩ | c | ⟨m, r⟩
    · rw [left_nonneg] at ka; rw [left_nonpos] at kb; rw [spot_left] at ab; omega
    · exact S.kinds ab
    · exact S.kinds ab
  · simp [slope, Prod.Lex.toLex_lt_toLex] at kl
  · simp [slope, Prod.Lex.toLex_lt_toLex] at kl
  · obtain ⟨m, r, rfl, e⟩ := on_left ka
    obtain ⟨n, s, rfl, f⟩ := on_left lb
    rw [spot_left] at ab
    have : l.val < k.val := by simpa [slope, Prod.Lex.toLex_lt_toLex] using kl
    omega

def table : SignTable (EndNode V I U) (Guide I U (ends I U)) where
  v := indexOf S.spot
  v_inj := index_inj S.spot_inj
  ht := indexOf slope
  ht_inj := index_inj slope_inj
  gap := S.side
  ordered kl ab := S.ordered (index_lt.1 kl) (index_lt.1 ab)

/-- The order type of the points and ends. -/
def turns : Turns (EndNode V I U) := S.table.rays.turns

theorem turns_acyclic : (S.turns (U := U)).Acyclic := S.table.acyclic

theorem dir_core (i : I) (u w : U) : S.table.dir (.left i u) (.right i w) = true := by
  refine decide_eq_true (le_of_lt (index_lt.2 ?_))
  simp [spot, Prod.Lex.toLex_lt_toLex]

theorem core_zero (i : I) (u w : U) : S.table.gap (.core i u w) (.left i u) = 0 ∧
    S.table.gap (.core i u w) (.right i w) = 0 := ⟨sub_self _, sub_self _⟩

theorem side_core {i : I} {u w : U} {c : EndNode V I U} (h : S.side (.core i u w) c ≠ 0) :
    S.turns.side (.left i u) (.right i w) c = signBit (S.side (.core i u w) c) := by
  have r := S.table.reads (i := Guide.core i u w) (a := .left i u) (b := .right i w) (c := c)
    (by simp) (S.core_zero i u w).1 (S.core_zero i u w).2 h
  rw [S.dir_core] at r
  exact r.trans (Bool.true_beq _)

open scoped Classical in
theorem side_apex (i : I) (u w : U) (v : V) :
    S.turns.side (.left i u) (.right i w) (.apex v) = decide (S.above i v) := by
  rw [side_core]
  · by_cases h : S.above i v
    · simp [side, signBit, h]
    · simp only [side, signBit, if_neg h, decide_eq_false h]; norm_num
  · by_cases h : S.above i v <;> simp [side, h]

theorem side_left {i j : I} {u w x : U} (ne : lo i u ≠ lo j x) :
    S.turns.side (.left i u) (.right i w) (.left j x) = decide (lo i u < lo j x) := by
  rw [side_core]
  · simp only [side, signBit, sub_pos, Nat.cast_lt]
  · exact sub_ne_zero.2 fun e => ne (Nat.cast_injective e).symm

theorem side_right {i j : I} {u w y : U} (ne : hi i w ≠ hi j y) :
    S.turns.side (.left i u) (.right i w) (.right j y) = decide (hi i w < hi j y) := by
  rw [side_core]
  · simp only [side, signBit, sub_pos, Nat.cast_lt]
  · exact sub_ne_zero.2 fun e => ne (Nat.cast_injective e).symm

theorem extreme_on {g : Guide I U (ends I U)} {a b : EndNode V I U} (ab : a ≠ b) (ha : S.side g a = 0)
    (hb : S.side g b = 0) (rest : ∀ c, c ≠ a → c ≠ b → S.side g c = -1) : S.turns.extreme a := by
  refine S.turns.extreme_of_line ab (s := !S.table.dir a b) fun c ca cb => ?_
  have e := rest c ca cb
  have r := S.table.reads (i := g) ab ha hb (c := c) (by change S.side g c ≠ 0; rw [e]; norm_num)
  change S.table.rays.turns.side a b c = _
  rw [r]
  change (S.table.dir a b == signBit (S.side g c)) = _
  rw [e, show signBit (-1) = false from decide_eq_false (by norm_num)]
  cases S.table.dir a b <;> rfl

omit [LinearOrder I] [LinearOrder U] in
theorem two_ends (big : 2 ≤ Fintype.card U) (i : I) : 2 ≤ ends I U :=
  big.trans (Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.2 ⟨i⟩))

theorem left_extreme (big : 2 ≤ Fintype.card U) (i : I) (u : U) : S.turns.extreme (.left i u) := by
  have two := two_ends (I := I) big i
  have s := lo_small i u
  obtain ⟨k, hk, k', e⟩ : ∃ k : Fin (ends I U), (lo i u = k.val ∨ lo i u = k.val + 1) ∧
      ∃ k', k' < ends I U ∧ k' ≠ lo i u ∧ (k' = k.val ∨ k' = k.val + 1) ∧
        ∀ n, (n = k.val ∨ n = k.val + 1) → n = lo i u ∨ n = k' := by
    by_cases h : lo i u + 1 < ends I U
    · exact ⟨⟨lo i u, s⟩, .inl rfl, lo i u + 1, h, by omega, .inr rfl, by intro n; exact id⟩
    · exact ⟨⟨lo i u - 1, by omega⟩, .inr (by simp only; omega), lo i u - 1, by omega, by omega, .inl rfl,
        by intro n; simp only; omega⟩
  obtain ⟨j, x, f⟩ := lo_onto (I := I) (U := U) e.1
  have two' : lo j x = k.val ∨ lo j x = k.val + 1 := by rw [f]; exact e.2.2.1
  refine S.extreme_on (g := .left k) (a := .left i u) (b := .left j x) ?_ (if_pos hk) (if_pos two') ?_
  · intro h
    injection h with h1 h2
    subst h1; subst h2
    exact e.2.1 f.symm
  · rintro (⟨n, z⟩ | v | ⟨n, z⟩) c1 c2
    · refine if_neg fun h => ?_
      rcases e.2.2.2 _ h with q | q
      · obtain ⟨rfl, rfl⟩ := lo_inj q; exact c1 rfl
      · obtain ⟨rfl, rfl⟩ := lo_inj (q.trans f.symm); exact c2 rfl
    · rfl
    · rfl

theorem right_extreme (big : 2 ≤ Fintype.card U) (i : I) (u : U) : S.turns.extreme (.right i u) := by
  have two := two_ends (I := I) big i
  have s := hi_small i u
  obtain ⟨k, hk, k', e⟩ : ∃ k : Fin (ends I U), (hi i u = k.val ∨ hi i u = k.val + 1) ∧
      ∃ k', k' < ends I U ∧ k' ≠ hi i u ∧ (k' = k.val ∨ k' = k.val + 1) ∧
        ∀ n, (n = k.val ∨ n = k.val + 1) → n = hi i u ∨ n = k' := by
    by_cases h : hi i u + 1 < ends I U
    · exact ⟨⟨hi i u, s⟩, .inl rfl, hi i u + 1, h, by omega, .inr rfl, by intro n; exact id⟩
    · exact ⟨⟨hi i u - 1, by omega⟩, .inr (by simp only; omega), hi i u - 1, by omega, by omega, .inl rfl,
        by intro n; simp only; omega⟩
  obtain ⟨j, x, f⟩ := hi_onto (I := I) (U := U) e.1
  have two' : hi j x = k.val ∨ hi j x = k.val + 1 := by rw [f]; exact e.2.2.1
  refine S.extreme_on (g := .right k) (a := .right i u) (b := .right j x) ?_ (if_pos hk) (if_pos two') ?_
  · intro h
    injection h with h1 h2
    subst h1; subst h2
    exact e.2.1 f.symm
  · rintro (⟨n, z⟩ | v | ⟨n, z⟩) c1 c2
    · rfl
    · rfl
    · refine if_neg fun h => ?_
      rcases e.2.2.2 _ h with q | q
      · obtain ⟨rfl, rfl⟩ := hi_inj q; exact c1 rfl
      · obtain ⟨rfl, rfl⟩ := hi_inj (q.trans f.symm); exact c2 rfl

end Rows
end Pseudolinear.Disk
end MRCN.Split
