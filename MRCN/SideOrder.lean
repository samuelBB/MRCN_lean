import MRCN.CurveDrawing
import Mathlib.Data.Sign.Basic
import Mathlib.Order.PiLex

/-! # Signs of points against curves that meet once
Curves are given by parametrizations and by sign functions on a space whose
one-point complements are connected. Two curves of different height change
sides once along each other; curves of equal height stay on opposite sides.
From these facts alone, the points have a linear order in which the left
wedge of any two curves comes before their right wedge.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace MRCN.Split.Pseudolinear

abbrev Span := Set.Ioo (0 : ℝ) 1

structure Wires (I B : Type) [LinearOrder I] [TopologicalSpace B] where
  line : I → Span → B
  inj : ∀ i, Function.Injective (line i)
  sgn : I → B → SignType
  zero : ∀ i x, sgn i x = 0 ↔ ∃ t, line i t = x
  opos : ∀ i, IsOpen {x | sgn i x = 1}
  oneg : ∀ i, IsOpen {x | sgn i x = -1}
  height : I → ℝ
  mono : ∀ i j, i < j → height i ≤ height j
  meet : I → I → Span
  low : ∀ i j, height i < height j → ∀ t,
    (sgn j (line i t) = 1 ↔ t < meet i j) ∧ (sgn j (line i t) = -1 ↔ meet i j < t)
  high : ∀ i j, height i < height j → ∀ t,
    (sgn i (line j t) = 1 ↔ meet j i < t) ∧ (sgn i (line j t) = -1 ↔ t < meet j i)
  par : ∀ i j, i ≠ j → height i = height j →
    (∀ t, sgn j (line i t) = 1 ∧ sgn i (line j t) = -1) ∨
    (∀ t, sgn j (line i t) = -1 ∧ sgn i (line j t) = 1)
  conn : ∀ z : B, IsPreconnected ({z}ᶜ : Set B)

namespace Wires
variable {I B : Type} [LinearOrder I] [TopologicalSpace B] (W : Wires I B)

theorem on (i : I) (t : Span) : W.sgn i (W.line i t) = 0 := (W.zero i _).2 ⟨t, rfl⟩

/-- The sign is zero or the prescribed one on every curve of the family. -/
def Weak (F : Finset I) (e : I → SignType) (x : B) : Prop :=
  ∀ k ∈ F, W.sgn k x = 0 ∨ W.sgn k x = e k

private theorem trichotomy {s e : SignType} (he : e ≠ 0) : s = 0 ∨ s = e ∨ s = -e := by
  revert s e; decide

private theorem ne_neg {e : SignType} (he : e ≠ 0) : e ≠ -e := by
  revert e; decide

private theorem open_sign (k : I) {e : SignType} (he : e ≠ 0) : IsOpen {x | W.sgn k x = e} := by
  have : e = 1 ∨ e = -1 := by revert e; decide
  rcases this with rfl | rfl
  · exact W.opos k
  · exact W.oneg k

/-- A point strictly inside a cell can be moved to one of its walls, away from
any single point of the walls. -/
theorem escape {F : Finset I} {e : I → SignType} (he : ∀ k ∈ F, e k ≠ 0) {x : B}
    (hx : ∀ k ∈ F, W.sgn k x = e k) {m : I} (hm : m ∈ F) {z : B} (hz : W.sgn m z = 0) :
    ∃ k ∈ F, ∃ t, W.Weak F e (W.line k t) ∧ W.line k t ≠ z := by
  by_contra none
  push_neg at none
  let U : Set B := ⋂ k ∈ F, {y | W.sgn k y = e k}
  let V : Set B := ⋃ k ∈ F, {y | W.sgn k y = -e k}
  have oU : IsOpen U := isOpen_biInter_finset fun k hk => W.open_sign k (he k hk)
  have oV : IsOpen V := isOpen_biUnion fun k hk =>
    W.open_sign k (by have := he k hk; revert this; generalize e k = s; revert s; decide)
  have cover : ({z}ᶜ : Set B) ⊆ U ∪ V := by
    intro y hy
    by_contra out
    rw [Set.mem_union, not_or] at out
    have weak : W.Weak F e y := by
      intro k hk
      rcases trichotomy (s := W.sgn k y) (he k hk) with a | a | a
      · exact .inl a
      · exact .inr a
      · exact (out.2 (Set.mem_biUnion hk a)).elim
    have : ∃ k ∈ F, W.sgn k y ≠ e k := by
      by_contra all
      push_neg at all
      exact out.1 (Set.mem_iInter₂.2 all)
    obtain ⟨k, hk, ne⟩ := this
    obtain ⟨t, rfl⟩ := (W.zero k y).1 ((weak k hk).resolve_right ne)
    exact hy (none k hk t weak)
  have xU : x ∈ U := Set.mem_iInter₂.2 hx
  have xz : x ∈ ({z}ᶜ : Set B) := by
    rintro rfl
    exact he m hm ((hx m hm).symm.trans hz)
  obtain ⟨t, ht⟩ : ∃ t, W.line m t ≠ z := by
    by_contra all
    push_neg at all
    have h := W.inj m ((all ⟨1/2, by norm_num⟩).trans (all ⟨1/3, by norm_num⟩).symm)
    have := congrArg Subtype.val h
    norm_num at this
  have tV : W.line m t ∈ V := by
    refine (cover ht).resolve_left fun h => ?_
    exact he m hm ((Set.mem_iInter₂.1 h m hm).symm.trans (W.on m t))
  obtain ⟨y, -, yU, yV⟩ := W.conn z U V oU oV cover ⟨x, xz, xU⟩ ⟨_, ht, tV⟩
  obtain ⟨k, hk, a⟩ := Set.mem_iUnion₂.1 yV
  exact ne_neg (he k hk) ((Set.mem_iInter₂.1 yU k hk).symm.trans a)

/-- Every point of a closed cell either lies on a wall or can be moved to a
wall while avoiding a given point of a wall. -/
theorem wall {F : Finset I} {e : I → SignType} (he : ∀ k ∈ F, e k ≠ 0) {x : B}
    (hx : W.Weak F e x) {m : I} (hm : m ∈ F) {z : B} (hz : W.sgn m z = 0) :
    ∃ k ∈ F, ∃ t, W.Weak F e (W.line k t) ∧ (W.line k t = z → x = z) := by
  by_cases h : ∃ k ∈ F, W.sgn k x = 0
  · obtain ⟨k, hk, a⟩ := h
    obtain ⟨t, rfl⟩ := (W.zero k x).1 a
    exact ⟨k, hk, t, hx, id⟩
  · push_neg at h
    obtain ⟨k, hk, t, a, b⟩ := W.escape he (fun k hk => (hx k hk).resolve_left (h k hk)) hm hz
    exact ⟨k, hk, t, a, fun c => (b c).elim⟩

/-- Weakly above j and weakly below i. -/
def Left (i j : I) (x : B) : Prop := W.sgn i x ≤ 0 ∧ 0 ≤ W.sgn j x
def Right (i j : I) (x : B) : Prop := 0 ≤ W.sgn i x ∧ W.sgn j x ≤ 0

private theorem le_iff {s : SignType} : s ≤ 0 ↔ s = 0 ∨ s = -1 := by revert s; decide
private theorem ge_iff {s : SignType} : 0 ≤ s ↔ s = 0 ∨ s = 1 := by revert s; decide
private theorem le_not {s : SignType} : s ≤ 0 ↔ ¬s = 1 := by revert s; decide
private theorem ge_not {s : SignType} : 0 ≤ s ↔ ¬s = -1 := by revert s; decide

/-- Of two parallel curves, one of the two wedges is empty. -/
theorem parallel_wedge {i j : I} (ne : i ≠ j) (h : W.height i = W.height j) :
    (∀ x, ¬W.Left i j x) ∨ (∀ x, ¬W.Right i j x) := by
  have key (e : I → SignType) (hi : e i ≠ 0) (hj : e j ≠ 0) (x : B)
      (wi : W.sgn i x = 0 ∨ W.sgn i x = e i) (wj : W.sgn j x = 0 ∨ W.sgn j x = e j)
      (ni : ∀ t, W.sgn j (W.line i t) = -e j) (nj : ∀ t, W.sgn i (W.line j t) = -e i) : False := by
    let t₀ : Span := ⟨1/2, by norm_num⟩
    obtain ⟨k, hk, t, a, -⟩ := W.wall (F := {i, j}) (e := e) (x := x) (m := i)
      (z := W.line i t₀) (by simp [hi, hj]) (by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact wi
        · exact wj) (by simp) (W.on i t₀)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · have := a j (by simp)
      rw [ni t] at this
      revert this hj; generalize e j = s; revert s; decide
    · have := a i (by simp)
      rw [nj t] at this
      revert this hi; generalize e i = s; revert s; decide
  rcases W.par i j ne h with p | p
  · right
    rintro x ⟨a, b⟩
    refine key (fun k => if k = i then 1 else -1) (by simp) (by simp [ne.symm]) x ?_ ?_ ?_ ?_
    · simpa using ge_iff.1 a
    · simpa [ne.symm] using le_iff.1 b
    · intro t; simpa [ne.symm] using (p t).1
    · intro t; simpa using (p t).2
  · left
    rintro x ⟨a, b⟩
    refine key (fun k => if k = i then -1 else 1) (by simp) (by simp [ne.symm]) x ?_ ?_ ?_ ?_
    · simpa using le_iff.1 a
    · simpa [ne.symm] using ge_iff.1 b
    · intro t; simpa [ne.symm] using (p t).1
    · intro t; simpa using (p t).2

theorem low_zero {i j : I} (h : W.height i < W.height j) (t : Span) :
    W.sgn j (W.line i t) = 0 ↔ t = W.meet i j := by
  obtain ⟨a, b⟩ := W.low i j h t
  have tri : ∀ s : SignType, s = 0 ↔ ¬s = 1 ∧ ¬s = -1 := by decide
  rw [tri, a, b, not_lt, not_lt]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

theorem high_zero {i j : I} (h : W.height i < W.height j) (t : Span) :
    W.sgn i (W.line j t) = 0 ↔ t = W.meet j i := by
  obtain ⟨a, b⟩ := W.high i j h t
  have tri : ∀ s : SignType, s = 0 ↔ ¬s = 1 ∧ ¬s = -1 := by decide
  rw [tri, a, b, not_lt, not_lt]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

theorem common {i j : I} (h : W.height i < W.height j) :
    W.line i (W.meet i j) = W.line j (W.meet j i) := by
  obtain ⟨t, ht⟩ := (W.zero j _).1 ((W.low_zero h _).2 rfl)
  have := (W.high_zero h t).1 (by rw [ht]; exact W.on i _)
  rw [← ht, this]

section
variable {i j n : I} (hij : W.height i < W.height j) (hjn : W.height j < W.height n)
include hij hjn

private theorem on_wall_left {k : I} (hk : k = i ∨ k = j ∨ k = n) {t : Span}
    (a : W.sgn i (W.line k t) ≤ 0) (b : 0 ≤ W.sgn j (W.line k t))
    (c : W.sgn n (W.line k t) ≤ 0) :
    W.sgn n (W.line i (W.meet i j)) ≤ 0 ∧
      (W.sgn n (W.line i (W.meet i j)) = 0 → W.line k t = W.line i (W.meet i j)) := by
  have hin := hij.trans hjn
  rw [le_not] at a c
  rw [ge_not] at b
  rcases hk with rfl | rfl | rfl
  · rw [(W.low _ _ hij t).2, not_lt] at b
    rw [(W.low _ _ hin t).1, not_lt] at c
    rw [le_not, (W.low _ _ hin _).1, not_lt, W.low_zero hin]
    exact ⟨c.trans b, fun e => by rw [le_antisymm b (e ▸ c)]⟩
  · rw [(W.high _ _ hij t).1, not_lt] at a
    rw [(W.low _ _ hjn t).1, not_lt] at c
    rw [W.common hij, le_not, (W.low _ _ hjn _).1, not_lt, W.low_zero hjn]
    exact ⟨c.trans a, fun e => by rw [le_antisymm a (e ▸ c)]⟩
  · rw [(W.high _ _ hin t).1, not_lt] at a
    rw [(W.high _ _ hjn t).2, not_lt] at b
    have s : ¬W.sgn j (W.line k (W.meet k i)) = -1 := by
      rw [(W.high _ _ hjn _).2, not_lt]; exact b.trans a
    rw [← W.common hin, (W.low _ _ hij _).2, not_lt] at s
    rw [le_not, (W.low _ _ hin _).1, not_lt, W.low_zero hin]
    refine ⟨s, fun e => ?_⟩
    have z : W.sgn j (W.line k (W.meet k i)) = 0 := by
      rw [← W.common hin, ← e]; exact (W.low_zero hij _).2 rfl
    rw [W.high_zero hjn] at z
    rw [e, W.common hin, le_antisymm a (z ▸ b)]

private theorem on_wall_right {k : I} (hk : k = i ∨ k = j ∨ k = n) {t : Span}
    (a : 0 ≤ W.sgn i (W.line k t)) (b : W.sgn j (W.line k t) ≤ 0)
    (c : 0 ≤ W.sgn n (W.line k t)) :
    0 ≤ W.sgn n (W.line i (W.meet i j)) ∧
      (W.sgn n (W.line i (W.meet i j)) = 0 → W.line k t = W.line i (W.meet i j)) := by
  have hin := hij.trans hjn
  rw [ge_not] at a c
  rw [le_not] at b
  rcases hk with rfl | rfl | rfl
  · rw [(W.low _ _ hij t).1, not_lt] at b
    rw [(W.low _ _ hin t).2, not_lt] at c
    rw [ge_not, (W.low _ _ hin _).2, not_lt, W.low_zero hin]
    exact ⟨b.trans c, fun e => by rw [le_antisymm (e ▸ c) b]⟩
  · rw [(W.high _ _ hij t).2, not_lt] at a
    rw [(W.low _ _ hjn t).2, not_lt] at c
    rw [W.common hij, ge_not, (W.low _ _ hjn _).2, not_lt, W.low_zero hjn]
    exact ⟨a.trans c, fun e => by rw [le_antisymm (e ▸ c) a]⟩
  · rw [(W.high _ _ hin t).2, not_lt] at a
    rw [(W.high _ _ hjn t).1, not_lt] at b
    have s : ¬W.sgn j (W.line k (W.meet k i)) = 1 := by
      rw [(W.high _ _ hjn _).1, not_lt]; exact a.trans b
    rw [← W.common hin, (W.low _ _ hij _).1, not_lt] at s
    rw [ge_not, (W.low _ _ hin _).2, not_lt, W.low_zero hin]
    refine ⟨s, fun e => ?_⟩
    have z : W.sgn j (W.line k (W.meet k i)) = 0 := by
      rw [← W.common hin, ← e]; exact (W.low_zero hij _).2 rfl
    rw [W.high_zero hjn] at z
    rw [e, W.common hin, le_antisymm (z ▸ b) a]

private theorem three_left {c : B} (hc : W.Left i j c) (hn : W.sgn n c ≤ 0) :
    W.sgn n (W.line i (W.meet i j)) ≤ 0 ∧
      (W.sgn n (W.line i (W.meet i j)) = 0 → c = W.line i (W.meet i j)) := by
  have ij : i ≠ j := by rintro rfl; exact lt_irrefl _ hij
  have jn : j ≠ n := by rintro rfl; exact lt_irrefl _ hjn
  have ni : n ≠ i := by rintro rfl; exact lt_irrefl _ (hij.trans hjn)
  obtain ⟨k, hk, t, a, b⟩ := W.wall (F := {i, j, n}) (e := fun k => if k = j then 1 else -1)
    (x := c) (m := i) (z := W.line i (W.meet i j)) (by intro k _; dsimp only; split <;> decide) (by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl
      · simpa [ij] using le_iff.1 hc.1
      · simpa using ge_iff.1 hc.2
      · simpa [jn.symm] using le_iff.1 hn) (by simp) (W.on i _)
  have ai := a i (by simp)
  have aj := a j (by simp)
  have an := a n (by simp)
  simp only [ij, jn.symm, if_true, if_false] at ai aj an
  obtain ⟨p, q⟩ := W.on_wall_left hij hjn (by simpa using hk) (le_iff.2 ai) (ge_iff.2 aj)
    (le_iff.2 an)
  exact ⟨p, fun e => b (q e)⟩

private theorem three_right {c : B} (hc : W.Right i j c) (hn : 0 ≤ W.sgn n c) :
    0 ≤ W.sgn n (W.line i (W.meet i j)) ∧
      (W.sgn n (W.line i (W.meet i j)) = 0 → c = W.line i (W.meet i j)) := by
  have ij : i ≠ j := by rintro rfl; exact lt_irrefl _ hij
  have jn : j ≠ n := by rintro rfl; exact lt_irrefl _ hjn
  obtain ⟨k, hk, t, a, b⟩ := W.wall (F := {i, j, n}) (e := fun k => if k = j then -1 else 1)
    (x := c) (m := i) (z := W.line i (W.meet i j)) (by intro k _; dsimp only; split <;> decide) (by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl
      · simpa [ij] using ge_iff.1 hc.1
      · simpa using le_iff.1 hc.2
      · simpa [jn.symm] using ge_iff.1 hn) (by simp) (W.on i _)
  have ai := a i (by simp)
  have aj := a j (by simp)
  have an := a n (by simp)
  simp only [ij, jn.symm, if_true, if_false] at ai aj an
  obtain ⟨p, q⟩ := W.on_wall_right hij hjn (by simpa using hk) (ge_iff.2 ai) (le_iff.2 aj)
    (ge_iff.2 an)
  exact ⟨p, fun e => b (q e)⟩

end

/-- A higher curve never separates the right wedge from below the left wedge. -/
theorem three {i j n : I} (ij : i < j) (jn : j < n) {c b : B}
    (hc : W.Left i j c) (hb : W.Right i j b) : W.sgn n b ≤ W.sgn n c := by
  rcases (W.mono i j ij).eq_or_lt with h | hij
  · rcases W.parallel_wedge ij.ne h with p | p
    · exact (p c hc).elim
    · exact (p b hb).elim
  rcases (W.mono j n jn).eq_or_lt with h | hjn
  · rcases W.parallel_wedge jn.ne h with p | p
    · have : ¬0 ≤ W.sgn n b := fun q => p b ⟨hb.2, q⟩
      generalize W.sgn n b = s at this ⊢
      generalize W.sgn n c = r
      revert this r s; decide
    · have : ¬W.sgn n c ≤ 0 := fun q => p c ⟨hc.2, q⟩
      generalize W.sgn n b = s
      generalize W.sgn n c = r at this ⊢
      revert this r s; decide
  by_contra lt
  rw [not_le] at lt
  have dec : ∀ s r : SignType, s < r → s ≤ 0 ∧ 0 ≤ r := by decide
  obtain ⟨c0, b0⟩ := dec _ _ lt
  obtain ⟨p, p'⟩ := W.three_left hij hjn hc c0
  obtain ⟨q, q'⟩ := W.three_right hij hjn hb b0
  have o := le_antisymm p q
  rw [p' o, q' o] at lt
  exact lt_irrefl _ lt

/-- Position relative to one curve: 0 above it, 1 below it, and the
parameter on it. -/
def pos (i : I) (x : B) : ℝ :=
  open Classical in
  if h : ∃ t, W.line i t = x then (h.choose : ℝ) else if W.sgn i x = 1 then 0 else 1

theorem pos_on (i : I) (t : Span) : W.pos i (W.line i t) = t := by
  have h : ∃ s, W.line i s = W.line i t := ⟨t, rfl⟩
  rw [pos, dif_pos h, W.inj i h.choose_spec]

theorem pos_above {i : I} {x : B} (h : W.sgn i x = 1) : W.pos i x = 0 := by
  have n : ¬∃ t, W.line i t = x := fun e => by
    rw [(W.zero i x).2 e] at h; exact absurd h (by decide)
  rw [pos, dif_neg n, if_pos h]

theorem pos_below {i : I} {x : B} (h : W.sgn i x = -1) : W.pos i x = 1 := by
  have n : ¬∃ t, W.line i t = x := fun e => by
    rw [(W.zero i x).2 e] at h; exact absurd h (by decide)
  rw [pos, dif_neg n, if_neg (by rw [h]; decide)]

theorem pos_le {i : I} {x y : B} (h : W.sgn i y ≤ W.sgn i x)
    (z : ∀ s t, x = W.line i s → y = W.line i t → s ≤ t) : W.pos i x ≤ W.pos i y := by
  have tri : ∀ s : SignType, s = 0 ∨ s = 1 ∨ s = -1 := by decide
  rcases tri (W.sgn i x) with a | a | a <;> rcases tri (W.sgn i y) with b | b | b
  · obtain ⟨s, rfl⟩ := (W.zero i x).1 a
    obtain ⟨t, rfl⟩ := (W.zero i y).1 b
    rw [pos_on, pos_on]; exact z s t rfl rfl
  · rw [a, b] at h; exact absurd h (by decide)
  · obtain ⟨s, rfl⟩ := (W.zero i x).1 a
    rw [pos_on, W.pos_below b]; exact s.2.2.le
  · obtain ⟨t, rfl⟩ := (W.zero i y).1 b
    rw [pos_on, W.pos_above a]; exact t.2.1.le
  · rw [W.pos_above a, W.pos_above b]
  · rw [W.pos_above a, W.pos_below b]; exact zero_le_one
  · rw [a, b] at h; exact absurd h (by decide)
  · rw [a, b] at h; exact absurd h (by decide)
  · rw [W.pos_below a, W.pos_below b]

theorem pos_lt {i : I} {x y : B} (hx : 0 ≤ W.sgn i x) (hy : W.sgn i y ≤ 0)
    (z : ∀ s t, x = W.line i s → y = W.line i t → s < t) : W.pos i x < W.pos i y := by
  rcases ge_iff.1 hx with a | a <;> rcases le_iff.1 hy with b | b
  · obtain ⟨s, rfl⟩ := (W.zero i x).1 a
    obtain ⟨t, rfl⟩ := (W.zero i y).1 b
    rw [pos_on, pos_on]; exact z s t rfl rfl
  · obtain ⟨s, rfl⟩ := (W.zero i x).1 a
    rw [pos_on, W.pos_below b]; exact s.2.2
  · obtain ⟨t, rfl⟩ := (W.zero i y).1 b
    rw [pos_on, W.pos_above a]; exact t.2.1
  · rw [W.pos_above a, W.pos_below b]; exact zero_lt_one

/-- Along a curve of the pair, the left wedge comes first. -/
private theorem along {i n : I} (lt : i < n) {c b : B} (hc : W.sgn i c ≤ 0) (hb : 0 ≤ W.sgn i b)
    (s t : Span) (ec : c = W.line n s) (eb : b = W.line n t) : s ≤ t := by
  subst ec eb
  rcases (W.mono i n lt).eq_or_lt with h | h
  · rcases W.par i n lt.ne h with p | p
    · rw [(p t).2] at hb; exact absurd hb (by decide)
    · rw [(p s).2] at hc; exact absurd hc (by decide)
  · rw [le_not, (W.high _ _ h s).1, not_lt] at hc
    rw [ge_not, (W.high _ _ h t).2, not_lt] at hb
    exact hc.trans hb

/-- The key of a point, compared from the highest curve down. -/
def key (x : B) : Lex (Iᵒᵈ → ℝ) := toLex fun i => W.pos (OrderDual.ofDual i) x

private theorem key_lt [Finite I] {x y : B} (j : I) (lt : W.pos j x < W.pos j y)
    (le : ∀ n, j < n → W.pos n x ≤ W.pos n y) : W.key x < W.key y := by
  classical
  have := Fintype.ofFinite I
  let S := Finset.univ.filter fun n => W.pos n x ≠ W.pos n y
  have hj : j ∈ S := by simp [S, lt.ne]
  let m := S.max' ⟨j, hj⟩
  have hm : W.pos m x ≠ W.pos m y := (Finset.mem_filter.1 (S.max'_mem ⟨j, hj⟩)).2
  have jm : j ≤ m := S.le_max' j hj
  refine ⟨OrderDual.toDual m, fun n hn => ?_, ?_⟩
  · by_contra ne
    have : OrderDual.ofDual n ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, ne⟩
    exact absurd (S.le_max' _ this) (not_le.2 (OrderDual.toDual_lt.1 hn))
  · rcases jm.eq_or_lt with e | l
    · change W.pos m x < W.pos m y
      rw [← e]; exact lt
    · exact lt_of_le_of_ne (le m l) hm

/-- Left wedges come before right wedges. -/
theorem wedge_lt [Finite I] {i j : I} (ij : i < j) {c b : B} (ne : c ≠ b)
    (hc : W.Left i j c) (hb : W.Right i j b) : W.key c < W.key b := by
  refine W.key_lt j (W.pos_lt hc.2 hb.2 fun s t es et => ?_) fun n jn =>
    W.pos_le (W.three ij jn hc hb) (W.along (ij.trans jn) hc.1 hb.1)
  refine lt_of_le_of_ne (W.along ij hc.1 hb.1 s t es et) fun e => ne ?_
  rw [es, et, e]

/-- The key increases along every curve. -/
theorem line_lt [Finite I] (i : I) {s t : Span} (st : s < t) :
    W.key (W.line i s) < W.key (W.line i t) := by
  refine W.key_lt i (by rw [pos_on, pos_on]; exact st) fun n lt => ?_
  rcases (W.mono i n lt).eq_or_lt with h | h
  · refine W.pos_le ?_ ?_
    · rcases W.par i n lt.ne h with p | p
      · rw [(p s).1, (p t).1]
      · rw [(p s).1, (p t).1]
    · intro a b ea _
      have z : W.sgn n (W.line i s) = 0 := by rw [ea]; exact W.on n a
      rcases W.par i n lt.ne h with p | p <;> rw [(p s).1] at z <;> exact absurd z (by decide)
  · refine W.pos_le ?_ ?_
    · have tri : ∀ a b : SignType, (b = 1 → a = 1) → (a = -1 → b = -1) → b ≤ a := by decide
      apply tri
      · rw [(W.low _ _ h t).1, (W.low _ _ h s).1]; exact st.trans
      · rw [(W.low _ _ h s).2, (W.low _ _ h t).2]; exact fun q => q.trans st
    · intro a b ea eb
      have za : W.sgn n (W.line i s) = 0 := by rw [ea]; exact W.on n a
      have zb : W.sgn n (W.line i t) = 0 := by rw [eb]; exact W.on n b
      rw [W.low_zero h] at za zb
      exact absurd (za.trans zb.symm) st.ne

end Wires
end MRCN.Split.Pseudolinear
