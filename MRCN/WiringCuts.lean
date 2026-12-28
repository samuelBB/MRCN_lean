import MRCN.WiringLocal

/-!
# Cut vectors of a raw wiring diagram

Preparation for the proof of `Raw.recovers` in `WiringRecover`.

Distinct events exchange distinct pairs (`Diagram.pair_inj`), and a counting
argument shows every initially ordered pair is exchanged at some event
(`Diagram.exists_event`). A pair keeps its swapped order after its event
(`Diagram.later`), so two wires are in initial order at snapshot `s` exactly
until their event (`Diagram.snap_iff`, `Diagram.after_iff`). Every cell's cut
vector is a downset of some snapshot (`Diagram.cut_downset`), and the pair
exchanged at an event is adjacent right after it (`Diagram.lo_after`).
-/

set_option autoImplicit false
namespace MRCN.Arrangement.Sweep.Raw
open Finset

variable {n : ℕ}

/-- Distinct wires have distinct ranks. -/
theorem ne_val (σ : Fin n ≃ Fin n) {i j : Fin n} (h : i ≠ j) : (σ i).val ≠ (σ j).val :=
  fun e => h (σ.injective (Fin.ext e))

namespace Diagram
variable (D : Diagram n)

/-- Distinct events exchange distinct pairs. -/
theorem pair_inj {d e : Event n} (h : D.lo d = D.lo e) (h' : D.hi d = D.hi e) : d = e := by
  rcases lt_trichotomy d e with lt | eq | gt
  · have a := D.earlier lt
    have b := D.swapped d
    rw [h, h'] at b
    exact absurd a (lt_asymm b)
  · exact eq
  · have a := D.earlier gt
    have b := D.swapped e
    rw [← h, ← h'] at b
    exact absurd a (lt_asymm b)

/-- There are `n choose 2` initially ordered pairs. -/
theorem card_ordered :
    (univ.filter fun p : Fin n × Fin n => D.initial p.1 < D.initial p.2).card = n.choose 2 := by
  rw [← card_pairs]
  apply Finset.card_nbij' (fun p => (D.initial p.1, D.initial p.2))
    (fun p => (D.initial.symm p.1, D.initial.symm p.2))
  · intro p hp
    simpa [pairs] using hp
  · intro p hp
    simpa [pairs] using hp
  · intro p _
    simp
  · intro p _
    simp

/-- Every initially ordered pair is exchanged at some event. -/
theorem exists_event {i j : Fin n} (h : D.initial i < D.initial j) :
    ∃ e, D.lo e = i ∧ D.hi e = j := by
  let S := univ.filter fun p : Fin n × Fin n => D.initial p.1 < D.initial p.2
  have cS : S.card = n.choose 2 := D.card_ordered
  have inj : Function.Injective fun e : Event n => (D.lo e, D.hi e) := by
    intro d e h
    simp only [Prod.mk.injEq] at h
    exact D.pair_inj h.1 h.2
  have sub : univ.image (fun e : Event n => (D.lo e, D.hi e)) ⊆ S := by
    intro p hp
    simp only [mem_image, mem_univ, true_and] at hp
    obtain ⟨e, rfl⟩ := hp
    simpa [S] using D.start e
  have eq := eq_of_subset_of_card_le sub (by
    rw [cS, card_image_of_injective _ inj, card_univ, Fintype.card_fin])
  have mem : (i, j) ∈ univ.image (fun e : Event n => (D.lo e, D.hi e)) := by
    rw [eq]
    simpa [S] using h
  simp only [mem_image, mem_univ, true_and, Prod.mk.injEq] at mem
  exact mem

/-- The pair exchanged at event `e` is untouched by the later events. -/
theorem untouched_after (e : Event n) :
    touches (pair (D.before e) (D.letter e)) (D.after e) (D.word.drop (e.val + 1)) = 0 := by
  have mem : pair (D.before e) (D.letter e) ∈ pairs n := by
    simp only [pairs, mem_filter, mem_univ, true_and]
    exact pair_lt _ _
  have one := once D.reverses (D.length.trans card_pairs.symm).le _ mem
  have split : D.word = D.word.take e.val ++ D.word.drop e.val :=
    (List.take_append_drop _ _).symm
  rw [List.drop_eq_getElem_cons (D.idx_lt e)] at split
  rw [split, touches_append, touches_cons] at one
  have a : D.after e = step (run D.initial (D.word.take e.val)) (D.word[e.val]'(D.idx_lt e)) :=
    D.after_eq e
  rw [a]
  split_ifs at one with c
  · omega
  · exact absurd rfl c

/-- After its event, a pair stays in the swapped order. -/
theorem later {d e : Event n} (h : e < d) : D.after d (D.hi e) < D.after d (D.lo e) := by
  have a : Avoids (D.lo e) (D.hi e) (D.after e) (D.word.drop (e.val + 1)) :=
    avoids_of_touches _ _ (D.untouched_after e)
  have hd : d.val + 1 = (e.val + 1) + (d.val - e.val) := by
    rw [Fin.lt_def] at h
    omega
  have r : D.after d = run (D.after e) ((D.word.drop (e.val + 1)).take (d.val - e.val)) := by
    show run D.initial (D.word.take (d.val + 1)) =
      run (run D.initial (D.word.take (e.val + 1))) _
    rw [hd, List.take_add, run_append]
  have a' := avoids_append (l₂ := (D.word.drop (e.val + 1)).drop (d.val - e.val))
    (by rw [List.take_append_drop]; exact a)
  rw [r]
  exact (run_keep (avoids_comm a')).2 (D.swapped e)

/-- A pair is in initial order right after event `d` exactly when its own event is later. -/
theorem after_iff (d e : Event n) : D.after d (D.lo e) < D.after d (D.hi e) ↔ d < e := by
  refine ⟨fun h => ?_, D.earlier⟩
  by_contra c
  rcases (not_lt.1 c).lt_or_eq with lt | eq
  · exact lt_asymm h (D.later lt)
  · rw [eq] at h
    exact lt_asymm h (D.swapped d)

/-- Flip lemma: a pair is in initial order at snapshot `s` exactly until its event. -/
theorem snap_iff (e : Event n) {s : ℕ} (hs : s ≤ n.choose 2) :
    snap D s (D.lo e) < snap D s (D.hi e) ↔ s ≤ e.val := by
  rcases s with _ | d
  · rw [snap_zero]
    exact iff_of_true (D.start e) (Nat.zero_le _)
  · rw [show snap D (d + 1) = D.after ⟨d, by omega⟩ from rfl, D.after_iff, Fin.lt_def]
    exact Iff.rfl

theorem after_lt {e : Event n} {i j : Fin n} (hl : D.lo e = i) (hh : D.hi e = j) (d : Event n) :
    D.after d i < D.after d j ↔ d < e := by
  subst hl hh
  exact D.after_iff d e

theorem snap_lt {e : Event n} {i j : Fin n} (hl : D.lo e = i) (hh : D.hi e = j) {s : ℕ}
    (hs : s ≤ n.choose 2) : snap D s i < snap D s j ↔ s ≤ e.val := by
  subst hl hh
  exact D.snap_iff e hs

/-- Every cut vector is a downset of some snapshot. -/
theorem cut_downset (top : Fin n → Bool) (c : Cell n) : ∃ s ≤ n.choose 2, ∀ i j,
    below (D.wiring top) c i = true → snap D s j < snap D s i →
      below (D.wiring top) c j = true := by
  cases c with
  | inl k =>
    refine ⟨0, Nat.zero_le _, fun i j hi lt => ?_⟩
    change decide ((D.initial i).val < k.val) = true at hi
    change decide ((D.initial j).val < k.val) = true
    rw [snap_zero, Fin.lt_def] at lt
    have := of_decide_eq_true hi
    exact decide_eq_true (by omega)
  | inr e =>
    refine ⟨e.val + 1, e.isLt, fun i j hi lt => ?_⟩
    change decide (D.after e i ≤ D.after e (D.hi e)) = true at hi
    change decide (D.after e j ≤ D.after e (D.hi e)) = true
    change D.after e j < D.after e i at lt
    exact decide_eq_true (lt.le.trans (of_decide_eq_true hi))

/-- Right after its event, the lower wire sits directly above its partner. -/
theorem lo_after (e : Event n) : (D.after e (D.lo e)).val = (D.after e (D.hi e)).val + 1 := by
  have s := step_hit (D.hit e)
  have h := D.hit e
  unfold Hits at h
  rw [D.after_eq]
  omega

theorem adjacent {e : Event n} {i j : Fin n} (hl : D.lo e = i) (hh : D.hi e = j) :
    (D.after e i).val = (D.after e j).val + 1 := by
  subst hl hh
  exact D.lo_after e

/-- Cut vector of a cell: the wires below it. The marking does not matter (`below_wiring`). -/
def cut (c : Cell n) (i : Fin n) : Bool := below (D.wiring fun _ => true) c i

theorem below_wiring (top : Fin n → Bool) (c : Cell n) : below (D.wiring top) c = D.cut c := by
  cases c <;> rfl

theorem cut_inl (k : Fin (n + 1)) (i : Fin n) :
    D.cut (.inl k) i = decide ((D.initial i).val < k.val) := rfl

theorem cut_inr (e : Event n) (i : Fin n) :
    D.cut (.inr e) i = decide (D.after e i ≤ D.after e (D.hi e)) := rfl

/-- Some cell restricts to the pattern `a, b, c` on wires `x, y, z`. -/
def Occ (x y z : Fin n) (a b c : Bool) : Prop :=
  ∃ k : Cell n, D.cut k x = a ∧ D.cut k y = b ∧ D.cut k z = c

end Diagram

/-- Wires `x, y, z` in increasing initial order, with the events exchanging each pair. -/
structure Diagram.Triple (D : Diagram n) (x y z : Fin n) where
  xy : Event n
  xz : Event n
  yz : Event n
  lo_xy : D.lo xy = x
  hi_xy : D.hi xy = y
  lo_xz : D.lo xz = x
  hi_xz : D.hi xz = z
  lo_yz : D.lo yz = y
  hi_yz : D.hi yz = z

namespace Diagram
variable {D : Diagram n}

theorem nonempty_triple {x y z : Fin n} (h₁ : D.initial x < D.initial y)
    (h₂ : D.initial y < D.initial z) : Nonempty (D.Triple x y z) := by
  obtain ⟨a, a1, a2⟩ := D.exists_event h₁
  obtain ⟨b, b1, b2⟩ := D.exists_event (h₁.trans h₂)
  obtain ⟨c, c1, c2⟩ := D.exists_event h₂
  exact ⟨⟨a, b, c, a1, a2, b1, b2, c1, c2⟩⟩

/-- A cell whose cut vector has the pattern `a, b, c` on `x, y, z` is a downset of a
snapshot: whichever wire of a `true` entry lies above one of a `false` entry is impossible. -/
theorem occ_downset {x y z : Fin n} {a b c : Bool} (h : D.Occ x y z a b c) : ∃ s ≤ n.choose 2,
    (b = true → a = false → snap D s y < snap D s x) ∧
    (b = true → c = false → snap D s y < snap D s z) ∧
    (a = true → b = false → snap D s x < snap D s y) ∧
    (c = true → b = false → snap D s z < snap D s y) := by
  obtain ⟨k, hx, hy, hz⟩ := h
  obtain ⟨s, hs, down⟩ := D.cut_downset (fun _ => true) k
  have key : ∀ i j, D.cut k i = true → D.cut k j = false → snap D s i < snap D s j := by
    intro i j hi hj
    by_contra c
    have ne : i ≠ j := fun e => by rw [e, hj] at hi; cases hi
    have lt : snap D s j < snap D s i :=
      lt_of_le_of_ne (not_lt.1 c) (fun e => ne ((snap D s).injective e).symm)
    have := down i j hi lt
    change D.cut k j = true at this
    rw [hj] at this
    cases this
  refine ⟨s, hs, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · exact key y x (hy.trans h1) (hx.trans h2)
  · exact key y z (hy.trans h1) (hz.trans h2)
  · exact key x y (hx.trans h1) (hy.trans h2)
  · exact key z y (hz.trans h1) (hy.trans h2)

namespace Triple
variable {x y z : Fin n} (T : D.Triple x y z)
include T

theorem rxy : (D.initial x).val < (D.initial y).val := by
  have := D.start T.xy
  rw [T.lo_xy, T.hi_xy] at this
  exact this

theorem ryz : (D.initial y).val < (D.initial z).val := by
  have := D.start T.yz
  rw [T.lo_yz, T.hi_yz] at this
  exact this

theorem x_ne_y : x ≠ y := fun h => by
  have := T.rxy
  rw [h] at this
  omega

theorem y_ne_z : y ≠ z := fun h => by
  have := T.ryz
  rw [h] at this
  omega

theorem x_ne_z : x ≠ z := fun h => by
  have := T.rxy
  have := T.ryz
  rw [h] at *
  omega

/-- (T0–T4) Six patterns occur on every triple. -/
theorem occ_fixed : D.Occ x y z false false false ∧ D.Occ x y z true true true ∧
    D.Occ x y z true false false ∧ D.Occ x y z true true false ∧
    D.Occ x y z false false true ∧ D.Occ x y z false true true := by
  have r1 := T.rxy
  have r2 := T.ryz
  have bz := (D.initial z).isLt
  refine ⟨⟨.inl 0, ?_⟩, ⟨.inl (Fin.last n), ?_⟩, ⟨.inl ⟨(D.initial x).val + 1, by omega⟩, ?_⟩,
    ⟨.inl ⟨(D.initial y).val + 1, by omega⟩, ?_⟩, ?_, ?_⟩
  · simp only [cut_inl, Fin.val_zero, decide_eq_false_iff_not]
    omega
  · simp only [cut_inl, Fin.val_last, decide_eq_true_eq]
    omega
  · simp only [cut_inl, decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  · simp only [cut_inl, decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  · -- (T3) the event cell of the later of `xz`, `yz`
    rcases le_total T.xz T.yz with h | h
    · refine ⟨.inr T.yz, ?_⟩
      have a1 := D.after_lt T.lo_xz T.hi_xz T.yz
      have n1 := ne_val (D.after T.yz) T.x_ne_z
      have n2 := ne_val (D.after T.yz) T.y_ne_z
      have a2 := D.after_lt T.lo_yz T.hi_yz T.yz
      simp only [cut_inr, T.hi_yz, decide_eq_true_eq, decide_eq_false_iff_not, Fin.le_def,
        Fin.lt_def] at a1 a2 h ⊢
      omega
    · refine ⟨.inr T.xz, ?_⟩
      have a1 := D.after_lt T.lo_xz T.hi_xz T.xz
      have n1 := ne_val (D.after T.xz) T.x_ne_z
      have n2 := ne_val (D.after T.xz) T.y_ne_z
      have a2 := D.after_lt T.lo_yz T.hi_yz T.xz
      simp only [cut_inr, T.hi_xz, decide_eq_true_eq, decide_eq_false_iff_not, Fin.le_def,
        Fin.lt_def] at a1 a2 h ⊢
      omega
  · -- (T4) the event cell of the later of `xy`, `xz`
    rcases le_total T.xy T.xz with h | h
    · refine ⟨.inr T.xz, ?_⟩
      have ad := D.adjacent T.lo_xz T.hi_xz
      have a1 := D.after_lt T.lo_xy T.hi_xy T.xz
      have n1 := ne_val (D.after T.xz) T.x_ne_y
      simp only [cut_inr, T.hi_xz, decide_eq_true_eq, decide_eq_false_iff_not, Fin.le_def,
        Fin.lt_def] at a1 h ⊢
      omega
    · refine ⟨.inr T.xy, ?_⟩
      have ad := D.adjacent T.lo_xy T.hi_xy
      have a1 := D.after_lt T.lo_xz T.hi_xz T.xy
      have n1 := ne_val (D.after T.xy) T.x_ne_z
      simp only [cut_inr, T.hi_xy, decide_eq_true_eq, decide_eq_false_iff_not, Fin.le_def,
        Fin.lt_def] at a1 h ⊢
      omega

/-- (T5) Only `y` below the cell: exactly when `xy` crosses before `yz`. -/
theorem occ_mid : D.Occ x y z false true false ↔ T.xy < T.yz := by
  constructor
  · intro h
    obtain ⟨s, hs, c1, c2, -, -⟩ := occ_downset h
    have l1 := c1 rfl rfl
    have l2 := c2 rfl rfl
    have i1 := D.snap_lt T.lo_xy T.hi_xy hs
    have i2 := D.snap_lt T.lo_yz T.hi_yz hs
    simp only [Fin.lt_def] at l1 l2 i1 i2 ⊢
    omega
  · intro h
    refine ⟨.inr T.xy, ?_⟩
    have ad := D.adjacent T.lo_xy T.hi_xy
    have a1 := D.after_lt T.lo_yz T.hi_yz T.xy
    simp only [cut_inr, T.hi_xy, decide_eq_true_eq, decide_eq_false_iff_not, Fin.le_def,
      Fin.lt_def] at a1 h ⊢
    omega

/-- (T6) Only `y` above the cell: exactly when `yz` crosses before `xy`. -/
theorem occ_ends : D.Occ x y z true false true ↔ T.yz < T.xy := by
  constructor
  · intro h
    obtain ⟨s, hs, -, -, c3, c4⟩ := occ_downset h
    have l1 := c3 rfl rfl
    have l2 := c4 rfl rfl
    have i1 := D.snap_lt T.lo_xy T.hi_xy hs
    have i2 := D.snap_lt T.lo_yz T.hi_yz hs
    simp only [Fin.lt_def] at l1 l2 i1 i2 ⊢
    omega
  · intro h
    refine ⟨.inr T.yz, ?_⟩
    have ad := D.adjacent T.lo_yz T.hi_yz
    have a1 := D.after_lt T.lo_xy T.hi_xy T.yz
    simp only [cut_inr, T.hi_yz, decide_eq_true_eq, decide_eq_false_iff_not, Fin.le_def,
      Fin.lt_def] at a1 h ⊢
    omega

/-- (T7) The outer pair `xz` crosses between the other two. -/
theorem middle : (T.xy < T.xz ∧ T.xz < T.yz) ∨ (T.yz < T.xz ∧ T.xz < T.xy) := by
  have d1 : T.xy ≠ T.xz := fun h => T.y_ne_z (T.hi_xy.symm.trans ((congrArg D.hi h).trans T.hi_xz))
  have d2 : T.xy ≠ T.yz := fun h => T.x_ne_y (T.lo_xy.symm.trans ((congrArg D.lo h).trans T.lo_yz))
  have d3 : T.xz ≠ T.yz := fun h => T.x_ne_y (T.lo_xz.symm.trans ((congrArg D.lo h).trans T.lo_yz))
  have hs : T.xz.val ≤ n.choose 2 := T.xz.isLt.le
  have i1 := D.snap_lt T.lo_xy T.hi_xy hs
  have i2 := D.snap_lt T.lo_yz T.hi_yz hs
  have i3 := D.snap_lt T.lo_xz T.hi_xz hs
  have h := D.hit T.xz
  unfold Hits at h
  rw [T.lo_xz, T.hi_xz, ← snap_before] at h
  have n1 := ne_val (snap D T.xz.val) T.x_ne_y
  have n2 := ne_val (snap D T.xz.val) T.y_ne_z
  rw [Ne, Fin.ext_iff] at d1 d2 d3
  simp only [Fin.lt_def] at i1 i2 i3 ⊢
  omega

end Triple

/-! ### C6 · The cut set fixes the initial order up to reversal -/

/-- Two diagrams have the same set of cut vectors. -/
def SameCuts (D E : Diagram n) : Prop :=
  ∀ v : Fin n → Bool, (∃ c, D.cut c = v) ↔ (∃ c, E.cut c = v)

theorem SameCuts.symm {D E : Diagram n} (h : D.SameCuts E) : E.SameCuts D := fun v => (h v).symm

theorem SameCuts.occ {D E : Diagram n} (h : D.SameCuts E) {x y z : Fin n} {a b c : Bool}
    (o : D.Occ x y z a b c) : E.Occ x y z a b c := by
  obtain ⟨k, hx, hy, hz⟩ := o
  obtain ⟨k', e⟩ := (h (D.cut k)).1 ⟨k, rfl⟩
  exact ⟨k', by rw [e]; exact hx, by rw [e]; exact hy, by rw [e]; exact hz⟩

/-- `y` lies initially between `x` and `z` exactly when not both `{y}` and `{x, z}` occur. -/
theorem btw_iff (D : Diagram n) {x y z : Fin n} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    ((D.initial x).val < (D.initial y).val ∧ (D.initial y).val < (D.initial z).val ∨
      (D.initial z).val < (D.initial y).val ∧ (D.initial y).val < (D.initial x).val) ↔
    ¬(D.Occ x y z false true false ∧ D.Occ x y z true false true) := by
  have n1 := ne_val D.initial hxy
  have n2 := ne_val D.initial hyz
  have n3 := ne_val D.initial hxz
  rcases Nat.lt_or_gt_of_ne n1 with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne n2 with h2 | h2 <;>
    rcases Nat.lt_or_gt_of_ne n3 with h3 | h3
  · obtain ⟨T⟩ := D.nonempty_triple (x := x) (y := y) (z := z) h1 h2
    refine iff_of_true (by omega) ?_
    rintro ⟨A, B⟩
    exact lt_asymm (T.occ_mid.1 A) (T.occ_ends.1 B)
  · exact absurd h3 (by omega)
  · obtain ⟨T⟩ := D.nonempty_triple (x := x) (y := z) (z := y) h3 h2
    refine iff_of_false (by omega) (not_not.2 ⟨?_, ?_⟩)
    · obtain ⟨k, k1, k2, k3⟩ := T.occ_fixed.2.2.2.2.1
      exact ⟨k, k1, k3, k2⟩
    · obtain ⟨k, k1, k2, k3⟩ := T.occ_fixed.2.2.2.1
      exact ⟨k, k1, k3, k2⟩
  · obtain ⟨T⟩ := D.nonempty_triple (x := z) (y := x) (z := y) h3 h1
    refine iff_of_false (by omega) (not_not.2 ⟨?_, ?_⟩)
    · obtain ⟨k, k1, k2, k3⟩ := T.occ_fixed.2.2.2.2.1
      exact ⟨k, k2, k3, k1⟩
    · obtain ⟨k, k1, k2, k3⟩ := T.occ_fixed.2.2.2.1
      exact ⟨k, k2, k3, k1⟩
  · obtain ⟨T⟩ := D.nonempty_triple (x := y) (y := x) (z := z) h1 h3
    refine iff_of_false (by omega) (not_not.2 ⟨?_, ?_⟩)
    · obtain ⟨k, k1, k2, k3⟩ := T.occ_fixed.2.2.1
      exact ⟨k, k2, k1, k3⟩
    · obtain ⟨k, k1, k2, k3⟩ := T.occ_fixed.2.2.2.2.2
      exact ⟨k, k2, k1, k3⟩
  · obtain ⟨T⟩ := D.nonempty_triple (x := y) (y := z) (z := x) h2 h3
    refine iff_of_false (by omega) (not_not.2 ⟨?_, ?_⟩)
    · obtain ⟨k, k1, k2, k3⟩ := T.occ_fixed.2.2.1
      exact ⟨k, k3, k1, k2⟩
    · obtain ⟨k, k1, k2, k3⟩ := T.occ_fixed.2.2.2.2.2
      exact ⟨k, k3, k1, k2⟩
  · exact absurd h3 (by omega)
  · obtain ⟨T⟩ := D.nonempty_triple (x := z) (y := y) (z := x) h2 h1
    refine iff_of_true (by omega) ?_
    rintro ⟨⟨k, k1, k2, k3⟩, ⟨l, l1, l2, l3⟩⟩
    exact lt_asymm (T.occ_mid.1 ⟨k, k3, k2, k1⟩) (T.occ_ends.1 ⟨l, l3, l2, l1⟩)

end Diagram

/-- Two injective rankings with the same betweenness agree or are reverse. -/
theorem order_dichotomy {α : Type*} (r s : α → ℕ) (hr : Function.Injective r)
    (hs : Function.Injective s)
    (btw : ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      ((r x < r y ∧ r y < r z ∨ r z < r y ∧ r y < r x) ↔
        (s x < s y ∧ s y < s z ∨ s z < s y ∧ s y < s x))) :
    (∀ i j, s i < s j ↔ r i < r j) ∨ (∀ i j, s i < s j ↔ r j < r i) := by
  let A : α → α → Prop := fun i j => (s i < s j ↔ r i < r j)
  have tri : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → (A x y ↔ A x z) ∧ (A x y ↔ A y z) := by
    intro x y z hxy hyz hxz
    have b1 := btw x y z hxy hyz hxz
    have b2 := btw y x z hxy.symm hxz hyz
    have b3 := btw x z y hxz hyz.symm hxy
    have := hr.ne hxy
    have := hr.ne hyz
    have := hr.ne hxz
    have := hs.ne hxy
    have := hs.ne hyz
    have := hs.ne hxz
    simp only [A]
    omega
  have sym : ∀ i j, i ≠ j → (A i j ↔ A j i) := by
    intro i j h
    have := hr.ne h
    have := hs.ne h
    simp only [A]
    omega
  have congr : ∀ p q i j, p ≠ q → i ≠ j → (A p q ↔ A i j) := by
    intro p q i j hpq hij
    by_cases hip : i = p
    · subst hip
      by_cases hjq : j = q
      · subst hjq
        rfl
      · exact (tri i q j hpq (Ne.symm hjq) hij).1
    · by_cases hiq : i = q
      · subst hiq
        by_cases hjp : j = p
        · subst hjp
          exact sym _ _ hpq
        · exact (tri p i j hpq hij (Ne.symm hjp)).2
      · by_cases hjp : j = p
        · subst hjp
          exact (tri i j q hij hpq hiq).2.symm
        · by_cases hjq : j = q
          · subst hjq
            exact (tri p i j (Ne.symm hip) hij hpq).1.symm.trans (tri p i j (Ne.symm hip) hij hpq).2
          · exact (tri p q i hpq (Ne.symm hiq) (Ne.symm hip)).1.trans
              (tri p i j (Ne.symm hip) hij (Ne.symm hjp)).2
  by_cases h : ∀ i j, i ≠ j → A i j
  · left
    intro i j
    by_cases e : i = j
    · subst e
      exact iff_of_false (lt_irrefl _) (lt_irrefl _)
    · exact h i j e
  · right
    push_neg at h
    obtain ⟨p, q, hpq, hA⟩ := h
    intro i j
    by_cases e : i = j
    · subst e
      exact iff_of_false (lt_irrefl _) (lt_irrefl _)
    · have := (congr p q i j hpq e).not.1 hA
      have := hr.ne e
      have := hs.ne e
      omega

namespace Diagram

/-- (C6) Equal cut sets give equal or reversed initial orders. -/
theorem initial_dichotomy {D E : Diagram n} (h : D.SameCuts E) :
    (∀ i j, E.initial i < E.initial j ↔ D.initial i < D.initial j) ∨
    (∀ i j, E.initial i < E.initial j ↔ D.initial j < D.initial i) :=
  order_dichotomy (fun i => (D.initial i).val) (fun i => (E.initial i).val)
    (Fin.val_injective.comp D.initial.injective) (Fin.val_injective.comp E.initial.injective)
    fun _ _ _ hxy hyz hxz => (D.btw_iff hxy hyz hxz).trans
      ((not_congr (and_congr ⟨h.occ, h.symm.occ⟩ ⟨h.occ, h.symm.occ⟩)).trans
        (E.btw_iff hxy hyz hxz).symm)

/-! ### C7 · Same cuts and initial order give the same local sequences -/

/-- Event `e` exchanges `a` with `b`. -/
def Meets (D : Diagram n) (e : Event n) (a b : Fin n) : Prop := pick a (D.lo e, D.hi e) = some b

theorem lo_ne_hi (D : Diagram n) (e : Event n) : D.lo e ≠ D.hi e := fun h => by
  have := D.start e
  rw [h] at this
  exact lt_irrefl _ this

theorem meets_iff (D : Diagram n) {e : Event n} {a b : Fin n} :
    D.Meets e a b ↔ (D.lo e = a ∧ D.hi e = b) ∨ (D.lo e = b ∧ D.hi e = a) := by
  have ne := D.lo_ne_hi e
  unfold Meets pick
  by_cases h1 : D.lo e = a
  · subst h1
    simp [Ne.symm ne]
  · by_cases h2 : D.hi e = a
    · subst h2
      simp [ne]
    · simp [h1, h2]

theorem meets_unique (D : Diagram n) {e e' : Event n} {a b : Fin n} (h : D.Meets e a b)
    (h' : D.Meets e' a b) : e = e' := by
  rw [meets_iff] at h h'
  have s := D.start e
  have s' := D.start e'
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
  · exact D.pair_inj (h1.trans h1'.symm) (h2.trans h2'.symm)
  · rw [h1, h2] at s
    rw [h1', h2'] at s'
    exact absurd s (lt_asymm s')
  · rw [h1, h2] at s
    rw [h1', h2'] at s'
    exact absurd s (lt_asymm s')
  · exact D.pair_inj (h1.trans h1'.symm) (h2.trans h2'.symm)

theorem meets_ne (D : Diagram n) {e : Event n} {a b : Fin n} (h : D.Meets e a b) : a ≠ b := by
  have ne := D.lo_ne_hi e
  rcases D.meets_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2]
    exact ne
  · rw [← h1, ← h2]
    exact Ne.symm ne

theorem exists_meets (D : Diagram n) {a b : Fin n} (h : a ≠ b) : ∃ e, D.Meets e a b := by
  rcases lt_or_gt_of_ne (D.initial.injective.ne h) with lt | lt
  · obtain ⟨e, h1, h2⟩ := D.exists_event lt
    exact ⟨e, D.meets_iff.2 (Or.inl ⟨h1, h2⟩)⟩
  · obtain ⟨e, h1, h2⟩ := D.exists_event lt
    exact ⟨e, D.meets_iff.2 (Or.inr ⟨h1, h2⟩)⟩

/-- In wire `a`'s local sequence, `b` comes before `c`. -/
def Prec (D : Diagram n) (a b c : Fin n) : Prop :=
  ∃ e e', e < e' ∧ D.Meets e a b ∧ D.Meets e' a c

theorem prec_iff (D : Diagram n) {a b c : Fin n} {t t' : Event n} (ht : D.Meets t a b)
    (ht' : D.Meets t' a c) : D.Prec a b c ↔ t < t' := by
  constructor
  · rintro ⟨e, e', lt, h, h'⟩
    rw [D.meets_unique ht h, D.meets_unique ht' h']
    exact lt
  · intro lt
    exact ⟨t, t', lt, ht, ht'⟩

theorem prec_irrefl (D : Diagram n) {a b : Fin n} : ¬D.Prec a b b := fun ⟨_, _, lt, h, h'⟩ =>
  (ne_of_lt lt) (D.meets_unique h h')

namespace Triple
variable {D : Diagram n} {x y z : Fin n} (T : D.Triple x y z)

theorem m_xy : D.Meets T.xy x y := D.meets_iff.2 (Or.inl ⟨T.lo_xy, T.hi_xy⟩)
theorem m_yx : D.Meets T.xy y x := D.meets_iff.2 (Or.inr ⟨T.lo_xy, T.hi_xy⟩)
theorem m_xz : D.Meets T.xz x z := D.meets_iff.2 (Or.inl ⟨T.lo_xz, T.hi_xz⟩)
theorem m_zx : D.Meets T.xz z x := D.meets_iff.2 (Or.inr ⟨T.lo_xz, T.hi_xz⟩)
theorem m_yz : D.Meets T.yz y z := D.meets_iff.2 (Or.inl ⟨T.lo_yz, T.hi_yz⟩)
theorem m_zy : D.Meets T.yz z y := D.meets_iff.2 (Or.inr ⟨T.lo_yz, T.hi_yz⟩)

end Triple

/-- The three crossings of a triple occur in the same order in two diagrams with the
same cuts. -/
theorem Triple.agree {D E : Diagram n} {x y z : Fin n} (TD : D.Triple x y z)
    (TE : E.Triple x y z) (h : D.SameCuts E) :
    (TD.xy < TD.xz ∧ TD.xz < TD.yz ∧ TE.xy < TE.xz ∧ TE.xz < TE.yz) ∨
    (TD.yz < TD.xz ∧ TD.xz < TD.xy ∧ TE.yz < TE.xz ∧ TE.xz < TE.xy) := by
  rcases TD.middle with ⟨a1, a2⟩ | ⟨a1, a2⟩
  · have := TE.occ_mid.1 (h.occ (TD.occ_mid.2 (a1.trans a2)))
    rcases TE.middle with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact Or.inl ⟨a1, a2, b1, b2⟩
    · exact absurd this (lt_asymm (b1.trans b2))
  · have := TE.occ_ends.1 (h.occ (TD.occ_ends.2 (a1.trans a2)))
    rcases TE.middle with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact absurd this (lt_asymm (b1.trans b2))
    · exact Or.inr ⟨a1, a2, b1, b2⟩

theorem Triple.prec {D E : Diagram n} {x y z : Fin n} (TD : D.Triple x y z)
    (TE : E.Triple x y z) (h : D.SameCuts E) :
    (D.Prec x y z ↔ E.Prec x y z) ∧ (D.Prec x z y ↔ E.Prec x z y) ∧
    (D.Prec y x z ↔ E.Prec y x z) ∧ (D.Prec y z x ↔ E.Prec y z x) ∧
    (D.Prec z x y ↔ E.Prec z x y) ∧ (D.Prec z y x ↔ E.Prec z y x) := by
  have ag := TD.agree TE h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [D.prec_iff TD.m_xy TD.m_xz, E.prec_iff TE.m_xy TE.m_xz]
    simp only [Fin.lt_def] at ag ⊢
    omega
  · rw [D.prec_iff TD.m_xz TD.m_xy, E.prec_iff TE.m_xz TE.m_xy]
    simp only [Fin.lt_def] at ag ⊢
    omega
  · rw [D.prec_iff TD.m_yx TD.m_yz, E.prec_iff TE.m_yx TE.m_yz]
    simp only [Fin.lt_def] at ag ⊢
    omega
  · rw [D.prec_iff TD.m_yz TD.m_yx, E.prec_iff TE.m_yz TE.m_yx]
    simp only [Fin.lt_def] at ag ⊢
    omega
  · rw [D.prec_iff TD.m_zx TD.m_zy, E.prec_iff TE.m_zx TE.m_zy]
    simp only [Fin.lt_def] at ag ⊢
    omega
  · rw [D.prec_iff TD.m_zy TD.m_zx, E.prec_iff TE.m_zy TE.m_zx]
    simp only [Fin.lt_def] at ag ⊢
    omega

/-- Local-sequence order agrees in two diagrams with the same cuts and initial order. -/
theorem prec_transfer {D E : Diagram n} (h : D.SameCuts E) (hi : D.initial = E.initial)
    {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : D.Prec a b c ↔ E.Prec a b c := by
  have n1 := ne_val D.initial hab
  have n2 := ne_val D.initial hbc
  have n3 := ne_val D.initial hac
  have tri : ∀ {x y z : Fin n}, (D.initial x).val < (D.initial y).val →
      (D.initial y).val < (D.initial z).val →
      (D.Prec x y z ↔ E.Prec x y z) ∧ (D.Prec x z y ↔ E.Prec x z y) ∧
      (D.Prec y x z ↔ E.Prec y x z) ∧ (D.Prec y z x ↔ E.Prec y z x) ∧
      (D.Prec z x y ↔ E.Prec z x y) ∧ (D.Prec z y x ↔ E.Prec z y x) := by
    intro x y z h1 h2
    obtain ⟨TD⟩ := D.nonempty_triple (x := x) (y := y) (z := z) h1 h2
    obtain ⟨TE⟩ := E.nonempty_triple (x := x) (y := y) (z := z)
      (by rw [← hi]; exact h1) (by rw [← hi]; exact h2)
    exact TD.prec TE h
  rcases Nat.lt_or_gt_of_ne n1 with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne n2 with h2 | h2 <;>
    rcases Nat.lt_or_gt_of_ne n3 with h3 | h3
  · exact (tri h1 h2).1
  · exact absurd h3 (by omega)
  · exact (tri h3 h2).2.1
  · exact (tri h3 h1).2.2.2.1
  · exact (tri h1 h3).2.2.1
  · exact (tri h2 h3).2.2.2.2.1
  · exact absurd h3 (by omega)
  · exact (tri h2 h1).2.2.2.2.2

end Diagram

theorem cr_length :
    ∀ (σ : Fin n ≃ Fin n) (ks : List (Pos n)), (cr σ ks).length = ks.length
  | _, [] => rfl
  | σ, k :: ks => by simp only [cr, List.length_cons, cr_length (step σ k) ks]

theorem cr_getElem :
    ∀ (σ : Fin n ≃ Fin n) (ks : List (Pos n)) (m : ℕ) (h : m < ks.length),
      (cr σ ks)[m]'(by rw [cr_length]; exact h) =
        ((run σ (ks.take m)).symm (ks[m]).lo, (run σ (ks.take m)).symm (ks[m]).hi)
  | _, [], _, h => absurd h (Nat.not_lt_zero _)
  | _, _ :: _, 0, _ => rfl
  | σ, k :: ks, m + 1, h => by
    simp only [cr, List.getElem_cons_succ, List.take_succ_cons, run_cons]
    exact cr_getElem (step σ k) ks m _

namespace Diagram

/-- The exchanged pairs of a raw diagram's word, event by event. -/
theorem cr_word (D : Diagram n) :
    cr D.initial D.word = (List.finRange (n.choose 2)).map fun e => (D.lo e, D.hi e) := by
  apply List.ext_getElem
  · rw [cr_length, List.length_map, List.length_finRange, D.length]
  · intro m h1 _
    rw [cr_getElem _ _ m (by rw [cr_length] at h1; exact h1), List.getElem_map,
      List.getElem_finRange]
    rfl

theorem loc_eq_filterMap (D : Diagram n) (a : Fin n) :
    loc D.initial D.word a =
      (List.finRange (n.choose 2)).filterMap fun e => pick a (D.lo e, D.hi e) := by
  rw [loc, D.cr_word, List.filterMap_map]
  rfl

/-- (C7) Equal cut sets and equal initial orders give equal local sequences. -/
theorem loc_eq {D E : Diagram n} (h : D.SameCuts E) (hi : D.initial = E.initial) (a : Fin n) :
    loc D.initial D.word a = loc E.initial E.word a := by
  rw [D.loc_eq_filterMap, E.loc_eq_filterMap]
  have sorted : ∀ F : Diagram n, List.Pairwise (F.Prec a)
      ((List.finRange (n.choose 2)).filterMap fun e => pick a (F.lo e, F.hi e)) := by
    intro F
    rw [List.pairwise_filterMap]
    exact (List.pairwise_lt_finRange _).imp fun lt b hb c hc => ⟨_, _, lt, hb, hc⟩
  have mem : ∀ (F : Diagram n) (b : Fin n),
      b ∈ (List.finRange (n.choose 2)).filterMap (fun e => pick a (F.lo e, F.hi e)) ↔ a ≠ b := by
    intro F b
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨e, -, he⟩
      exact F.meets_ne (e := e) he
    · intro hab
      obtain ⟨e, he⟩ := F.exists_meets hab
      exact ⟨e, List.mem_finRange e, he⟩
  haveI : IsIrrefl (Fin n) (D.Prec a) := ⟨fun _ => D.prec_irrefl⟩
  haveI : IsAntisymm (Fin n) (D.Prec a) := ⟨fun _ _ ⟨_, _, l1, m1, m2⟩ ⟨_, _, l2, m3, m4⟩ => by
    rw [D.meets_unique m1 m4, D.meets_unique m2 m3] at l1
    exact absurd l2 (lt_asymm l1)⟩
  refine List.Sorted.eq_of_mem_iff (sorted D) ?_ fun b => (mem D b).trans (mem E b).symm
  refine (sorted E).imp_of_mem fun {b c} hb hc p => ?_
  have hab := (mem E b).1 hb
  have hac := (mem E c).1 hc
  have hbc : b ≠ c := fun e => by
    subst e
    exact E.prec_irrefl p
  exact (prec_transfer h hi hab hbc hac).2 p

end Diagram
end MRCN.Arrangement.Sweep.Raw
