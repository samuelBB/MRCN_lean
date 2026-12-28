import MRCN.IncidenceReduction
import MRCN.BoundedRead

/-! # The bounded specification as a list of signs (C.2)

The rows of `Compute.table` are numbered in order, so they form a new input
of the same kind. It has at most twelve signs on each line and at most nine
signs at each witness, and it is realizable exactly when the original input
is. In every realization the original witnesses keep their numbers, and each
original line is the join of two output witnesses. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Incidence.Compute
open Bounded
open scoped Classical

/-- Number the rows from k on. -/
def rowSigns : ℕ → List (List Sign) → List (ℕ × ℕ × Bool)
  | _, [] => []
  | k, r :: rs => (r.map fun s => (k, s.1, s.2)) ++ rowSigns (k+1) rs

/-- The bounded specification. -/
def boundedInput (D : Input) : Input :=
  ⟨18*(D.lines + D.signs.length), D.witnesses + 4*D.lines + 36*(D.lines + D.signs.length), rowSigns 0 (table D)⟩

theorem mem_rowSigns (rs : List (List Sign)) (k i v : ℕ) (b : Bool) :
    (i,v,b) ∈ rowSigns k rs ↔ ∃ j, i = k+j ∧ ∃ r, rs[j]? = some r ∧ (v,b) ∈ r := by
  induction rs generalizing k with
  | nil => simp [rowSigns]
  | cons r rs ih =>
    rw [rowSigns, List.mem_append, ih]
    constructor
    · rintro (h | ⟨j, rfl, x, h⟩)
      · obtain ⟨⟨w, c⟩, hs, e⟩ := List.mem_map.mp h
        cases e
        exact ⟨0, rfl, r, rfl, hs⟩
      · exact ⟨j+1, by omega, x, by simpa using h⟩
    · rintro ⟨_ | j, rfl, x, e, h⟩
      · left
        cases Option.some.inj e
        exact List.mem_map.mpr ⟨(v,b), h, rfl⟩
      · right
        exact ⟨j, by omega, x, by simpa using e, h⟩

theorem rowSigns_unique (rs : List (List Sign)) (h : ∀ r ∈ rs, (r.map Prod.fst).Nodup) (k : ℕ) :
    ((rowSigns k rs).map fun s => (s.1,s.2.1)).Nodup := by
  induction rs generalizing k with
  | nil => simp [rowSigns]
  | cons r rs ih =>
    rw [rowSigns, List.map_append, List.nodup_append]
    refine ⟨?_, ih (fun x hx => h x (by simp [hx])) (k+1), ?_⟩
    · rw [List.map_map]
      have e : ((fun s : ℕ × ℕ × Bool => (s.1,s.2.1)) ∘ fun s : Sign => (k,s.1,s.2)) = (fun v => (k,v)) ∘ Prod.fst := rfl
      rw [e, ← List.map_map]
      exact (h r (by simp)).map fun _ _ q => congrArg Prod.snd q
    · intro x hx y hy e
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      obtain ⟨s, -, rfl⟩ := List.mem_map.mp hp
      obtain ⟨⟨i, v, b⟩, hq, rfl⟩ := List.mem_map.mp hy
      obtain ⟨j, hj, -⟩ := (mem_rowSigns rs (k+1) i v b).mp hq
      have := congrArg Prod.fst e
      dsimp only at this
      omega

theorem rowSigns_line (rs : List (List Sign)) (h : ∀ r ∈ rs, r.length ≤ 12) (k i : ℕ) :
    (rowSigns k rs).countP (fun s => decide (s.1 = i)) ≤ 12 ∧
      (i < k → (rowSigns k rs).countP (fun s => decide (s.1 = i)) = 0) := by
  induction rs generalizing k with
  | nil => simp [rowSigns]
  | cons r rs ih =>
    obtain ⟨a, b⟩ := ih (fun x hx => h x (by simp [hx])) (k+1)
    have hr := h r (by simp)
    rw [rowSigns, List.countP_append, List.countP_map]
    by_cases e : k = i
    · subst e
      rw [b (by omega)]
      exact ⟨(List.countP_le_length).trans hr, fun l => absurd l (lt_irrefl _)⟩
    · have z : r.countP ((fun s : ℕ × ℕ × Bool => decide (s.1 = i)) ∘ fun s : Sign => (k,s.1,s.2)) = 0 :=
        List.countP_eq_zero.mpr fun s _ => by simp [e]
      rw [z, Nat.zero_add]
      exact ⟨a, fun l => b (by omega)⟩

theorem rowSigns_witness (rs : List (List Sign)) (k v : ℕ) :
    (rowSigns k rs).countP (fun s => decide (s.2.1 = v)) = ∑ i : Fin rs.length, rs[i.val].countP (fun s => decide (s.1 = v)) := by
  have e : (∑ i : Fin rs.length, rs[i.val].countP (fun s => decide (s.1 = v))) = (rs.map fun r => r.countP fun s => decide (s.1 = v)).sum := by
    rw [← Fin.sum_univ_fun_getElem]
  rw [e]
  clear e
  induction rs generalizing k with
  | nil => rfl
  | cons r rs ih =>
    rw [rowSigns, List.countP_append, List.countP_map, ih, List.map_cons, List.sum_cons]
    rfl

/-! ## Labels of the rows -/

theorem labels_nodup {I V : Type} [Fintype I] {W : I → MRCN.Row V} {rs : List (List Sign)} {B : ℕ} (l : Layout W rs B) (i : I) :
    (l.labels i).Nodup := by
  have c : (l.labels i).toFinset.card = (l.labels i).length := by
    rw [l.size, Finset.eq_univ_iff_forall.mpr fun v => List.mem_toFinset.mpr (l.covers i v), Finset.card_univ, Fintype.card_coe]
  exact Multiset.coe_nodup.mp (Multiset.toFinset_card_eq_card_iff_nodup.mp (by simpa using c))

theorem layout_keys {I V : Type} [Fintype I] {W : I → MRCN.Row V} {rs : List (List Sign)} {B : ℕ} (l : Layout W rs B)
    (r : List Sign) (h : r ∈ rs) : (r.map Prod.fst).Nodup := by
  obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp h
  obtain ⟨i, hi⟩ := l.row.surjective ⟨c, hc⟩
  have e := l.read i
  simp only [hi] at e
  rw [e, List.map_map]
  exact (labels_nodup l i).map fun a b q => Subtype.ext (l.vertex.injective (Fin.ext q))

theorem layout_count {I V : Type} [Fintype I] {W : I → MRCN.Row V} {rs : List (List Sign)} {B : ℕ} (l : Layout W rs B)
    (occ : ∀ v, (∑ i, Split.tick (v ∈ (W i).R)) ≤ 9) (n : ℕ) :
    (∑ i : Fin rs.length, rs[i.val].countP (fun s => decide (s.1 = n))) ≤ 9 := by
  rw [← l.row.sum_comp]
  by_cases h : n < B
  · obtain ⟨v, hv⟩ := l.vertex.surjective ⟨n, h⟩
    refine (Finset.sum_le_sum fun i _ => ?_).trans (occ v)
    rw [l.read, List.countP_map]
    have p : ((fun s : Sign => decide (s.1 = n)) ∘ fun w : ↥(W i).R => ((l.vertex w.val).val, (W i).pos w.val)) = fun w => decide (w.val = v) := by
      funext w
      refine decide_eq_decide.mpr ⟨fun e => l.vertex.injective (Fin.ext (e.trans (congrArg Fin.val hv).symm)), fun e => ?_⟩
      dsimp only
      rw [e, hv]
    rw [p]
    by_cases m : v ∈ (W i).R
    · rw [Split.tick, if_pos m]
      rw [List.countP_eq_length_filter]
      refine (((labels_nodup l i).filter _).subperm (l₂ := [⟨v, m⟩]) fun w hw => ?_).length_le
      exact List.mem_singleton.mpr (Subtype.ext (of_decide_eq_true (List.mem_filter.mp hw).2))
    · rw [List.countP_eq_zero.mpr fun w _ => ?_]
      · exact Nat.zero_le _
      · simp only [decide_eq_true_eq]
        rintro rfl
        exact m w.property
  · refine le_trans (le_of_eq (Finset.sum_eq_zero fun i _ => ?_)) (Nat.zero_le 9)
    rw [l.read, List.countP_map]
    refine List.countP_eq_zero.mpr fun w _ => ?_
    simp only [Function.comp_apply, decide_eq_true_eq]
    rintro rfl
    exact h (l.vertex w.val).isLt

theorem layout_total {I V : Type} [Fintype I] {W : I → MRCN.Row V} {rs : List (List Sign)} {B : ℕ}
    (h : Nonempty (Layout W rs B)) (occ : ∀ v, (∑ i, Split.tick (v ∈ (W i).R)) ≤ 9) (n : ℕ) :
    (rowSigns 0 rs).countP (fun s => decide (s.2.1 = n)) ≤ 9 := by
  obtain ⟨l⟩ := h
  rw [rowSigns_witness]
  exact layout_count l occ n

theorem ordered_total {I V : Type} [Fintype I] [Fintype V] (R : I → Finset V) (pos : I → V → Bool)
    (a : Use R ≃ Bounded.Node R pos) (base : ∀ u, (a u).1 = pt R pos u) {rs : List (List Sign)} {B : ℕ}
    (h : Nonempty (Layout (orderedRow R pos a) rs B)) (n : ℕ) : (rowSigns 0 rs).countP (fun s => decide (s.2.1 = n)) ≤ 9 :=
  layout_total h (ordered_occ R pos a base) n

variable (D : Input)

theorem input_layout (wf : D.WellFormed) (unique : D.UniqueKeys) :
    ∃ a : Use (inputReaders D) ≃ Bounded.Node (inputReaders D) (inputBit D),
      (∀ u, (a u).1 = pt (inputReaders D) (inputBit D) u) ∧
      Nonempty (Layout (orderedRow (inputReaders D) (inputBit D) a) (table D) (baseCount D + 9*(uses D).length)) ∧
      ∃ f : Wit (inputReaders D) (inputBit D) → ℕ, (∀ x, f (.inl x) = baseLabel D x) ∧
        ∀ r, (readers (inputReaders D) (inputBit D) a r).map (Prod.map f id) ∈ table D := by
  obtain ⟨idx, lookup⟩ := presents_index D _ _ (input_presents D wf unique)
  have labels := useIndex_labels D (inputReaders D) (inputBit D) idx lookup
  have hb := baseLabel_injective D
  have counts := chain_counts (inputReaders D) (inputBit D) (uses D) (baseLabel D) _ labels hb
  obtain ⟨assign, ha⟩ := ordered_nodes (inputReaders D) (inputBit D) (uses D) (baseLabel D) counts _ labels hb
  have order := fun t k => (ha (t,k)).2.trans (useIndex_layout D (inputReaders D) idx t k)
  exact ⟨assign, fun u => (ha u).1, ordered_layout D _ _ assign (testIndex D _ idx) counts (fun u => (ha u).1) order,
    chainWitness _ _ (uses D) (baseLabel D) counts (baseCount D), fun _ => rfl,
    fun r => (table_mem _ _ D (baseLabel D) counts (testIndex D _ idx) assign order _).mpr ⟨r, rfl⟩⟩

theorem bounded_size : (boundedInput D).lines = (table D).length ∧ (boundedInput D).witnesses = baseCount D + 9*(uses D).length := by
  constructor
  · rw [table_count, test_count]; rfl
  · rw [use_count, test_count]
    show D.witnesses + 4*D.lines + 36*(D.lines + D.signs.length) = D.witnesses + 4*D.lines + 9*(4*(D.lines + D.signs.length))
    omega

theorem bounded_wf (wf : D.WellFormed) : (boundedInput D).WellFormed := by
  intro i v b h
  obtain ⟨j, rfl, r, hr, hv⟩ := (mem_rowSigns _ 0 i v b).mp h
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hr
  rw [(bounded_size D).1, (bounded_size D).2]
  exact ⟨by omega, sign_labels_bounded D wf _ (List.getElem_mem hj) (v,b) hv⟩

theorem bounded_unique (wf : D.WellFormed) (unique : D.UniqueKeys) : (boundedInput D).UniqueKeys := by
  obtain ⟨a, -, ⟨l⟩, -⟩ := input_layout D wf unique
  exact rowSigns_unique _ (layout_keys l) 0

theorem bounded_line (i : ℕ) : (boundedInput D).signs.countP (fun s => decide (s.1 = i)) ≤ 12 :=
  (rowSigns_line _ (table_width D) 0 i).1

theorem bounded_witness (wf : D.WellFormed) (unique : D.UniqueKeys) (v : ℕ) :
    (boundedInput D).signs.countP (fun s => decide (s.2.1 = v)) ≤ 9 := by
  obtain ⟨a, base, l, -⟩ := input_layout D wf unique
  exact ordered_total _ _ a base l v

theorem rowSigns_length (rs : List (List Sign)) (k : ℕ) : (rowSigns k rs).length = weightSum rs := by
  induction rs generalizing k with
  | nil => rfl
  | cons r rs ih => rw [rowSigns, List.length_append, ih, List.length_map]; rfl

theorem bounded_signs : (boundedInput D).signs.length ≤ 216*(D.lines + D.signs.length) := by
  have a := table_signs_le D
  rw [table_count, test_count] at a
  have b : (boundedInput D).signs.length = weightSum (table D) := rowSigns_length _ 0
  omega

theorem bounded_table (wf : D.WellFormed) : (boundedInput D).Realizable ↔ TableRealizes (table D) := by
  have w := bounded_wf D wf
  have size := (bounded_size D).1
  constructor
  · rintro ⟨z, L, h⟩
    refine ⟨fun n => if hn : n < (boundedInput D).witnesses then z ⟨n, hn⟩ else (0,0), fun r hr => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hr
    refine ⟨L ⟨c, size ▸ hc⟩, (h _).1, fun v b hv => ?_⟩
    have m : (c,v,b) ∈ (boundedInput D).signs :=
      (mem_rowSigns _ 0 c v b).mpr ⟨c, by omega, _, List.getElem?_eq_getElem hc, hv⟩
    have hw := (w c v b m).2
    simp only [dif_pos hw]
    exact (h ⟨c, size ▸ hc⟩).2 ⟨v, hw⟩ b m
  · rintro ⟨z, h⟩
    choose L gen sign using fun i : Line (boundedInput D) => h _ (List.getElem_mem (show i.val < (table D).length from by rw [← size]; exact i.isLt))
    refine ⟨fun v => z v.val, L, fun i => ⟨gen i, fun v b hv => ?_⟩⟩
    obtain ⟨j, e, r, hr, m⟩ := (mem_rowSigns _ 0 i.val v.val b).mp hv
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hr
    refine sign i v.val b ?_
    have e' : j = i.val := by omega
    subst e'
    exact m

/-- The bounded specification is realizable exactly when the original one is. -/
theorem bounded_realizable (wf : D.WellFormed) (unique : D.UniqueKeys) :
    (boundedInput D).Realizable ↔ D.Realizable :=
  (bounded_table D wf).trans (input_table_iff D wf unique)

/-- In every realization of the bounded specification, line i of the original
input is the join of the witnesses `support D i 0` and `support D i 1`, and
the original witnesses lie on the prescribed sides. -/
theorem bounded_readout (wf : D.WellFormed) (unique : D.UniqueKeys) (z : ℕ → Pt) (L : ℕ → Form)
    (h : ∀ i < (boundedInput D).lines, Source.Genuine (L i) ∧ ∀ v b, (i,v,b) ∈ (boundedInput D).signs →
      if b then 0 < (L i).val (z v) else (L i).val (z v) < 0) (i : ℕ) (hi : i < D.lines) :
    z (support D i 0) ≠ z (support D i 1) ∧ ∃ M : Form, Source.Genuine M ∧
      (∀ x, M.val x = 0 ↔ det (z (support D i 0)) (z (support D i 1)) x = 0) ∧
      ∀ v b, (i,v,b) ∈ D.signs → if b then 0 < M.val (z v) else M.val (z v) < 0 := by
  obtain ⟨a, base, -, f, fb, rows⟩ := input_layout D wf unique
  have line (r : Bounded.Row (inputReaders D) (inputBit D)) : ∃ G : Form, Source.Genuine G ∧
      ∀ w b, sgnWith (inputReaders D) (inputBit D) a r w = some b → if b then 0 < G.val (z (f w)) else G.val (z (f w)) < 0 := by
    obtain ⟨c, hc, e⟩ := List.mem_iff_getElem.mp (rows r)
    refine ⟨L c, (h c ((bounded_size D).1 ▸ hc)).1, fun w b hw => ?_⟩
    refine (h c ((bounded_size D).1 ▸ hc)).2 (f w) b ((mem_rowSigns _ 0 c (f w) b).mpr ⟨c, by omega, _, List.getElem?_eq_getElem hc, ?_⟩)
    rw [e]
    exact List.mem_map.mpr ⟨(w,b), (readers_spec _ _ a base r w b).mpr hw, rfl⟩
  choose G hG using line
  have tested := base_crossings_with (inputReaders D) (inputBit D) a base (z ∘ f) G hG
  let l : Line D := ⟨i, hi⟩
  have cr : Cross (z (support D i 0)) (z (support D i 1)) (z (support D i 2)) (z (support D i 3)) := by
    have t := tested (.inl l)
    simpa only [pt, Function.comp_apply, fb, baseLabel] using t
  have off := det_ne_of_cross cr
  refine ⟨fun e => off ?_, lineForm (z (support D i 0)) (z (support D i 1)) (z (support D i 2)),
    (read_line cr true (by simpa using cr)).1, fun x => ?_, fun v b hv => ?_⟩
  · rw [e]; simp [det, join, Form.val]; ring
  · rw [lineForm_val, mul_eq_zero]
    exact ⟨fun h => h.resolve_left off, .inr⟩
  · let w : Point D := ⟨v, (wf i v b hv).2⟩
    have m : w ∈ inputReaders D l := Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hv⟩
    have t := tested (.inr ⟨(l, w), m⟩)
    have bit := inputBit_eq D unique l w b hv
    refine (read_line cr b ?_).2.2
    simp only [pt, Function.comp_apply, bit] at t
    cases b <;> simpa [fb, baseLabel, l, w] using t

end MRCN.Incidence.Compute
