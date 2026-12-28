import MRCN.ChainExec
import MRCN.PlanarOutput

/-! # Theorem 1.3 as a list construction

From a listed simple cubic graph and a cut threshold, `outEdges` and `outCut`
compute a connected cubic graph and a crossing threshold. A cut of size c is
sent to a yes instance; a cut bound of c minus a 1/k fraction of the edges is
sent to a no instance, in the convex, straight and pseudolinear models. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace MRCN.Split.Chain.Lists
open Finset Band StarOut DenseOut PlanarOut
open scoped Classical

/-! ## Numbered lists as graphs -/

theorem plain_of_simple {n : ℕ} {es : List Edge} (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (g : Graph.Simple (table n es h)) : Plain n es := by
  have e : listing (table n es h) = es := by
    apply List.ext_getElem <;> simp [listing, table]
  have := listing_plain g
  rwa [e] at this

/-- A graph listed without repetitions is its table. -/
def tabled {X E : Type} [Fintype X] {n : ℕ} (G : E → Pair X) (f : X → ℕ) (inj : Function.Injective f)
    (lt : ∀ x, f x < n) (card : Fintype.card X = n) (o : List E) (nd : o.Nodup) (cov : ∀ e, e ∈ o)
    (h : ∀ e ∈ o.map fun j => pair f (G j), e.1 < n ∧ e.2 < n) :
    Numbering G (table n (o.map fun j => pair f (G j)) h) where
  vertex := Equiv.ofBijective (fun x => (⟨f x, lt x⟩ : Fin n))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun x y e => inj (congrArg Fin.val e), by simpa using card⟩)
  edge := (nd.getEquivOfForallMemList o cov).symm.trans (finCongr (by simp))
  ends i := by
    obtain ⟨j, rfl⟩ := (nd.getEquivOfForallMemList o cov).surjective i
    simp [table, pair]
    rfl

theorem pair_lt {X E : Type} {n : ℕ} (G : E → Pair X) (f : X → ℕ) (lt : ∀ x, f x < n) (o : List E) :
    ∀ e ∈ o.map fun j => pair f (G j), e.1 < n ∧ e.2 < n := by
  intro e he
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
  exact ⟨lt _, lt _⟩

/-! ## The construction -/

section
variable (k n : ℕ) (es : List Edge)
/-- Number of source edges after making 40k copies. -/
def wide : ℕ := 40*k*es.length
def net : Net := core (40*k*n) (copied (40*k) n es)
def outN : ℕ := (net k n es).n + 2 * blocks k (wide k es)
def outEdges (d : ℕ) : List Edge := finish (net k n es) (blocks k (wide k es)) d
/-- The largest cut size that the gap still rejects. -/
def lowCut (c : ℕ) : ℕ := (k*c - es.length) / k
def outCut (c : ℕ) : ℕ :=
  if k*c < es.length then 0
  else threshold k (wide k es) (net k n es).es.length (40*k*lowCut k es c) + 1
end

section
variable {k n : ℕ} {es : List Edge} (lt : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (pos : 0 < es.length) (hk : 1 ≤ k)

abbrev src : Fin (40*k) × Fin es.length → Pair (Fin (40*k) × Fin n) := copies (table n es lt) (40*k)
abbrev ord (k : ℕ) (es : List Edge) : List (Fin (40*k) × Fin es.length) := order (40*k) (List.finRange es.length)
def fst0 : Fin (40*k) × Fin es.length := (⟨0, by omega⟩, ⟨0, pos⟩)

theorem order_mem {I : Type} {K : ℕ} {o : List I} (c : ∀ i, i ∈ o) (a : Fin K × I) : a ∈ order K o :=
  List.mem_flatMap.mpr ⟨a.1, List.mem_finRange _, List.mem_map.mpr ⟨a.2, c _, rfl⟩⟩

theorem order_length {I : Type} (K : ℕ) (o : List I) : (order K o).length = K * o.length := by
  simp [order, List.length_flatMap]

theorem order_nodup {I : Type} (K : ℕ) {o : List I} (h : o.Nodup) : (order K o).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun c _ => h.map fun a b e => (Prod.mk.inj e).2, ?_⟩
  refine (List.nodup_finRange K).imp fun {a b} ne => ?_
  simp only [Function.onFun, List.disjoint_left, List.mem_map]
  rintro x ⟨i, -, rfl⟩ ⟨j, -, e⟩
  exact ne (Prod.mk.inj e).1.symm

theorem es_eq : es = (List.finRange es.length).map fun j => pair Fin.val (table n es lt j) := by
  apply List.ext_getElem <;> simp [pair, table]

/-- The abstract state that the list construction follows. -/
def state : State := buildOn (src (k := k) lt) (fst0 pos hk) (ord k es) (order_mem fun _ => List.mem_finRange _)
  (by rw [order_length]; simp)

theorem state_tracks : Nonempty (Tracks (state lt pos hk) (net k n es)) := by
  have num (x : Fin (40*k) × Fin n) : x.1.val*n + x.2.val < 40*k*n :=
    calc _ < x.1.val*n + n := Nat.add_lt_add_left x.2.isLt _
      _ = (x.1.val+1)*n := by ring
      _ ≤ _ := Nat.mul_le_mul_right n x.1.isLt
  have inj : Function.Injective fun x : Fin (40*k) × Fin n => x.1.val*n + x.2.val := by
    rintro ⟨a, x⟩ ⟨b, y⟩ e
    have hn : 0 < n := (Nat.zero_le _).trans_lt x.isLt
    have q := congrArg (· / n) e
    have r := congrArg (· % n) e
    simp only [Nat.add_comm _ x.val, Nat.add_comm _ y.val, Nat.add_mul_div_right _ _ hn,
      Nat.add_mul_mod_self_right, Nat.div_eq_of_lt x.isLt, Nat.div_eq_of_lt y.isLt,
      Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt, Nat.zero_add] at q r
    exact Prod.ext (Fin.ext q) (Fin.ext r)
  have card : Fintype.card (Fin (40*k) × Fin n) = 40*k*n := by simp
  have z : (ord k es)[0]? = some (fst0 pos hk) := by
    obtain ⟨m, hm⟩ : ∃ m, 40*k = m+1 := ⟨40*k-1, by omega⟩
    obtain ⟨l, hl⟩ : ∃ l, es.length = l+1 := ⟨es.length-1, by omega⟩
    have h : 0 < (ord k es).length := by rw [order_length, List.length_finRange]; exact Nat.mul_pos (by omega) pos
    rw [List.getElem?_eq_getElem h]
    congr 1
    have gen (K L : ℕ) (hK : 0 < K) (hL : 0 < L) (h : 0 < (order K (List.finRange L)).length) :
        (order K (List.finRange L))[0] = (⟨0, hK⟩, ⟨0, hL⟩) := by
      obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
      obtain ⟨L, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
      simp [order, List.finRange_succ]
    exact gen _ _ (by omega) pos h
  have T := start_tracks (src (k := k) lt) (fst0 pos hk) (ord k es) (order_mem fun _ => List.mem_finRange _)
    (by rw [order_length]; simp) (fun x => x.1.val*n + x.2.val) inj (fun x => by rw [card]; exact num x)
    (order_nodup _ (List.nodup_finRange _)) z
  have e := copied_eq (table n es lt) (List.finRange es.length) (40*k) Fin.val n
  rw [← es_eq lt] at e
  rw [card, ← e] at T
  have R := run_tracks T ((copied (40*k) n es).length - 1)
  have len : (copied (40*k) n es).length = Fintype.card (Fin (40*k) × Fin es.length) := by
    rw [e, List.length_map, order_length]; simp
  unfold state buildOn
  rw [← len]
  exact R

theorem bandOrder_nodup (s : ℕ) : (bandOrder s).Nodup := by
  have h : ((bandOrder s).map Subtype.val).Nodup := by
    have e : (bandOrder s).map Subtype.val =
        ((List.finRange s).flatMap fun t => (List.finRange 3).map fun j => (t, j)).filter
          fun p => p.1.val + p.2.val ≠ 0 := by
      unfold bandOrder
      rw [List.map_flatMap, List.filter_flatMap]
      refine List.flatMap_congr fun t _ => ?_
      rw [show List.finRange 3 = [0, 1, 2] from rfl]
      by_cases h : t.val = 0 <;> simp [h]
    rw [e]
    exact (order_nodup s (List.nodup_finRange 3)).filter _
  exact h.of_map _

theorem labelOrder_nodup {A : State} (nd : A.schedule.Nodup) (s d : ℕ) : (labelOrder (A := A) s d).Nodup := by
  have a : Function.Injective (Sum.inl ∘ Sum.inl : A.E → (A.E ⊕ Edges s) ⊕ Option (Fin d)) :=
    Sum.inl_injective.comp Sum.inl_injective
  have b : Function.Injective (Sum.inl ∘ Sum.inr : Edges s → (A.E ⊕ Edges s) ⊕ Option (Fin d)) :=
    Sum.inl_injective.comp Sum.inr_injective
  have c : Function.Injective (Sum.inr ∘ some : Fin d → (A.E ⊕ Edges s) ⊕ Option (Fin d)) :=
    Sum.inr_injective.comp (Option.some_injective _)
  unfold labelOrder
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨nd.map a, (bandOrder_nodup s).map b, ?_⟩,
    List.nodup_cons.mpr ⟨by simp, (List.nodup_finRange d).map c⟩, ?_⟩
  · intro x hx y hy e
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hy
    simp at e
  · intro x hx y hy e
    subst e
    rcases List.mem_append.mp hx with hx | hx <;> obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx <;> simp at hy

theorem labelOrder_mem {A : State} (s d : ℕ) (e : (A.E ⊕ Edges s) ⊕ Option (Fin d)) : e ∈ labelOrder (A := A) s d := by
  unfold labelOrder
  rcases e with (e|e)|(_|e)
  · simp [A.covers]
  · simp [bandOrder_mem]
  · simp
  · simp

/-- The listed output graph is the graph of Theorem 1.3. -/
theorem out_numbering (d : ℕ) (hm : 40*k ≤ wide k es) :
    ∃ h : ∀ e ∈ outEdges k n es d, e.1 < outN k n es ∧ e.2 < outN k n es,
      Nonempty (Numbering ((state lt pos hk).target hk hm d) (table (outN k n es) (outEdges k n es d) h)) := by
  obtain ⟨T⟩ := state_tracks lt pos hk
  let s := blocks k (wide k es)
  have e : outEdges k n es d = _ := finish_eq T (params hk hm).1 d
  have L := pair_lt (graph (params hk hm).1 (state lt pos hk).edges (state lt pos hk).p (state lt pos hk).q d)
    (nodeNum T s) (nodeNum_lt T s) (labelOrder s d)
  have card : Fintype.card (Nodes (state lt pos hk).X s s) = (net k n es).n + 2*s := by
    simp only [Fintype.card_sum, Fintype.card_fin, T.card]; omega
  have M := tabled _ (nodeNum T s) (nodeNum_inj T s) (nodeNum_lt T s) card (labelOrder s d)
    (labelOrder_nodup T.nodup s d) (labelOrder_mem s d) L
  rw [e]
  exact ⟨L, ⟨M⟩⟩

/-! ## The gap transfer -/

theorem lowCut_spec {c : ℕ} (h : es.length ≤ k*c) : k * lowCut k es c + es.length ≤ k*c := by
  have := Nat.mul_div_le (k*c - es.length) k
  unfold lowCut; omega

theorem same_degree {X Y I J : Type} [Fintype I] [Fintype J] {G : I → Pair X} {H : J → Pair Y}
    (M : Numbering G H) (x : X) : degree H (M.vertex x) = degree G x := by
  unfold degree
  refine (Fintype.sum_equiv M.edge _ _ fun i => ?_).symm
  rw [M.ends]
  simp [touches]

theorem same_linked {X Y I J : Type} {G : I → Pair X} {H : J → Pair Y} (M : Numbering G H) (l : linked G) :
    linked H := by
  intro P h x y
  have := l (P ∘ M.vertex) (fun i => by have := h (M.edge i); rwa [M.ends] at this) (M.vertex.symm x) (M.vertex.symm y)
  simpa using this

/-- The abstract reduction for copies of a listed graph, with its size as a number. -/
theorem state_gap (g : Plain n es) (cub : ∀ v, degree (table n es g.1) v = 3) (pos : 0 < es.length)
    (hk : 1 ≤ k) (hm : 40*k ≤ wide k es) {u v : ℕ} (gap : k*v + es.length ≤ k*u) :
    let A := state g.1 pos hk
    let B := threshold k (wide k es) A.size (40*k*v)
    let J := A.target hk hm
    (Graph.Simple (J 1) ∧ linked (J 1) ∧ ∀ x, degree (J 1) x = 3) ∧
    (Graph.Simple (J 0) ∧ linked (J 0) ∧ degTwo (J 0) ∧ ∀ x, degree (J 0) x ≤ 3) ∧
    ∀ d, d ≤ 1 → ∀ κ : Kind,
      (u ≤ mc (table n es g.1) → B < κ.best (J d)) ∧ (mc (table n es g.1) ≤ v → κ.best (J d) ≤ B) := by
  have cardI : Fintype.card (Fin (40*k) × Fin es.length) = wide k es := by simp [wide]
  have mp : 0 < wide k es := lt_of_lt_of_le (by omega) hm
  have gap' := padded_gap (I := Fin es.length) (40*k) (by simpa using gap)
  generalize wide k es = m at cardI hm mp ⊢
  subst cardI
  obtain ⟨a, b, r⟩ := reductionOn (src (k := k) g.1) (fst0 pos hk) (ord k es)
    (order_mem fun _ => List.mem_finRange _) (by rw [order_length]; simp) (copies_simple _ _ (table_simple g))
    (fun a => (copies_degree _ _ a).trans (cub a.2)) hk hm gap'
  refine ⟨a, b, fun d hd κ => ?_⟩
  obtain ⟨yes, no, -⟩ := (r d hd).2 (κ.model _)
  rw [copies_mc] at yes no
  exact ⟨fun h => lt_of_lt_of_le (Nat.lt_add_of_pos_right (by positivity)) (yes (Nat.mul_le_mul_left _ h)),
    fun h => no (Nat.mul_le_mul_left _ h)⟩

/-- The list construction separates the cubic MaxCut gap in every model. Both
output variants are simple and connected; variant one is cubic. -/
theorem cubic_list (g : Plain n es) (cub : ∀ v, degree (table n es g.1) v = 3) (pos : 0 < es.length)
    (hk : 1 ≤ k) (c : ℕ) :
    ∀ d ≤ 1, ∃ h : Plain (outN k n es) (outEdges k n es d),
      linked (table _ _ h.1) ∧ (∀ x, degree (table _ _ h.1) x ≤ 3) ∧
      (d = 1 → ∀ x, degree (table _ _ h.1) x = 3) ∧
      ∀ κ : Kind,
        (c ≤ mc (table n es g.1) → outCut k n es c ≤ κ.best (table _ _ h.1)) ∧
        (k * mc (table n es g.1) + es.length ≤ k*c → κ.best (table _ _ h.1) < outCut k n es c) := by
  intro d hd
  have hm : 40*k ≤ wide k es := Nat.le_mul_of_pos_right _ pos
  obtain ⟨lt, ⟨M⟩⟩ := out_numbering g.1 pos hk d hm
  obtain ⟨T⟩ := state_tracks g.1 pos hk
  have sz : (state g.1 pos hk).size = (net k n es).es.length := by
    rw [T.edges, List.length_map, (state g.1 pos hk).length]; rfl
  have shape := state_gap g cub pos hk hm (u := es.length) (v := 0) (by nlinarith)
  have data : Graph.Simple ((state g.1 pos hk).target hk hm d) ∧ linked ((state g.1 pos hk).target hk hm d) ∧
      (∀ x, degree ((state g.1 pos hk).target hk hm d) x ≤ 3) ∧
      (d = 1 → ∀ x, degree ((state g.1 pos hk).target hk hm d) x = 3) := by
    obtain ⟨a, b, -⟩ := shape
    interval_cases d
    · exact ⟨b.1, b.2.1, b.2.2.2, by simp⟩
    · exact ⟨a.1, a.2.1, fun x => (a.2.2 x).le, fun _ => a.2.2⟩
  have pl := plain_of_simple lt (M.simple data.1)
  refine ⟨pl, same_linked M data.2.1, fun x => ?_, fun e x => ?_, fun κ => ?_⟩
  · obtain ⟨x, rfl⟩ := M.vertex.surjective x
    exact (same_degree M x).trans_le (data.2.2.1 x)
  · obtain ⟨x, rfl⟩ := M.vertex.surjective x
    exact (same_degree M x).trans (data.2.2.2 e x)
  · rw [← best_eq M κ]
    unfold outCut
    split
    · exact ⟨fun _ => Nat.zero_le _, fun h => by omega⟩
    · rename_i big
      have r := ((state_gap g cub pos hk hm (lowCut_spec (not_lt.mp big))).2.2 d hd) κ
      rw [sz] at r
      refine ⟨r.1, fun h => Nat.lt_succ_of_le (r.2 ?_)⟩
      unfold lowCut
      rw [Nat.le_div_iff_mul_le hk, Nat.mul_comm]
      omega
end
end MRCN.Split.Chain.Lists
