import MRCN.ScorerRuntime

set_option autoImplicit false
namespace MRCN.Split.SmallRuntime

open FairBits BitScorer ScorerRuntime
open LabelBits (field)

/-- Search the available label fields without decoding them as machine integers. -/
def contains {α : Type} [LabelBits α] (x : α) : List α → Pulse
  | [] => (false, 1)
  | y :: ys =>
    let test := eqFields (field x) (field y)
    if test.1 then (true, test.2 + 1)
    else
      let rest := contains x ys
      (rest.1, test.2 + rest.2 + 1)

theorem contains_spec (x : ℕ) (xs : List ℕ) : (contains x xs).1 = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [contains]
  | cons y ys ih =>
    by_cases e : x = y
    · subst y
      have t := (eqFields_spec x.bits x.bits).2 rfl
      simp [contains, show field x = x.bits from rfl, t]
    · have t : (eqFields x.bits y.bits).1 ≠ true :=
        fun h => e (bits_injective ((eqFields_spec _ _).1 h))
      simp [contains, show field x = x.bits from rfl, show field y = y.bits from rfl, t, e, ih]

theorem contains_cost (x : ℕ) (xs : List ℕ) :
    (contains x xs).2 ≤ 1 + xs.length * (8 * (x.bits.length + 1) + 1) := by
  induction xs with
  | nil => simp [contains]
  | cons y ys ih =>
    have b := eqFields_cost x.bits y.bits
    cases t : (eqFields x.bits y.bits).1 <;> simp [contains, show field x = x.bits from rfl, show field y = y.bits from rfl, t, Nat.add_mul] <;> omega

def endpoints {α : Type} : List (α × α) → List α × ℕ
  | [] => ([], 1)
  | e :: es =>
    let rest := endpoints es
    (e.1 :: e.2 :: rest.1, rest.2 + 3)

theorem endpoints_spec (es : List (ℕ × ℕ)) :
    (endpoints es).1 = es.flatMap (fun e => [e.1,e.2]) ∧
      (endpoints es).2 = 3 * es.length + 1 := by
  induction es with
  | nil => simp [endpoints]
  | cons e es ih => simp [endpoints, ih.1, ih.2, Nat.mul_add]

/-- Keep the rightmost copy, matching List.dedup and the candidate order it induces. -/
def dedup {α : Type} [LabelBits α] : List α → List α × ℕ
  | [] => ([], 1)
  | x :: xs =>
    let rest := dedup xs
    let test := contains x rest.1
    (if test.1 then rest.1 else x :: rest.1, rest.2 + test.2 + 2)

theorem dedup_value (xs : List ℕ) : (dedup xs).1 = xs.dedup := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [dedup, ih, contains_spec, List.dedup_cons']

theorem dedup_cost (xs : List ℕ) (N W : ℕ) (hn : xs.length ≤ N)
    (hb : ∀ x ∈ xs, x.bits.length + 1 ≤ W) :
    (dedup xs).2 ≤ 1 + xs.length * (3 + N * (8*W+1)) := by
  induction xs with
  | nil => simp [dedup]
  | cons x xs ih =>
    have hn' : xs.length ≤ N := by simp only [List.length_cons] at hn; omega
    have d : (dedup xs).1.length ≤ N := by
      rw [dedup_value]
      exact (List.dedup_sublist xs).length_le.trans hn'
    have ht : (contains x (dedup xs).1).2 ≤ 1 + N * (8*W+1) :=
      (contains_cost _ _).trans (by have h := hb x List.mem_cons_self; gcongr)
    have hr := ih hn' (fun y hy => hb y (List.mem_cons_of_mem _ hy))
    simp only [dedup, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Insert the pivot exactly as in permutationsAux2. Depth counts the prefix
conses in the composed continuation; generation shares label fields. -/
def insertOrders {α : Type} (t : α) (ts : List α) (r : List (List α)) :
    List α → (List α → List α) → ℕ → (List α × List (List α)) × ℕ
  | [], _, _ => ((ts,r), 1)
  | y :: ys, f, depth =>
    let rest := insertOrders t ts r ys (fun xs => f (y :: xs)) (depth + 1)
    ((y :: rest.1.1, f (t :: y :: rest.1.1) :: rest.1.2), rest.2 + depth + 8)

theorem insert_value (t : ℕ) (ts : List ℕ) (r : List (List ℕ))
    (ys : List ℕ) (f : List ℕ → List ℕ) (d : ℕ) :
    (insertOrders t ts r ys f d).1 = List.permutationsAux2 t ts r ys f := by
  induction ys generalizing f d with
  | nil => rfl
  | cons y ys ih => simp [insertOrders, List.permutationsAux2, ih]

theorem insert_cost (t : ℕ) (ts : List ℕ) (r : List (List ℕ))
    (ys : List ℕ) (f : List ℕ → List ℕ) (d N : ℕ) (h : d + ys.length ≤ N) :
    (insertOrders t ts r ys f d).2 ≤ 1 + ys.length * (N+8) := by
  induction ys generalizing d f with
  | nil => simp [insertOrders]
  | cons y ys ih =>
    simp only [List.length_cons] at h
    have e := ih (fun xs => f (y :: xs)) (d+1) (by omega)
    simp [insertOrders, Nat.add_mul]
    omega

private def rows {α : Type} (t : α) (ts : List α) (base : List (List α) × ℕ) :
    List (List α) → List (List α) × ℕ
  | [] => base
  | y :: ys =>
    let tail := rows t ts base ys
    let added := insertOrders t ts tail.1 y id 0
    (added.1.2, tail.2 + added.2 + 1)

private theorem rows_value (t : ℕ) (ts : List ℕ) (base : List (List ℕ) × ℕ)
    (ys : List (List ℕ)) :
    (rows t ts base ys).1 = ys.foldr (fun y r => (List.permutationsAux2 t ts r y id).2) base.1 := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp [rows, insert_value, ih]

private theorem rows_cost (t : ℕ) (ts : List ℕ) (base : List (List ℕ) × ℕ)
    (ys : List (List ℕ)) (N : ℕ) (h : ∀ y ∈ ys, y.length ≤ N) :
    (rows t ts base ys).2 ≤ base.2 + ys.length * (2 + N*(N+8)) := by
  induction ys with
  | nil => simp [rows]
  | cons y ys ih =>
    have hy := h y List.mem_cons_self
    have b := (insert_cost t ts (rows t ts base ys).1 y id 0 N (by simpa)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right (N+8) hy) 1)
    have e := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp [rows, Nat.add_mul]
    omega

def generateAux {α : Type} : List α → List α → List (List α) × ℕ :=
  List.permutationsAux.rec (fun _ => ([], 1)) fun t ts is a b =>
    rows t ts (a.1, a.2 + b.2 + 3) (is :: b.1)

theorem generateAux_value (ts is : List ℕ) :
    (generateAux ts is).1 = List.permutationsAux ts is := by
  induction ts, is using List.permutationsAux.rec with
  | H0 is => rw [generateAux, List.permutationsAux.rec, List.permutationsAux_nil]
  | H1 t ts is ih₁ ih₂ =>
    rw [generateAux, List.permutationsAux.rec]
    rw [rows_value]
    change (is :: (generateAux is []).1).foldr _ (generateAux ts (t :: is)).1 = _
    rw [ih₁, ih₂, List.permutationsAux_cons, List.permutations]

private def generationOverhead (N : ℕ) := 3 + N.factorial * (2 + N*(N+8))
private def generationRank (N : ℕ) (ts is : List ℕ) := (N+1) * (ts.length+is.length) + ts.length

theorem generateAux_cost (N : ℕ) (ts is : List ℕ) (h : ts.length + is.length ≤ N) :
    (generateAux ts is).2 ≤ generationOverhead N * 3^(generationRank N ts is) := by
  induction ts, is using List.permutationsAux.rec with
  | H0 is =>
    rw [generateAux, List.permutationsAux.rec]
    have pos : 0 < 3^(generationRank N [] is) := by positivity
    exact (show 1 ≤ generationOverhead N by unfold generationOverhead; omega).trans
      (Nat.le_mul_of_pos_right _ pos)
  | H1 t ts is ih₁ ih₂ =>
    let s := generationRank N ts (t :: is)
    let P := generationOverhead N
    have h₁ : ts.length + (t :: is).length ≤ N := by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
    have h₂ : is.length + ([] : List ℕ).length ≤ N := by simp at h ⊢; omega
    have hs : generationRank N (t :: ts) is = s + 1 := by
      simp [s, generationRank, Nat.add_mul, Nat.mul_add]
      omega
    have hb : generationRank N is [] ≤ s := by
      have e : is.length ≤ N := by simpa using h₂
      simp only [s, generationRank, List.length_cons, List.length_nil, Nat.add_zero]
      simp only [Nat.mul_add, Nat.mul_one]
      omega
    have ca : (generateAux ts (t :: is)).2 ≤ P * 3^s := ih₁ h₁
    have cb : (generateAux is []).2 ≤ P * 3^s :=
      (ih₂ h₂).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hb))
    have cy : is :: (generateAux is []).1 = is.permutations := by
      rw [generateAux_value, List.permutations]
    rw [generateAux, List.permutationsAux.rec]
    change (rows t ts (_, (generateAux ts (t :: is)).2 + (generateAux is []).2 + 3)
      (is :: (generateAux is []).1)).2 ≤ _
    rw [cy, hs]
    have loc := rows_cost t ts ((generateAux ts (t :: is)).1,
      (generateAux ts (t :: is)).2 + (generateAux is []).2 + 3) is.permutations N
        (fun y hy => (List.perm_of_mem_permutations hy).length_eq.le.trans (by simpa using h₂))
    have n : is.length ≤ N := by simpa using h₂
    rw [List.length_permutations] at loc
    have cnt := Nat.mul_le_mul_right (2 + N*(N+8)) (Nat.factorial_le n)
    have pos : 0 < 3^s := by positivity
    have localBound : P ≤ P * 3^s := Nat.le_mul_of_pos_right _ pos
    simp only at loc
    unfold generationOverhead at localBound
    rw [pow_succ, ← Nat.mul_assoc]
    change (rows t ts ((generateAux ts (t :: is)).1,
      (generateAux ts (t :: is)).2 + (generateAux is []).2 + 3) is.permutations).2 ≤ P * 3^s * 3
    change 3 + N.factorial * (2 + N*(N+8)) ≤ P * 3^s at localBound
    omega

def generate {α : Type} (xs : List α) : List (List α) × ℕ :=
  let tail := generateAux xs []
  (xs :: tail.1, tail.2 + 1)

theorem generate_value (xs : List ℕ) : (generate xs).1 = xs.permutations := by
  simp [generate, generateAux_value, List.permutations]

def generationLimit (N : ℕ) := generationOverhead N * 3^((N+1)*N+N) + 1

theorem generate_cost (xs : List ℕ) (N : ℕ) (h : xs.length ≤ N) :
    (generate xs).2 ≤ generationLimit N := by
  have hr : generationRank N xs [] ≤ (N+1)*N+N := by
    simp only [generationRank, List.length_nil, Nat.add_zero]
    gcongr
  have b := generateAux_cost N xs [] (by simpa using h)
  exact Nat.add_le_add_right (b.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hr))) 1

/-- Right-to-left fold. A tie selects the earlier candidate, as in List.argmax. -/
def select {α : Type} [LabelBits α] (L : ℕ) (edges : List (α × α)) :
    List (List α) → Option (List α × Word (2*(L+1))) × ℕ
  | [] => (none, 1)
  | x :: xs =>
    let tail := select L edges xs
    let here := ScorerRuntime.score (L+1) (2*(L+1)) x edges
    match tail.1 with
    | none => (some (x, here.1), tail.2 + here.2 + 3)
    | some prev =>
      let cmp := compareCells _ here.1 prev.2
      (if cmp.lt then some prev else some (x, here.1), tail.2 + here.2 + cmp.cost + 3)

private def decodeEntry (L : ℕ) (p : List ℕ × Word (2*(L+1))) : List ℕ × ℕ :=
  (p.1, value _ p.2)

theorem select_value (g : Encoded.Input) (xs : List (List ℕ))
    (h : ∀ x ∈ xs, x.length ≤ g.size) :
    (select g.size g.edges xs).1.map (decodeEntry g.size) =
      (xs.map fun x => (x,SmallSearch.listScore g.edges x)).argmax Prod.snd := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := candidate_correct g x (h x List.mem_cons_self)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [List.map_cons, List.argmax_cons, ← ht]
    cases e : (select g.size g.edges xs).1 with
    | none => simp [select, e, decodeEntry, hx]
    | some prev =>
      have test := (compare_spec (2*(g.size+1))
        (ScorerRuntime.score (g.size+1) (2*(g.size+1)) x g.edges).1 prev.2).1
      rw [hx] at test
      by_cases c : SmallSearch.listScore g.edges x < value _ prev.2
      · have t := test.mpr c
        simp [select, e, t, decodeEntry, c]
      · have t : (compareCells _ (ScorerRuntime.score (g.size+1) (2*(g.size+1)) x g.edges).1 prev.2).lt ≠ true :=
          fun a => c (test.mp a)
        simp [select, e, t, decodeEntry, c, hx]

theorem select_cost (g : Encoded.Input) (xs : List (List ℕ))
    (h : ∀ x ∈ xs, x.length ≤ g.size) :
    (select g.size g.edges xs).2 ≤ 1 + xs.length * (520 * (g.size+1)^3) := by
  let W := g.size+1
  have hp : 1 ≤ W := Nat.succ_pos _
  have hpow : W ≤ W^3 := by simpa using (Nat.pow_le_pow_right hp (show 1 ≤ 3 by decide))
  have bound : 500*W^3 + 8*(2*W) + 3 ≤ 520*W^3 := by omega
  induction xs with
  | nil => simp [select]
  | cons x xs ih =>
    have hc := candidate_cost g x (h x List.mem_cons_self)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have step : (ScorerRuntime.score W (2*W) x g.edges).2 + 8*(2*W) + 3 ≤ 520*W^3 :=
      (Nat.add_le_add_right (Nat.add_le_add_right hc _) _).trans bound
    change (select g.size g.edges xs).2 ≤ 1 + xs.length * (520*W^3) at ht
    dsimp [W] at step ht
    cases e : (select g.size g.edges xs).1 <;>
      simp only [select, e, compare_cost, List.length_cons, Nat.add_mul, Nat.one_mul] <;>
      omega

def keepIsolates {α : Type} [LabelBits α] (chosen : List α) : List α → List α × ℕ
  | [] => ([], 1)
  | x :: xs =>
    let rest := keepIsolates chosen xs
    let test := contains x chosen
    (if test.1 then rest.1 else x :: rest.1, rest.2 + test.2 + 2)

theorem keepIsolates_value (chosen xs : List ℕ) :
    (keepIsolates chosen xs).1 = xs.filter fun x => decide (x ∉ chosen) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x ∈ chosen <;> simp [keepIsolates, contains_spec, ih, h]

theorem keepIsolates_cost (chosen xs : List ℕ) (W : ℕ)
    (h : ∀ x ∈ xs, x.bits.length + 1 ≤ W) :
    (keepIsolates chosen xs).2 ≤ 1 + xs.length * (3+chosen.length*(8*W+1)) := by
  induction xs with
  | nil => simp [keepIsolates]
  | cons x xs ih =>
    have ht : (contains x chosen).2 ≤ 1 + chosen.length * (8*W+1) :=
      (contains_cost _ _).trans (by have b := h x List.mem_cons_self; gcongr)
    have rest := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp [keepIsolates, Nat.add_mul]
    omega

/-- The input fields and their measured total encoded length are available.
Charge endpoint construction, deduplication, enumeration, selection, isolate
filtering and the append that builds the complete order. -/
def completeFields {α : Type} [LabelBits α] (vertices : List α) (edges : List (α × α))
    (L : ℕ) : List α × ℕ :=
  let raw := endpoints edges
  let unique := dedup raw.1
  let candidates := generate unique.1
  let best := select L edges candidates.1
  let winner := (best.1.map Prod.fst).getD unique.1
  let isolates := keepIsolates winner vertices
  (winner ++ isolates.1, raw.2 + unique.2 + candidates.2 + best.2 + isolates.2 + 2*winner.length + 3)

def complete (g : Encoded.Input) (L : ℕ) : List ℕ × ℕ :=
  completeFields g.vertices g.edges L

def runFields {α : Type} [LabelBits α] (vertices : List α) (edges : List (α × α))
    (L : ℕ) : List Bool × ℕ :=
  let order := completeFields vertices edges L
  let output := emitOrder order.1
  (output.1, order.2 + output.2 + 1)

def run (g : Encoded.Input) (L : ℕ) : List Bool × ℕ :=
  runFields g.vertices g.edges L


private theorem candidate_lengths (g : Encoded.Input)
    (covers : ∀ v ∈ SmallSearch.vertexList g.edges, v ∈ g.vertices) :
    ∀ x ∈ SmallSearch.orders g.edges, x.length ≤ g.size := by
  have nd : (SmallSearch.vertexList g.edges).Nodup := List.nodup_dedup _
  have sub : (SmallSearch.vertexList g.edges).toFinset ⊆ g.vertices.toFinset := by
    intro v hv
    exact List.mem_toFinset.mpr (covers v (List.mem_toFinset.mp hv))
  have count := (Finset.card_le_card sub).trans (List.toFinset_card_le g.vertices)
  rw [List.toFinset_card_of_nodup nd] at count
  intro x hx
  rw [(List.perm_of_mem_permutations hx).length_eq]
  exact count.trans g.counts_le_size.1

private theorem selected_order (g : Encoded.Input)
    (covers : ∀ v ∈ SmallSearch.vertexList g.edges, v ∈ g.vertices) :
    ((select g.size g.edges (SmallSearch.orders g.edges)).1.map Prod.fst).getD
      (SmallSearch.vertexList g.edges) = SmallSearch.search g.edges := by
  have h := select_value g (SmallSearch.orders g.edges) (candidate_lengths g covers)
  have t := congrArg (fun p : Option (List ℕ × ℕ) =>
    (p.map Prod.fst).getD (SmallSearch.vertexList g.edges)) h
  simpa [Option.map_map, Function.comp_def, decodeEntry, SmallSearch.search, SmallSearch.scoredOrders]
    using t

theorem complete_value (g : Encoded.Input)
    (covers : ∀ v ∈ SmallSearch.vertexList g.edges, v ∈ g.vertices) :
    (complete g g.size).1 = SmallSearch.appendIsolates g.edges g.vertices := by
  have h := selected_order g covers
  unfold SmallSearch.orders SmallSearch.vertexList at h
  simp only [complete, completeFields, (endpoints_spec g.edges).1, dedup_value, generate_value, keepIsolates_value, h]
  rfl

/-- For fixed N = 2 * cutoff this is a polynomial of degree three in W = L+1. -/
def smallBound (N W : ℕ) :=
  (3*W+1) + (1+N*(3+N*(8*W+1))) + generationLimit N +
    (1+N.factorial*(520*W^3)) + (1+W*(3+N*(8*W+1))) + 2*N + 3 + 3*W + 1

private theorem endpoint_fields (g : Encoded.Input) (x : ℕ) (hx : x ∈ (endpoints g.edges).1) :
    x.bits.length ≤ g.size := by
  rw [(endpoints_spec g.edges).1] at hx
  obtain ⟨e,he,hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨a,b⟩ := edge_label_size g e he
  simp at hx
  rcases hx with rfl | rfl
  · exact a
  · exact b

theorem run_cost (g : Encoded.Input) (cap : ℕ) (hc : g.edges.length ≤ cap)
    (nd : g.vertices.Nodup) (covers : ∀ v ∈ SmallSearch.vertexList g.edges, v ∈ g.vertices) :
    (run g g.size).2 ≤ smallBound (2*cap) (g.size+1) := by
  let N := 2*cap
  let W := g.size+1
  let raw := endpoints g.edges
  let unique := dedup raw.1
  let candidates := generate unique.1
  let best := select g.size g.edges candidates.1
  let winner := (best.1.map Prod.fst).getD unique.1
  let isolates := keepIsolates winner g.vertices
  have hraw : raw.1.length ≤ N := by
    simp [raw, (endpoints_spec g.edges).1, List.length_flatMap]
    omega
  have hunique : unique.1 = SmallSearch.vertexList g.edges := by
    simp [unique, raw, dedup_value, (endpoints_spec g.edges).1, SmallSearch.vertexList]
  have hgen : candidates.1 = SmallSearch.orders g.edges := by
    simp [candidates, generate_value, hunique, SmallSearch.orders]
  have hwin : winner = SmallSearch.search g.edges := by
    simpa only [winner, best, hgen, hunique] using selected_order g covers
  have hlen : unique.1.length ≤ N := by
    change (dedup raw.1).1.length ≤ N
    rw [dedup_value]
    exact (List.dedup_sublist _).length_le.trans hraw
  have hwlen : winner.length ≤ N := by
    rw [hwin, (List.perm_of_mem_permutations (SmallSearch.search_mem g.edges)).length_eq, ← hunique]
    exact hlen
  have rawCost : raw.2 ≤ 3*W+1 := by
    rw [show raw.2 = 3*g.edges.length+1 from (endpoints_spec g.edges).2]
    have hm : g.edges.length ≤ W := g.counts_le_size.2.trans (Nat.le_succ _)
    omega
  have dedupCost : unique.2 ≤ 1+N*(3+N*(8*W+1)) :=
    (dedup_cost raw.1 N W hraw (fun x hx => Nat.succ_le_succ (endpoint_fields g x hx))).trans
      (by gcongr)
  have genCost : candidates.2 ≤ generationLimit N := generate_cost unique.1 N hlen
  have sizeCandidates : candidates.1.length ≤ N.factorial := by
    rw [hgen]
    exact (SmallSearch.orders_length _).trans (Nat.factorial_le (Nat.mul_le_mul_left _ hc))
  have selectCost : best.2 ≤ 1+N.factorial*(520*W^3) :=
    (select_cost g candidates.1 (hgen.symm ▸ candidate_lengths g covers)).trans (by gcongr)
  have hn : g.vertices.length ≤ W := g.counts_le_size.1.trans (Nat.le_succ _)
  have isolateCost : isolates.2 ≤ 1+W*(3+N*(8*W+1)) :=
    (keepIsolates_cost winner g.vertices W (fun x hx => Nat.succ_le_succ (g.vertex_label_size x hx))).trans
      (by gcongr)
  have outCost : (emitOrder (complete g g.size).1).2 ≤ 3*W := by
    rw [complete_value g covers]
    exact (emitOrder_cost g _ (SmallSearch.appendIsolates_perm g.edges g.vertices nd covers)).trans
      (by dsimp [W]; omega)
  change raw.2 + unique.2 + candidates.2 + best.2 + isolates.2 + 2*winner.length + 3 +
    (emitOrder (complete g g.size).1).2 + 1 ≤ smallBound N W
  unfold smallBound
  omega

theorem run_correct (g : Encoded.Input) (cap : ℕ) (hc : g.edges.length ≤ cap)
    (nd : g.vertices.Nodup) (covers : ∀ v ∈ SmallSearch.vertexList g.edges, v ∈ g.vertices) :
    (run g g.size).1 = Encoded.Input.vertexFields (SmallSearch.appendIsolates g.edges g.vertices) ∧
      (run g g.size).2 ≤ smallBound (2*cap) (g.size+1) := by
  exact ⟨by
    change (emitOrder (complete g g.size).1).1 = _
    rw [emitOrder_value, complete_value g covers], run_cost g cap hc nd covers⟩

theorem contains_fields (x : ℕ) (xs : List ℕ) :
    contains x.bits (xs.map Nat.bits) = contains x xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih => simp [contains, ih]

private theorem endpoints_fields (edges : List (ℕ × ℕ)) :
    endpoints (edges.map fun (a,b) => (a.bits,b.bits)) =
      ((endpoints edges).1.map Nat.bits,(endpoints edges).2) := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    simp [endpoints, ih]

private theorem dedup_fields (xs : List ℕ) :
    dedup (xs.map Nat.bits) = ((dedup xs).1.map Nat.bits,(dedup xs).2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, dedup, ih, contains_fields]
    split <;> rfl

private theorem insertOrders_map {α β : Type} (f : α → β)
    (t : α) (ts : List α) (r : List (List α)) (ys : List α)
    (k : List α → List α) (j : List β → List β) (d : ℕ)
    (comm : ∀ xs, (k xs).map f = j (xs.map f)) :
    insertOrders (f t) (ts.map f) (r.map (List.map f)) (ys.map f) j d =
      ((((insertOrders t ts r ys k d).1.1).map f,
        ((insertOrders t ts r ys k d).1.2).map (List.map f)),
        (insertOrders t ts r ys k d).2) := by
  induction ys generalizing k j d with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, insertOrders,
      ih (fun xs => k (y :: xs)) (fun xs => j (f y :: xs)) (d+1) (by simp [comm]), comm]

private theorem rows_map {α β : Type} (f : α → β) (t : α) (ts : List α)
    (base : List (List α) × ℕ) (ys : List (List α)) :
    rows (f t) (ts.map f) (base.1.map (List.map f),base.2) (ys.map (List.map f)) =
      ((rows t ts base ys).1.map (List.map f),(rows t ts base ys).2) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, rows, ih, insertOrders_map f t ts (rows t ts base ys).1 y id id 0 (by simp)]

private theorem generateAux_map {α β : Type} (f : α → β) (ts is : List α) :
    generateAux (ts.map f) (is.map f) =
      ((generateAux ts is).1.map (List.map f),(generateAux ts is).2) := by
  induction ts, is using List.permutationsAux.rec with
  | H0 is =>
    rw [List.map_nil, generateAux, List.permutationsAux.rec, generateAux, List.permutationsAux.rec]
    rfl
  | H1 t ts is a b =>
    simp only [List.map_cons]
    rw [generateAux, List.permutationsAux.rec, generateAux, List.permutationsAux.rec]
    change rows (f t) (ts.map f)
        ((generateAux (ts.map f) ((t::is).map f)).1,
          (generateAux (ts.map f) ((t::is).map f)).2 + (generateAux (is.map f) ([].map f)).2 + 3)
        (is.map f :: (generateAux (is.map f) ([].map f)).1) =
      ((rows t ts ((generateAux ts (t::is)).1,(generateAux ts (t::is)).2 + (generateAux is []).2 + 3)
        (is :: (generateAux is []).1)).1.map (List.map f), _)
    rw [a,b]
    exact rows_map f t ts ((generateAux ts (t::is)).1,
      (generateAux ts (t::is)).2 + (generateAux is []).2 + 3) (is :: (generateAux is []).1)

private theorem generate_map {α β : Type} (f : α → β) (xs : List α) :
    generate (xs.map f) = ((generate xs).1.map (List.map f),(generate xs).2) := by
  have h := generateAux_map f xs []
  simp only [List.map_nil] at h
  simp only [generate, h, List.map_cons]

theorem select_fields (L : ℕ) (edges : List (ℕ × ℕ)) (xs : List (List ℕ)) :
    select L (edges.map fun (a,b) => (a.bits,b.bits)) (xs.map (List.map Nat.bits)) =
      ((select L edges xs).1.map (fun p => (p.1.map Nat.bits,p.2)),(select L edges xs).2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, select, ih, score_fields]
    cases e : (select L edges xs).1 with
    | none => rfl
    | some prev =>
      dsimp
      split <;> rfl

private theorem keepIsolates_fields (chosen xs : List ℕ) :
    keepIsolates (chosen.map Nat.bits) (xs.map Nat.bits) =
      ((keepIsolates chosen xs).1.map Nat.bits,(keepIsolates chosen xs).2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, keepIsolates, ih, contains_fields]
    split <;> rfl

theorem completeFields_bits (g : Encoded.Input) (L : ℕ) :
    completeFields (g.vertices.map Nat.bits) (g.edges.map fun (a,b) => (a.bits,b.bits)) L =
      ((complete g L).1.map Nat.bits,(complete g L).2) := by
  simp only [complete, completeFields, endpoints_fields, dedup_fields, generate_map, select_fields]
  cases (select L g.edges (generate (dedup (endpoints g.edges).1).1).1).1 <;>
    simp [keepIsolates_fields]

theorem runFields_bits (g : Encoded.Input) (L : ℕ) :
    runFields (g.vertices.map Nat.bits) (g.edges.map fun (a,b) => (a.bits,b.bits)) L =
      run g L := by
  simp only [runFields, completeFields_bits, emitOrder_fields]
  rfl

end MRCN.Split.SmallRuntime
