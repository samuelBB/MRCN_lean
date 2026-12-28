import MRCN.OneCutRuntime
import MRCN.CurveCorollaries

/-! # The approximation algorithm of Proposition 3.8 from input bits to output bits
Below the cap the driver searches all orders. Otherwise it asks the cut solver
one question and writes one order. The bounds hold against every drawing in a
disk with arbitrary supporting curves. The cut solver is a hypothesis. -/
set_option autoImplicit false
set_option Elab.async false
namespace MRCN.Split.OneCutEntry
open ScorerRuntime InputParser CutRuntime RuntimeEntry OneCutRuntime OneCut
open LabelBits (field)

/-! ## Labels as bit fields -/

private theorem select_map {α β : Type} (f : α → β) (p : α → BitScorer.Pulse)
    (q : β → BitScorer.Pulse) (h : ∀ x, q (f x) = p x) (xs : List α) :
    select q (xs.map f) = ((select p xs).1.map f,(select p xs).2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,select,h,ih]
    split <;> rfl

private theorem hub_bits (g : Encoded.Input) :
    hubFields (g.vertices.map Nat.bits) (g.edges.map edgeBits) =
      ((hubFields g.vertices g.edges).1.map Nat.bits,(hubFields g.vertices g.edges).2) := by
  have a := select_map Nat.bits (dominant g.edges) (dominant (g.edges.map edgeBits))
    (fun x => by simp only [dominant,incidences_bits,List.length_map]) g.vertices
  have b := select_map Nat.bits (heavy g.edges) (heavy (g.edges.map edgeBits))
    (fun x => by simp only [heavy,incidences_bits,List.length_map]) g.vertices
  simp only [hubFields,a,b,List.isEmpty_map]
  split <;> rfl

private theorem paint_bits (hs : List ℕ) (rest : List (ℕ × ℕ)) (table : List (ℕ × Bool)) :
    paintFields (hs.map Nat.bits) (rest.map edgeBits) (table.map tableBits) ∘ Nat.bits =
      paintFields hs rest table := by
  funext x
  simp only [Function.comp_apply,paintFields,SmallRuntime.contains_fields,incidences_bits,
    lookupSide_bits]

/-- Bit fields in place of labels change neither the order nor the cost. -/
theorem run_bits (oracle : List Bool → List Bool × ℕ) (g : Encoded.Input)
    (draw : (s : ℕ) → FairBits.Word s) :
    runFields oracle (Prepared.ofInput g).vertices (Prepared.ofInput g).edges draw =
      ((OneCutRuntime.run oracle g draw).1.map (fun (order,bytes) => (order.map Nat.bits,bytes)),
        (OneCutRuntime.run oracle g draw).2) := by
  change runFields oracle (g.vertices.map Nat.bits) (g.edges.map edgeBits) draw = _
  simp only [runFields,OneCutRuntime.run,hub_bits,ask_bits,ask]
  cases (askFields oracle g.vertices g.edges (hubFields g.vertices g.edges).1).1 with
  | none => rfl
  | some table =>
    simp only [Option.map_some,restrictEdges_bits,cappedOrder_map,arrange_map,paint_bits,
      emitOrder_fields]

/-! ## The complete driver -/

/-- Read the input once, then search all orders or run the one cut algorithm. -/
def run (cap : ℕ) (oracle : List Bool → List Bool × ℕ)
    (draw : (s : ℕ) → FairBits.Word s) (bits : List Bool) : Option (List Bool) × ℕ :=
  let parsed := parse bits
  match parsed.1 with
  | none => (none,parsed.2+1)
  | some g =>
    let width := measure bits
    let branch := belowCutoff cap g.edges
    let handoff := parsed.2+width.2+branch.2+1
    if branch.1 then
      let result := SmallRuntime.runFields g.vertices g.edges width.1
      (some result.1,handoff+result.2)
    else
      let result := runFields oracle g.vertices g.edges draw
      (result.1.map Prod.snd,handoff+result.2)

theorem run_value (g : Encoded.Input) (cap : ℕ) (oracle : List Bool → List Bool × ℕ)
    (draw : (s : ℕ) → FairBits.Word s) :
    (run cap oracle draw g.bits).1 =
      if g.edges.length < cap then
        some (SmallRuntime.runFields (Prepared.ofInput g).vertices (Prepared.ofInput g).edges g.size).1
      else (OneCutRuntime.run oracle g draw).1.map Prod.snd := by
  have p := (parse_value_cost g).1
  have m : (measure g.bits).1 = g.size := congrArg Prod.fst (measure_spec g.bits)
  have b : (belowCutoff cap (Prepared.ofInput g).edges).1 = decide (g.edges.length < cap) := by
    rw [belowCutoff_value]
    simp [Prepared.ofInput]
  simp only [run,p,m,b,decide_eq_true_eq]
  by_cases h : g.edges.length < cap
  · simp only [if_pos h]
  · simp only [if_neg h,run_bits,Option.map_map]
    rfl

/-- The whole driver pays for reading the input, for the branch it takes, and
for one call of the cut solver. -/
theorem run_cost (g : Encoded.Input) (cap : ℕ) (oracle : List Bool → List Bool × ℕ)
    (draw : (s : ℕ) → FairBits.Word s) (nd : g.vertices.Nodup)
    (covers : ∀ v ∈ SmallSearch.vertexList g.edges, v ∈ g.vertices) (side : ℕ → Bool)
    (reply : ¬g.edges.length < cap →
      (oracle (g.restrict (keep (hubList g))).bits).1 = g.vertices.map side)
    (C : ℕ → ℕ) (mono : Monotone C) (bounded : ∀ bits, (oracle bits).2 ≤ C bits.length) :
    (run cap oracle draw g.bits).2 ≤ 8*g.size+5 +
      (if g.edges.length < cap then SmallRuntime.smallBound (2*cap) (g.size+1)
       else oneBound g.vertices.length g.size (C g.size)) := by
  have p := (parse_value_cost g).1
  have m : measure g.bits = (g.size,2*g.size+1) := measure_spec g.bits
  have b : (belowCutoff cap (Prepared.ofInput g).edges).1 = decide (g.edges.length < cap) := by
    rw [belowCutoff_value]
    simp [Prepared.ofInput]
  have overhead := handoff_cost g cap
  simp only [run,p,m,b,decide_eq_true_eq]
  by_cases h : g.edges.length < cap
  · rw [if_pos h,if_pos h]
    change _ + (SmallRuntime.runFields (g.vertices.map Nat.bits) _ g.size).2 ≤ _
    rw [show SmallRuntime.runFields (g.vertices.map Nat.bits) (Prepared.ofInput g).edges g.size = _ from SmallRuntime.runFields_bits g _]
    exact Nat.add_le_add (by simpa [Nat.add_assoc] using overhead)
      (SmallRuntime.run_cost g cap h.le nd covers)
  · rw [if_neg h,if_neg h,run_bits]
    exact Nat.add_le_add (by simpa [Nat.add_assoc] using overhead)
      (OneCutRuntime.run_cost oracle g draw side (reply h) C mono bounded)

/-- Below the cap the driver writes the best of all orders. -/
theorem small_value (g : Encoded.Input) (cap : ℕ) (oracle : List Bool → List Bool × ℕ)
    (draw : (s : ℕ) → FairBits.Word s) (nd : g.vertices.Nodup)
    (covers : ∀ v ∈ SmallSearch.vertexList g.edges, v ∈ g.vertices) (small : g.edges.length < cap) :
    (run cap oracle draw g.bits).1 =
      some (Encoded.Input.vertexFields (SmallSearch.appendIsolates g.edges g.vertices)) := by
  rw [run_value,if_pos small]
  change some (SmallRuntime.runFields (g.vertices.map Nat.bits) _ g.size).1 = _
  rw [show SmallRuntime.runFields (g.vertices.map Nat.bits) (Prepared.ofInput g).edges g.size = _ from SmallRuntime.runFields_bits g _,(SmallRuntime.run_correct g cap small.le nd covers).1]

variable {X : Type} [DecidableEq X] [Fintype X]
open Pseudolinear.Disk

omit [Fintype X] in
private theorem vertexList_map (label : X → ℕ) (inj : Function.Injective label)
    (es : List (Pair X)) :
    SmallSearch.vertexList (es.map fun e => (label e.1,label e.2)) =
      (SmallSearch.vertexList es).map label := by
  have h : (es.map (fun e => (label e.1,label e.2))).flatMap (fun e => [e.1,e.2]) =
      (es.flatMap (fun e => [e.1,e.2])).map label := by
    simp [List.flatMap_map,List.map_flatMap]
  simp only [SmallSearch.vertexList,h,List.dedup_map_of_injective inj]

/-- The answer to a small instance is an optimal convex order. -/
theorem small_optimal (es : List (Pair X))
    (label : X → ℕ) (labels : Function.Injective label) (g : Encoded.Input)
    (edgeLabels : g.edges = es.map fun e => (label e.1,label e.2)) (nd : g.vertices.Nodup)
    (covers : ∀ v ∈ SmallSearch.vertexList g.edges, v ∈ g.vertices)
    (oracle : List Bool → List Bool × ℕ) (draw : (s : ℕ) → FairBits.Word s)
    (cap : ℕ) (small : g.edges.length < cap) :
    outputScore g (run cap oracle draw g.bits).1 = opt convex (SmallSearch.edgeGraph es) := by
  have key (order : List X) :
      SmallSearch.listScore g.edges (order.map label) = SmallSearch.listScore es order := by
    rw [edgeLabels, LargeCandidates.listScore_map label labels]
  have orders : SmallSearch.orders g.edges = (SmallSearch.orders es).map (List.map label) := by
    simp only [edgeLabels, SmallSearch.orders, vertexList_map label labels, List.map_permutations]
  rw [small_value g cap oracle draw nd covers small,
    outputScore_serialized, SmallSearch.appendIsolates_score, ← SmallSearch.search_correct es]
  apply le_antisymm
  · have m := SmallSearch.search_mem g.edges
    rw [orders] at m
    obtain ⟨order, h, eq⟩ := List.mem_map.mp m
    rw [← eq, key]
    exact SmallSearch.search_best es order h
  · have m : (SmallSearch.search es).map label ∈ SmallSearch.orders g.edges := by
      rw [orders]
      exact List.mem_map_of_mem (SmallSearch.search_mem es)
    have h := SmallSearch.search_best g.edges _ m
    rwa [key] at h

/-- Below the cap the answer has at least half the crossings of every drawing. -/
theorem small_curve (es : List (Pair X))
    (label : X → ℕ) (labels : Function.Injective label) (g : Encoded.Input)
    (edgeLabels : g.edges = es.map fun e => (label e.1,label e.2)) (nd : g.vertices.Nodup)
    (covers : ∀ v ∈ SmallSearch.vertexList g.edges, v ∈ g.vertices)
    (oracle : List Bool → List Bool × ℕ) (draw : (s : ℕ) → FairBits.Word s)
    (cap : ℕ) (small : g.edges.length < cap) {arc : Fin es.length → unitInterval → Pt}
    (D : CurveDrawing (SmallSearch.edgeGraph es) arc) :
    Pseudolinear.arcTotal (SmallSearch.edgeGraph es) arc (fun _ => 1) ≤
      2 * (outputScore g (run cap oracle draw g.bits).1 : ℝ) := by
  rw [small_optimal es label labels g edgeLabels nd covers oracle draw cap small]
  exact D.total_le_opt.trans (by exact_mod_cast half_abstract _)

/-- From 10^13 edges on, the expected score of the written order is at least
11/25 of the crossings of every abstract order type. -/
theorem large_abstract {Ω : Type} [Fintype Ω]
    (es : List (Pair X)) (label : X → ℕ) (labels : Function.Injective label) (g : Encoded.Input)
    (edgeLabels : g.edges = es.map fun e => (label e.1,label e.2))
    (vertexLabels : g.vertices = List.ofFn (label ∘ (Fintype.equivFin X).symm))
    (O : Mass.CutOracle (Ω := Ω) (SmallSearch.edgeGraph es))
    (oracle : Ω → List Bool → List Bool × ℕ)
    (draw : FairBits.Word (FairBits.width (Fintype.card X).factorial) → (s : ℕ) → FairBits.Word s)
    (tape : ∀ w, draw w _ = w) (side : Ω → ℕ → Bool)
    (replies : ∀ ω, (oracle ω (g.restrict (keep (hubList g))).bits).1 = g.vertices.map (side ω))
    (lifted : ∀ ω x, side ω (label x) = O.run (Block.outsideEdges (SmallSearch.edgeGraph es)
      (fun v => label v ∈ hubList g)) ω x)
    (simple : Graph.Simple (SmallSearch.edgeGraph es)) (big : 10^13 ≤ es.length) :
    (11/25 : ℝ) * opt abstractOrders (SmallSearch.edgeGraph es) ≤
      seedMean O (fun ω =>
        (∑ w, (outputScore g (run (10^13) (oracle ω) (draw w) g.bits).1 : ℝ)) /
          (2:ℝ)^(FairBits.width (Fintype.card X).factorial)) := by
  obtain ⟨_,⟨t,-,-,rfl⟩,e⟩ := attained abstractOrders (SmallSearch.edgeGraph es)
  have h : ¬g.edges.length < 10^13 := by simpa [edgeLabels] using big
  have out (ω : Ω) (w) : (outputScore g (run (10^13) (oracle ω) (draw w) g.bits).1 : ℝ) =
      resultScore g (OneCutRuntime.run (oracle ω) g (draw w)).1 := by
    rw [run_value,if_neg h]
    have r := OneCutRuntime.run_value (oracle ω) g (draw w) (side ω) (replies ω)
    dsimp only at r
    rw [r]
    simp [resultScore,outputScore_serialized]
  rw [← e]
  simp only [out]
  exact run_approx g label labels es edgeLabels vertexLabels O oracle draw tape side replies
    lifted simple t.cross t.law big

/-- The same bound against every drawing in a disk with arbitrary supporting curves. -/
theorem large_curve {Ω : Type} [Fintype Ω]
    (es : List (Pair X)) (label : X → ℕ) (labels : Function.Injective label) (g : Encoded.Input)
    (edgeLabels : g.edges = es.map fun e => (label e.1,label e.2))
    (vertexLabels : g.vertices = List.ofFn (label ∘ (Fintype.equivFin X).symm))
    (O : Mass.CutOracle (Ω := Ω) (SmallSearch.edgeGraph es))
    (oracle : Ω → List Bool → List Bool × ℕ)
    (draw : FairBits.Word (FairBits.width (Fintype.card X).factorial) → (s : ℕ) → FairBits.Word s)
    (tape : ∀ w, draw w _ = w) (side : Ω → ℕ → Bool)
    (replies : ∀ ω, (oracle ω (g.restrict (keep (hubList g))).bits).1 = g.vertices.map (side ω))
    (lifted : ∀ ω x, side ω (label x) = O.run (Block.outsideEdges (SmallSearch.edgeGraph es)
      (fun v => label v ∈ hubList g)) ω x)
    (big : 10^13 ≤ es.length) {arc : Fin es.length → unitInterval → Pt}
    (D : CurveDrawing (SmallSearch.edgeGraph es) arc) :
    (11/25 : ℝ) * Pseudolinear.arcTotal (SmallSearch.edgeGraph es) arc (fun _ => 1) ≤
      seedMean O (fun ω =>
        (∑ w, (outputScore g (run (10^13) (oracle ω) (draw w) g.bits).1 : ℝ)) /
          (2:ℝ)^(FairBits.width (Fintype.card X).factorial)) :=
  (mul_le_mul_of_nonneg_left D.total_le_opt (by norm_num)).trans
    (large_abstract es label labels g edgeLabels vertexLabels O oracle draw tape side replies
      lifted D.simple big)

end MRCN.Split.OneCutEntry
