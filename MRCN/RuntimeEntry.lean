import MRCN.CutRuntime

set_option autoImplicit false
namespace MRCN.Split.RuntimeEntry

open ScorerRuntime InputParser CutRuntime LargeCandidates

def edgeBits (e : ℕ × ℕ) : Field × Field := (e.1.bits,e.2.bits)
def tableBits (e : ℕ × Bool) : Field × Bool := (e.1.bits,e.2)

theorem emitEdges_bits (es : List (ℕ × ℕ)) :
    emitEdges (es.map edgeBits) = emitEdges es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    simp [emitEdges,edgeBits,ih]

theorem restrictEdges_bits (rs : List ℕ) (es : List (ℕ × ℕ)) :
    restrictEdges (rs.map Nat.bits) (es.map edgeBits) =
      ((restrictEdges rs es).1.map edgeBits,(restrictEdges rs es).2) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    simp only [List.map_cons,edgeBits,restrictEdges,ih,SmallRuntime.contains_fields]
    split <;> rfl

theorem query_bits (g : Encoded.Input) (r : List ℕ) :
    queryFields (g.vertices.map Nat.bits) (g.edges.map edgeBits) (r.map Nat.bits) = query g r := by
  simp only [queryFields, restrictEdges_bits, emitOrder_fields, emitEdges_bits, query]

theorem reply_bits (vs : List ℕ) (bits : List Bool) :
    readReply (vs.map Nat.bits) bits = ((readReply vs bits).1.map (List.map tableBits),(readReply vs bits).2) := by
  induction vs generalizing bits with
  | nil => cases bits <;> rfl
  | cons x xs ih =>
    cases bits with
    | nil => rfl
    | cons a as =>
      simp only [List.map_cons,readReply,ih]
      cases (readReply xs as).1 <;> rfl

theorem lookupSide_bits (x : ℕ) (table : List (ℕ × Bool)) :
    lookupSide x.bits (table.map tableBits) = lookupSide x table := by
  induction table with
  | nil => rfl
  | cons e es ih => rcases e with ⟨v,b⟩; simp [lookupSide,tableBits,ih]

theorem ask_bits (oracle : List Bool → List Bool × ℕ) (g : Encoded.Input) (r : List ℕ) :
    askFields oracle (g.vertices.map Nat.bits) (g.edges.map edgeBits) (r.map Nat.bits) =
      ((ask oracle g r).1.map (List.map tableBits),(ask oracle g r).2) := by
  simp only [askFields,query_bits,reply_bits]
  rfl

theorem incidences_bits (es : List (ℕ × ℕ)) (x : ℕ) :
    incidences x.bits (es.map edgeBits) = incidences x es := by
  induction es with
  | nil => rfl
  | cons e es ih => rcases e with ⟨a,b⟩; simp [incidences,edgeBits,ih]

private theorem replace_map {α β : Type} (f : α → β) (x : α) (k : ℕ) (xs : List α) :
    PermutationOrder.replace (f x) k (xs.map f) =
      ((PermutationOrder.replace x k xs).1.map (fun (y,ys) => (f y,ys.map f)),
        (PermutationOrder.replace x k xs).2) := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons y ys ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [List.map_cons,PermutationOrder.replace,ih]
      cases (PermutationOrder.replace x k ys).1 <;> rfl

private theorem swapHead_map {α β : Type} (f : α → β) (k : ℕ) (xs : List α) :
    PermutationOrder.swapHead k (xs.map f) =
      ((PermutationOrder.swapHead k xs).1.map f,(PermutationOrder.swapHead k xs).2) := by
  cases xs with
  | nil => cases k <;> rfl
  | cons x xs =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [List.map_cons,PermutationOrder.swapHead,replace_map]
      cases (PermutationOrder.replace x k xs).1 <;> rfl

private theorem assemble_map {α β : Type} (f : α → β) (w : ℕ) (xs : List α)
    (ds : List (FairBits.Word w)) :
    PermutationOrder.assemble w (xs.map f) ds =
      ((PermutationOrder.assemble w xs ds).1.map f,(PermutationOrder.assemble w xs ds).2) := by
  induction xs generalizing ds with
  | nil => rfl
  | cons x xs ih =>
    cases ds with
    | nil => rfl
    | cons d ds =>
      simp only [List.map_cons,PermutationOrder.assemble,ih]
      have h := swapHead_map f (PermutationOrder.position w d).1
        (x :: (PermutationOrder.assemble w xs ds).1)
      simp only [List.map_cons] at h
      rw [h]

theorem cappedOrder_map {α β : Type} (f : α → β) (xs : List α)
    (draw : (s : ℕ) → FairBits.Word s) :
    PermutationOrder.cappedOrder (xs.map f) draw =
      ((PermutationOrder.cappedOrder xs draw).1.map f,(PermutationOrder.cappedOrder xs draw).2) := by
  simp only [PermutationOrder.cappedOrder,List.length_map]
  let s := (PermutationRuntime.samplerWidth xs.length).1
  have h :
      PermutationOrder.sampleOrder (xs.map f) s (draw s) =
        ((PermutationOrder.sampleOrder xs s (draw s)).1.map f,
          (PermutationOrder.sampleOrder xs s (draw s)).2) := by
    simp only [PermutationOrder.sampleOrder,List.length_map]
    cases (PermutationRuntime.drawDigits xs.length s (draw s)).1 <;> simp [assemble_map]
  rw [List.length_map]
  rw [h]

/-- Decide the strict cutoff using a structural countdown. Stops at the
shorter of the cutoff and the supplied edge list. -/
def belowCutoff {α : Type} : ℕ → List α → BitScorer.Pulse
  | 0, _ => (false,1)
  | _+1, [] => (true,1)
  | cap+1, _ :: xs =>
    let tail := belowCutoff cap xs
    (tail.1, tail.2+2)

theorem belowCutoff_value {α : Type} (cap : ℕ) (xs : List α) :
    (belowCutoff cap xs).1 = decide (xs.length < cap) := by
  induction cap generalizing xs with
  | zero => simp [belowCutoff]
  | succ cap ih => cases xs <;> simp [belowCutoff,ih]

theorem belowCutoff_cost {α : Type} (cap : ℕ) (xs : List α) :
    (belowCutoff cap xs).2 ≤ 2*xs.length+1 := by
  induction cap generalizing xs with
  | zero => simp [belowCutoff]
  | succ cap ih =>
    cases xs with
    | nil => simp [belowCutoff]
    | cons x xs => have h := ih xs; simp [belowCutoff,Nat.mul_add]; omega

theorem handoff_cost (g : Encoded.Input) (cap : ℕ) :
    (parse g.bits).2 + 2*g.size+1 + (belowCutoff cap (Prepared.ofInput g).edges).2+1 ≤ 8*g.size+5 := by
  have p := (parse_value_cost g).2
  have e := belowCutoff_cost cap (Prepared.ofInput g).edges
  have len : (Prepared.ofInput g).edges.length = g.edges.length := List.length_map _
  rw [len] at e
  have m := g.counts_le_size.2
  omega

/-- Read the serialized result as a vertex order and evaluate its score.
This observable is only used to state correctness of the returned bits. -/
def outputScore (g : Encoded.Input) (result : Option (List Bool)) : ℕ :=
  match result with
  | none => 0
  | some bits =>
    match (records readField bits bits).1 with
    | some (order,[]) => SmallSearch.listScore (g.edges.map edgeBits) order
    | _ => 0

theorem outputScore_serialized (g : Encoded.Input) (order : List ℕ) :
    outputScore g (some (Encoded.Input.vertexFields order)) =
      SmallSearch.listScore g.edges order := by
  have h := (vertices_value order [] (Encoded.Input.vertexFields order)
    (Encoded.Input.vertexFields_length order)).1
  rw [List.append_nil] at h
  simp only [outputScore,h]
  exact listScore_map Nat.bits bits_injective g.edges order

end MRCN.Split.RuntimeEntry
