import MRCN.SmallRuntime

set_option autoImplicit false
namespace MRCN.Split.InputParser

/-- The parser retains label payloads as little-endian bit lists. -/
abbrev Field := List Bool

structure Prepared where
  vertices : List Field
  edges : List (Field × Field)

def Prepared.ofInput (g : Encoded.Input) : Prepared :=
  ⟨g.vertices.map Nat.bits, g.edges.map fun e => (e.1.bits,e.2.bits)⟩

/-- Read a unary prefix as one ticket per payload cell. -/
def readPrefix : List Bool → Option (List Unit × List Bool) × ℕ
  | [] => (none, 1)
  | false :: rest => (some ([],rest), 1)
  | true :: rest =>
    let p := readPrefix rest
    (p.1.map fun (q,tail) => (() :: q,tail), p.2 + 2)

theorem prefix_value (n : ℕ) (tail : List Bool) :
    readPrefix (List.replicate n true ++ false :: tail) =
      (some (List.replicate n (),tail), 2*n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, readPrefix, ih, Nat.mul_add]

/-- Copy one cell per prefix ticket, returning the unused input. -/
def payload : List Unit → List Bool → Option (Field × List Bool) × ℕ
  | [], bits => (some ([],bits), 1)
  | _ :: _, [] => (none, 1)
  | _ :: qs, b :: bs =>
    let p := payload qs bs
    (p.1.map fun (head,tail) => (b :: head,tail), p.2 + 2)

theorem payload_value (field tail : List Bool) :
    payload (List.replicate field.length ()) (field ++ tail) =
      (some (field,tail), 2*field.length+1) := by
  induction field with
  | nil => rfl
  | cons b bs ih => simp [List.replicate_succ, payload, ih, Nat.mul_add]

def readField (bits : List Bool) : Option (Field × List Bool) × ℕ :=
  let p := readPrefix bits
  match p.1 with
  | none => (none, p.2 + 1)
  | some (tickets,rest) =>
    let field := payload tickets rest
    (field.1, p.2 + field.2 + 1)

theorem readField_value (x : ℕ) (tail : List Bool) :
    readField (Encoded.Input.natField x ++ tail) =
      (some (x.bits,tail), 4*x.bits.length+3) := by
  simp [Encoded.Input.natField, List.append_assoc, readField, prefix_value, payload_value]
  omega

def readEdge (bits : List Bool) : Option ((Field × Field) × List Bool) × ℕ :=
  let a := readField bits
  match a.1 with
  | none => (none, a.2 + 1)
  | some (left,rest) =>
    let b := readField rest
    (b.1.map fun (right,tail) => ((left,right),tail), a.2+b.2+1)

theorem readEdge_value (a b : ℕ) (tail : List Bool) :
    readEdge (Encoded.Input.natField a ++ (Encoded.Input.natField b ++ tail)) =
      (some ((a.bits,b.bits),tail), 4*a.bits.length+4*b.bits.length+7) := by
  simp [readEdge, readField_value]
  omega

/-- The second cursor provides one fuel cell per record. The caller can share
the original input as this cursor, with no copy or numeric fuel counter. -/
def records {α : Type} (read : List Bool → Option (α × List Bool) × ℕ) :
    List Bool → List Bool → Option (List α × List Bool) × ℕ
  | _, [] => (none, 1)
  | _, false :: rest => (some ([],rest), 1)
  | [], true :: _ => (none, 1)
  | _ :: fuel, true :: bits =>
    let item := read bits
    match item.1 with
    | none => (none, item.2 + 1)
    | some (value,rest) =>
      let tail := records read fuel rest
      (tail.1.map fun (items,suffix) => (value :: items,suffix), item.2+tail.2+2)

theorem vertices_value (xs : List ℕ) (tail fuel : List Bool) (h : xs.length ≤ fuel.length) :
    (records readField fuel (Encoded.Input.vertexFields xs ++ tail)).1 =
      some (xs.map Nat.bits,tail) ∧
    (records readField fuel (Encoded.Input.vertexFields xs ++ tail)).2 ≤
      4 * (Encoded.Input.vertexFields xs).length := by
  induction xs generalizing fuel with
  | nil => simp [Encoded.Input.vertexFields, records]
  | cons x xs ih =>
    cases fuel with
    | nil => simp at h
    | cons b fuel =>
      have r := ih fuel (by simpa using h)
      rw [show Encoded.Input.vertexFields (x :: xs) ++ tail =
        true :: (Encoded.Input.natField x ++ (Encoded.Input.vertexFields xs ++ tail)) from
          by simp [Encoded.Input.vertexFields, List.append_assoc]]
      simp only [records, readField_value, r.1, Option.map_some, List.map_cons, true_and]
      simp only [Encoded.Input.vertexFields, List.length_cons, List.length_append,
        Encoded.Input.natField, List.length_replicate]
      omega

theorem edges_value (es : List (ℕ × ℕ)) (tail fuel : List Bool) (h : es.length ≤ fuel.length) :
    (records readEdge fuel (Encoded.Input.edgeFields es ++ tail)).1 =
      some (es.map (fun e => (e.1.bits,e.2.bits)),tail) ∧
    (records readEdge fuel (Encoded.Input.edgeFields es ++ tail)).2 ≤
      4 * (Encoded.Input.edgeFields es).length := by
  induction es generalizing fuel with
  | nil => simp [Encoded.Input.edgeFields, records]
  | cons e es ih =>
    cases fuel with
    | nil => simp at h
    | cons b fuel =>
      have r := ih fuel (by simpa using h)
      rw [show Encoded.Input.edgeFields (e :: es) ++ tail =
        true :: (Encoded.Input.natField e.1 ++ (Encoded.Input.natField e.2 ++
          (Encoded.Input.edgeFields es ++ tail))) from by simp [Encoded.Input.edgeFields, List.append_assoc]]
      simp only [records, readEdge_value, r.1, Option.map_some, List.map_cons, true_and]
      simp only [Encoded.Input.edgeFields, List.length_cons, List.length_append,
        Encoded.Input.natField, List.length_replicate]
      omega

/-- Supply the same original cursor as fuel to both record scans. -/
def parse (bits : List Bool) : Option Prepared × ℕ :=
  let v := records readField bits bits
  match v.1 with
  | none => (none,v.2+1)
  | some (vertices,rest) =>
    let e := records readEdge bits rest
    match e.1 with
    | some (edges,[]) => (some ⟨vertices,edges⟩, v.2+e.2+2)
    | _ => (none,v.2+e.2+2)

theorem parse_value_cost (g : Encoded.Input) :
    (parse g.bits).1 = some (Prepared.ofInput g) ∧ (parse g.bits).2 ≤ 4*g.size+2 := by
  have v := vertices_value g.vertices (Encoded.Input.edgeFields g.edges) g.bits g.counts_le_size.1
  have e := edges_value g.edges [] g.bits g.counts_le_size.2
  simp only [List.append_nil] at e
  change (records readField g.bits g.bits).1 = _ ∧ _ at v
  have hv := v.2
  change (records readField g.bits g.bits).2 ≤ _ at hv
  simp only [parse, v.1, e.1, Prepared.ofInput, true_and]
  have len : g.size = (Encoded.Input.vertexFields g.vertices).length +
      (Encoded.Input.edgeFields g.edges).length := by simp [Encoded.Input.size, Encoded.Input.bits]
  rw [len]
  omega

/-- Measure the input once using a unary tally for the structural word widths. -/
def measure : List Bool → ℕ × ℕ
  | [] => (0,1)
  | _ :: xs =>
    let tail := measure xs
    (tail.1+1,tail.2+2)

theorem measure_spec (bits : List Bool) : measure bits = (bits.length, 2*bits.length+1) := by
  induction bits with
  | nil => rfl
  | cons b bs ih => simp [measure, ih, Nat.mul_add]

/-- Run the small algorithm directly on the retained bit fields. -/
def runSmall (bits : List Bool) : Option (List Bool) × ℕ :=
  let parsed := parse bits
  match parsed.1 with
  | none => (none,parsed.2+1)
  | some g =>
    let width := measure bits
    let result := SmallRuntime.runFields g.vertices g.edges width.1
    (some result.1, parsed.2 + width.2 + result.2 + 1)

theorem runSmall_correct (g : Encoded.Input) (cap : ℕ) (hc : g.edges.length ≤ cap)
    (nd : g.vertices.Nodup) (covers : ∀ v ∈ SmallSearch.vertexList g.edges, v ∈ g.vertices) :
    (runSmall g.bits).1 =
      some (Encoded.Input.vertexFields (SmallSearch.appendIsolates g.edges g.vertices)) ∧
    (runSmall g.bits).2 ≤ SmallRuntime.smallBound (2*cap) (g.size+1) + 6*g.size+4 := by
  obtain ⟨hp,cp⟩ := parse_value_cost g
  obtain ⟨hr,cr⟩ := SmallRuntime.run_correct g cap hc nd covers
  simp only [runSmall, hp, measure_spec, Prepared.ofInput, SmallRuntime.runFields_bits, Encoded.Input.size] at *
  exact ⟨congrArg some hr, by omega⟩

end MRCN.Split.InputParser
