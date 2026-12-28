import MRCN.LargeCandidates
import MRCN.PermutationOrder

set_option autoImplicit false
namespace MRCN.Split.CutRuntime

open ScorerRuntime
open LabelBits (field)

/-- Copy a tagged graph's edge fields with the same length-prefix encoding used
on input. Charge the length scans, prefix and payload copies, and tags. -/
def emitEdges {α : Type} [LabelBits α] : List (α × α) → List Bool × ℕ
  | [] => ([false],1)
  | (a,b) :: es =>
    let tail := emitEdges es
    let x := field a
    let y := field b
    (true :: ((List.replicate x.length true ++ false :: x) ++
      (List.replicate y.length true ++ false :: y) ++ tail.1),
      tail.2+5*x.length+5*y.length+6)

theorem emitEdges_value (es : List (ℕ × ℕ)) : (emitEdges es).1 = Encoded.Input.edgeFields es := by
  induction es with
  | nil => rfl
  | cons e es ih => obtain ⟨a,b⟩ := e; simp [emitEdges, Encoded.Input.edgeFields, Encoded.Input.natField,ih]

theorem emitEdges_cost (es : List (ℕ × ℕ)) : (emitEdges es).2 ≤ 3*(emitEdges es).1.length := by
  induction es with
  | nil => decide
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    simp only [emitEdges, field_nat, List.length_cons, List.length_append,
      List.length_replicate]
    omega

/-- Label comparisons use the same field representation as rank preparation. -/
def restrictEdges {α : Type} [LabelBits α] (reserve : List α) : List (α × α) → List (α × α) × ℕ
  | [] => ([],1)
  | e :: es =>
    let a := SmallRuntime.contains e.1 reserve
    let b := SmallRuntime.contains e.2 reserve
    let tail := restrictEdges reserve es
    (if a.1 || b.1 then tail.1 else e :: tail.1, a.2+b.2+tail.2+3)

def keep (reserve : List ℕ) (e : ℕ × ℕ) : Bool := decide (e.1 ∉ reserve ∧ e.2 ∉ reserve)

theorem restrictEdges_value (reserve : List ℕ) (es : List (ℕ × ℕ)) :
    (restrictEdges reserve es).1 = es.filter (keep reserve) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases a : e.1 ∈ reserve <;> by_cases b : e.2 ∈ reserve <;>
      simp [restrictEdges, keep, ih, SmallRuntime.contains_spec, a,b]

theorem restrictEdges_cost (reserve : List ℕ) (es : List (ℕ × ℕ)) (R W : ℕ)
    (hr : reserve.length ≤ R) (h : ∀ e ∈ es, e.1.bits.length+1 ≤ W ∧ e.2.bits.length+1 ≤ W) :
    (restrictEdges reserve es).2 ≤ 1+es.length*(5+2*R*(8*W+1)) := by
  induction es with
  | nil => simp [restrictEdges]
  | cons e es ih =>
    have ⟨a,b⟩ := h e List.mem_cons_self
    have r₁ : (SmallRuntime.contains e.1 reserve).2 ≤ 1+R*(8*W+1) :=
      (SmallRuntime.contains_cost _ _).trans (by gcongr)
    have r₂ : (SmallRuntime.contains e.2 reserve).2 ≤ 1+R*(8*W+1) :=
      (SmallRuntime.contains_cost _ _).trans (by gcongr)
    have tail := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    simp only [Nat.mul_assoc] at tail
    simp only [restrictEdges,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    omega

def queryFields {α : Type} [LabelBits α] (vs : List α) (es : List (α × α)) (reserve : List α) :
    List Bool × ℕ :=
  let restriction := restrictEdges reserve es
  let vertices := emitOrder vs
  let edges := emitEdges restriction.1
  (vertices.1 ++ edges.1, restriction.2 + vertices.2 + edges.2 + 2*vertices.1.length + 2)

def query (g : Encoded.Input) (reserve : List ℕ) : List Bool × ℕ :=
  queryFields g.vertices g.edges reserve

theorem query_value (g : Encoded.Input) (reserve : List ℕ) :
    (query g reserve).1 = (g.restrict (keep reserve)).bits := by
  simp [query, queryFields, emitOrder_value, emitEdges_value, restrictEdges_value, Encoded.Input.bits, Encoded.Input.restrict]

abbrev Table := List (ℕ × Bool)

/-- Check response length while attaching each reply bit to its input vertex. -/
def readReply {α : Type} : List α → List Bool → Option (List (α × Bool)) × ℕ
  | [], [] => (some [],1)
  | [], _ :: _ | _ :: _, [] => (none,1)
  | v :: vs, b :: bs =>
    let tail := readReply vs bs
    (tail.1.map ((v,b) :: ·),tail.2+3)

theorem reply_value (vs : List ℕ) (side : ℕ → Bool) :
    readReply vs (vs.map side) = (some (vs.map fun v => (v,side v)),3*vs.length+1) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [readReply,ih,Nat.mul_add]

theorem reply_cost (vs : List ℕ) (bs : List Bool) :
    (readReply vs bs).2 ≤ 3*vs.length+1 := by
  induction vs generalizing bs with
  | nil => cases bs <;> simp [readReply]
  | cons v vs ih =>
    cases bs with
    | nil => simp [readReply]
    | cons b bs => have h := ih bs; simp [readReply,Nat.mul_add]; omega

def lookupSide {α : Type} [LabelBits α] (v : α) : List (α × Bool) → BitScorer.Pulse
  | [] => (false,1)
  | (x,b) :: tail =>
    let eq := eqFields (field v) (field x)
    if eq.1 then (b,eq.2+1)
    else
      let r := lookupSide v tail
      (r.1, eq.2+r.2+1)

theorem lookupSide_value (v : ℕ) (vs : List ℕ) (side : ℕ → Bool) (h : v ∈ vs) :
    (lookupSide v (vs.map fun x => (x,side x))).1 = side v := by
  induction vs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases e : v = x
    · subst x
      simp [lookupSide,eqFields_spec]
    · have t : (eqFields v.bits x.bits).1 ≠ true :=
        fun a => e (bits_injective ((eqFields_spec _ _).mp a))
      have hx : v ∈ xs := by simpa [e] using h
      simp [lookupSide,t,ih hx]

theorem lookupSide_cost (v : ℕ) (table : Table) :
    (lookupSide v table).2 ≤ 1+table.length*(8*(v.bits.length+1)+1) := by
  induction table with
  | nil => simp [lookupSide]
  | cons e es ih =>
    obtain ⟨x,b⟩ := e
    have test := eqFields_cost v.bits x.bits
    cases c : (eqFields v.bits x.bits).1 <;> simp [lookupSide,c,Nat.add_mul] <;> omega

/-- The solver returns response bits in the query's unchanged vertex order.
Its charge is recorded separately from the deterministic interface work. -/
def askFields {α : Type} [LabelBits α] (oracle : List Bool → List Bool × ℕ)
    (vs : List α) (es : List (α × α)) (reserve : List α) : Option (List (α × Bool)) × ℕ :=
  let request := queryFields vs es reserve
  let answer := oracle request.1
  let parsed := readReply vs answer.1
  (parsed.1, request.2+answer.2+parsed.2+2)

def ask (oracle : List Bool → List Bool × ℕ) (g : Encoded.Input) (reserve : List ℕ) :
    Option Table × ℕ :=
  askFields oracle g.vertices g.edges reserve

theorem ask_value (oracle : List Bool → List Bool × ℕ) (g : Encoded.Input) (reserve : List ℕ)
    (side : ℕ → Bool)
    (reply : (oracle (g.restrict (keep reserve)).bits).1 = g.vertices.map side) :
    (ask oracle g reserve).1 = some (g.vertices.map fun v => (v,side v)) := by
  simp [ask,askFields,show queryFields g.vertices g.edges reserve = query g reserve from rfl,
    query_value,reply,reply_value]

/-- The number of edges at a vertex, charging the two field matches per edge.
Repeated incidences are counted individually, as in Mass.hit. -/
def incidences {α : Type} [LabelBits α] (x : α) : List (α × α) → ℕ × ℕ
  | [] => (0,1)
  | (a,b) :: es =>
    let p := eqFields (field x) (field a)
    let q := eqFields (field x) (field b)
    let tail := incidences x es
    (p.1.toNat + q.1.toNat + tail.1, p.2+q.2+tail.2+3)

private theorem match_eq (x a : ℕ) : (eqFields x.bits a.bits).1 = decide (a = x) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, eqFields_spec]
  exact bits_injective.eq_iff.trans eq_comm

theorem incidences_cost (x : ℕ) (es : List (ℕ × ℕ)) :
    (incidences x es).2 ≤ 1+es.length*(16*(x.bits.length+1)+3) := by
  induction es with
  | nil => simp [incidences]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    have p := eqFields_cost x.bits a.bits
    have q := eqFields_cost x.bits b.bits
    simp [incidences,Nat.add_mul]
    omega

theorem incidences_length (x : ℕ) (es : List (ℕ × ℕ)) :
    (incidences x es).1 ≤ 2*es.length := by
  induction es with
  | nil => simp [incidences]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    have one (c : Bool) : c.toNat ≤ 1 := by cases c <;> decide
    have p := one (eqFields x.bits a.bits).1
    have q := one (eqFields x.bits b.bits).1
    simp [incidences]
    omega

noncomputable section

theorem incidence_transport {α : Type} (label : α → ℕ) (inj : Function.Injective label)
    (es : List (Pair α)) (x : α) :
    ((incidences (label x) (es.map fun e => (label e.1,label e.2))).1 : ℝ) =
      Mass.deg (SmallSearch.edgeGraph es) x := by
  classical
  induction es with
  | nil => simp [incidences,Mass.deg]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    simp only [List.map_cons,incidences,field_nat,match_eq,Nat.cast_add,ih,Mass.deg,List.length_cons]
    rw [Fin.sum_univ_succ]
    change _ = Mass.hit x (a,b) + ∑ i : Fin es.length, Mass.hit x (SmallSearch.edgeGraph es i)
    by_cases ha : a = x <;> by_cases hb : b = x <;> simp [Mass.hit,mark,inj.eq_iff,ha,hb]

end

noncomputable section

def resultScore (g : Encoded.Input) (result : Option (List ℕ × List Bool)) : ℝ :=
  result.elim 0 fun p => SmallSearch.listScore g.edges p.1

end
end MRCN.Split.CutRuntime
