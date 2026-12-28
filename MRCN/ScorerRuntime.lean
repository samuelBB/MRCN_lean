import MRCN.BitScorer
import MRCN.EncodedCost

set_option autoImplicit false
namespace MRCN.Split.ScorerRuntime

open FairBits BitScorer

/-! The cost components are proof instrumentation for bit-cell and list operations.
Input labels stand for binary fields already made available to the scorer. -/

class LabelBits (α : Type) where
  field : α → List Bool

instance : LabelBits ℕ := ⟨Nat.bits⟩
instance : LabelBits (List Bool) := ⟨id⟩

open LabelBits (field)

@[simp] theorem field_nat (x : ℕ) : field x = x.bits := rfl
@[simp] theorem field_bits (xs : List Bool) : field xs = xs := rfl

private def fromBits : List Bool → ℕ
  | [] => 0
  | b :: bs => Nat.bit b (fromBits bs)

private theorem fromBits_bits (x : ℕ) : fromBits x.bits = x := by
  induction x using Nat.binaryRec' with
  | zero => simp [fromBits]
  | bit b n hn ih => rw [Nat.bits_append_bit _ _ hn, fromBits, ih]

theorem bits_injective : Function.Injective Nat.bits := by
  intro x y h
  simpa only [fromBits_bits] using congrArg fromBits h

/-- Compare already available bit fields, charging list tests, reads and bit comparisons. -/
def eqFields : List Bool → List Bool → Pulse
  | [], [] => (true, 8)
  | [], _ :: _ | _ :: _, [] => (false, 8)
  | a :: as, b :: bs =>
    if a = b then
      let tail := eqFields as bs
      (tail.1, tail.2 + 8)
    else (false, 8)

theorem eqFields_spec (xs ys : List Bool) :
    (eqFields xs ys).1 = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [eqFields]
  | cons a as ih =>
    cases ys with
    | nil => simp [eqFields]
    | cons b bs => by_cases h : a = b <;> simp [eqFields, h, ih]

theorem eqFields_cost (xs ys : List Bool) :
    (eqFields xs ys).2 ≤ 8 * (xs.length + 1) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [eqFields]
  | cons a as ih =>
    cases ys with
    | nil => simp [eqFields]
    | cons b bs =>
      have bound := ih bs
      by_cases h : a = b <;> simp [eqFields, h] <;> omega

/-- The labels stand for their available binary fields. The result is the first
matching position, or the length on a miss, computed by word increments. -/
def lookup {α : Type} [LabelBits α] (w : ℕ) (x : α) : List α → Word w × ℕ
  | [] => (encode w 0, w + 1)
  | y :: ys =>
    let test := eqFields (field x) (field y)
    if test.1 then (encode w 0, test.2 + w + 1)
    else
      let rest := lookup w x ys
      let next := inc w rest.1
      (next.1, test.2 + rest.2 + next.2 + 1)

theorem lookup_value (w x : ℕ) (order : List ℕ) (h : order.length < 2^w) :
    value w (lookup w x order).1 = order.idxOf x := by
  induction order with
  | nil => simpa [lookup] using value_encode w 0 (by positivity)
  | cons y ys ih =>
    have hs : ys.length + 1 < 2^w := h
    have ht := ih (by omega)
    have hb : ys.idxOf x ≤ ys.length := List.idxOf_le_length
    by_cases e : x = y
    · have t : (eqFields x.bits y.bits).1 = true := (eqFields_spec _ _).2 (congrArg Nat.bits e)
      subst y
      simpa [lookup, show field x = x.bits from rfl, t] using value_encode w 0 (by positivity)
    · have t : (eqFields x.bits y.bits).1 = false := by
        cases he : (eqFields x.bits y.bits).1
        · rfl
        · exact (e (bits_injective ((eqFields_spec _ _).1 he))).elim
      have room : value w (lookup w x ys).1 + 1 < 2^w := by rw [ht]; omega
      simp only [lookup, show field x = x.bits from rfl, show field y = y.bits from rfl, t, Bool.false_eq_true, if_false, inc_value _ _ room, ht]
      exact (List.idxOf_cons_ne ys (Ne.symm e)).symm

theorem lookup_cost (w x : ℕ) (order : List ℕ) :
    (lookup w x order).2 ≤ w + 1 + order.length * (8 * (x.bits.length + 1) + w + 1) := by
  induction order with
  | nil => simp [lookup]
  | cons y ys ih =>
    have test := eqFields_cost x.bits y.bits
    have step := inc_cost w (lookup w x ys).1
    cases e : (eqFields x.bits y.bits).1 <;>
      simp [lookup, show field x = x.bits from rfl, show field y = y.bits from rfl, e, Nat.add_mul] <;> omega

def prepare {α : Type} [LabelBits α] (w : ℕ) (order : List α) : List (α × α) → List (Word w × Word w) × ℕ
  | [] => ([], 1)
  | e :: es =>
    let a := lookup w e.1 order
    let b := lookup w e.2 order
    let rest := prepare w order es
    ((a.1, b.1) :: rest.1, a.2 + b.2 + rest.2 + 2)

theorem prepare_length (w : ℕ) (order : List ℕ) (edges : List (ℕ × ℕ)) :
    (prepare w order edges).1.length = edges.length := by
  induction edges with
  | nil => rfl
  | cons e es ih => simp [prepare, ih]

theorem prepare_value (w : ℕ) (order : List ℕ) (edges : List (ℕ × ℕ))
    (h : order.length < 2^w) :
    (prepare w order edges).1.map (fun e => (value w e.1, value w e.2)) =
      SmallSearch.rankEdges edges order := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    rw [SmallSearch.rankEdges, List.map_cons]
    simp only [prepare, List.map_cons, lookup_value _ _ _ h, ih]
    rfl

theorem prepare_cost (w B : ℕ) (order : List ℕ) (edges : List (ℕ × ℕ))
    (h : ∀ e ∈ edges, e.1.bits.length ≤ B ∧ e.2.bits.length ≤ B) :
    (prepare w order edges).2 ≤
      1 + edges.length * (2 * (w + 1 + order.length * (8 * (B + 1) + w + 1)) + 2) := by
  induction edges with
  | nil => simp [prepare]
  | cons e es ih =>
    obtain ⟨ha,hb⟩ := h e List.mem_cons_self
    have a : (lookup w e.1 order).2 ≤ w + 1 + order.length * (8 * (B + 1) + w + 1) :=
      (lookup_cost w e.1 order).trans (by gcongr)
    have b : (lookup w e.2 order).2 ≤ w + 1 + order.length * (8 * (B + 1) + w + 1) :=
      (lookup_cost w e.2 order).trans (by gcongr)
    have rest := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    simp only [prepare, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Enumerate a row of crossing tests. Its cost field counts traversal and pulse
construction. The crossing gates themselves are charged by the pulse. -/
def row {w : ℕ} (e : Word w × Word w) : List (Word w × Word w) → List Pulse × ℕ
  | [] => ([], 1)
  | f :: fs =>
    let tail := row e fs
    (crosses e.1 e.2 f.1 f.2 :: tail.1, tail.2 + 2)

theorem row_spec {w : ℕ} (e : Word w × Word w) (fs : List (Word w × Word w)) :
    (row e fs).1 = fs.map (fun f => crosses e.1 e.2 f.1 f.2) ∧
      (row e fs).2 = 2 * fs.length + 1 := by
  induction fs with
  | nil => simp [row]
  | cons f fs ih => simp [row, ih.1, ih.2, Nat.mul_add]

/-- Traverse all ordered pairs, including the cost of linking the rows. -/
def walk {w : ℕ} (ys : List (Word w × Word w)) :
    List (Word w × Word w) → List Pulse × ℕ
  | [] => ([], 1)
  | e :: es =>
    let here := row e ys
    let tail := walk ys es
    (here.1 ++ tail.1, here.2 + tail.2 + 2 * ys.length + 2)

theorem walk_spec {w : ℕ} (xs ys : List (Word w × Word w)) :
    (walk ys xs).1 = xs.flatMap (fun e => ys.map (fun f => crosses e.1 e.2 f.1 f.2)) ∧
      (walk ys xs).2 = 1 + xs.length * (4 * ys.length + 3) := by
  induction xs with
  | nil => simp [walk]
  | cons e es ih => simp [walk, (row_spec e ys).1, (row_spec e ys).2, ih.1, ih.2, Nat.add_mul]; omega

def score {α : Type} [LabelBits α] (w k : ℕ) (order : List α) (edges : List (α × α)) : Word k × ℕ :=
  let ranks := prepare w order edges
  let tests := walk ranks.1 ranks.1
  let count := counter (k+1) tests.1
  (count.1.2, ranks.2 + tests.2 + count.2 + 1)

private theorem sum_flags (xs ys : List (ℕ × ℕ)) :
    ((ys.flatMap fun e => xs.map fun f => crossRanks e.1 e.2 f.1 f.2).map Bool.toNat).sum =
      (ys.map fun e => (xs.map fun f => (crossRanks e.1 e.2 f.1 f.2).toNat).sum).sum := by
  induction ys with
  | nil => rfl
  | cons e es ih => simp [List.map_map, Function.comp_def, ih]

theorem score_value (w k : ℕ) (order : List ℕ) (edges : List (ℕ × ℕ))
    (hr : order.length < 2^w) (hc : edges.length^2 < 2^(k+1)) :
    value k (score w k order edges).1 = SmallSearch.listScore edges order := by
  let xs := (prepare w order edges).1
  have hlen : xs.length = edges.length := prepare_length _ _ _
  have ht : (walk xs xs).1 = pulses xs := (walk_spec xs xs).1
  have hword := scored_value (k+1) xs (by rwa [hlen])
  rw [prepare_value _ _ _ hr] at hword
  change value k (counter (k+1) (walk xs xs).1).1.2 = _
  rw [ht]
  change value k (scored (k+1) xs).1.2 = _
  rw [value] at hword
  have hlow := (scored (k+1) xs).1.1.isLt
  have heq : SmallSearch.listScore edges order =
      ((SmallSearch.crossingFlags (SmallSearch.rankEdges edges order)).map Bool.toNat).sum / 2 := by
    simp only [SmallSearch.listScore, SmallSearch.crossingFlags, sum_flags]
  omega

theorem score_cost (w k B : ℕ) (order : List ℕ) (edges : List (ℕ × ℕ))
    (h : ∀ e ∈ edges, e.1.bits.length ≤ B ∧ e.2.bits.length ≤ B) :
    (score w k order edges).2 ≤
      (1 + edges.length * (2 * (w + 1 + order.length * (8 * (B + 1) + w + 1)) + 2)) +
      (1 + edges.length * (4 * edges.length + 3)) +
      (k + 1 + edges.length^2 * (384 * w + 47 + (k + 1) + 1)) + 1 := by
  let xs := (prepare w order edges).1
  have hlen : xs.length = edges.length := prepare_length _ _ _
  have ht : (walk xs xs).1 = pulses xs := (walk_spec xs xs).1
  have hw := (walk_spec xs xs).2
  have hs := scored_cost (k+1) xs
  have hp := prepare_cost w B order edges h
  change (prepare w order edges).2 + (walk xs xs).2 + (counter (k+1) (walk xs xs).1).2 + 1 ≤ _
  rw [ht, hw, hlen]
  change (prepare w order edges).2 + _ + (scored (k+1) xs).2 + 1 ≤ _
  rw [hlen] at hs
  omega

/-- Write the tagged order from available label fields. Charge the length
scan, unary prefix, copies and record tags. -/
def emitOrder {α : Type} [LabelBits α] : List α → List Bool × ℕ
  | [] => ([false], 1)
  | x :: xs =>
    let bits := field x
    let rest := emitOrder xs
    (true :: (List.replicate bits.length true ++ false :: (bits ++ rest.1)),
      5 * bits.length + rest.2 + 4)

theorem emitOrder_value (order : List ℕ) : (emitOrder order).1 = Encoded.Input.vertexFields order := by
  induction order with
  | nil => rfl
  | cons x xs ih => simp [emitOrder, Encoded.Input.vertexFields, Encoded.Input.natField, ih]

theorem emitOrder_bound (order : List ℕ) : (emitOrder order).2 ≤ 3 * (emitOrder order).1.length := by
  induction order with
  | nil => decide
  | cons x xs ih =>
    simp only [emitOrder, List.length_cons, List.length_append, List.length_replicate]
    omega

theorem emitOrder_cost (g : Encoded.Input) (order : List ℕ) (perm : order.Perm g.vertices) :
    (emitOrder order).2 ≤ 3 * g.size := by
  apply (emitOrder_bound order).trans
  rw [emitOrder_value]
  exact Nat.mul_le_mul_left _ (g.order_output_size order perm)

theorem edge_label_size (g : Encoded.Input) (e : ℕ × ℕ) (he : e ∈ g.edges) :
    e.1.bits.length ≤ g.size ∧ e.2.bits.length ≤ g.size := by
  suffices bound : ∀ es : List (ℕ × ℕ), e ∈ es →
      e.1.bits.length ≤ (Encoded.Input.edgeFields es).length ∧
      e.2.bits.length ≤ (Encoded.Input.edgeFields es).length by
    obtain ⟨a,b⟩ := bound g.edges he
    simp only [Encoded.Input.size, Encoded.Input.bits, List.length_append]
    omega
  intro es
  induction es with
  | nil => simp
  | cons f fs ih =>
    intro mem
    simp only [Encoded.Input.edgeFields, Encoded.Input.natField, List.length_cons,
      List.length_append, List.length_replicate]
    rcases List.mem_cons.mp mem with rfl | h
    · omega
    · obtain ⟨a,b⟩ := ih h
      omega

/-- A candidate order may omit isolates. The widths depend on the input size
and are sufficient even for a lookup that returns the length on a miss. -/
theorem candidate_correct (g : Encoded.Input) (order : List ℕ) (h : order.length ≤ g.size) :
    value (2 * (g.size + 1)) (score (g.size + 1) (2 * (g.size + 1)) order g.edges).1 =
      SmallSearch.listScore g.edges order := by
  have hw : g.size < 2^(g.size + 1) :=
    g.size.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have hm := g.counts_le_size.2.trans_lt hw
  apply score_value _ _ _ _ (h.trans_lt hw)
  rw [pow_two]
  refine (Nat.mul_lt_mul_of_lt_of_lt hm hm).trans_le ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem candidate_cost (g : Encoded.Input) (order : List ℕ) (h : order.length ≤ g.size) :
    (score (g.size + 1) (2 * (g.size + 1)) order g.edges).2 ≤ 500 * (g.size + 1)^3 := by
  let W := g.size + 1
  have hm : g.edges.length ≤ W := g.counts_le_size.2.trans (Nat.le_succ _)
  have hn : order.length ≤ W := h.trans (Nat.le_succ _)
  have hW : 1 ≤ W := Nat.succ_pos _
  have h₂ : W ≤ W^2 := by simpa using (Nat.pow_le_pow_right hW (show 1 ≤ 2 by decide))
  have h₃ : W^2 ≤ W^3 := Nat.pow_le_pow_right hW (by decide)
  apply (score_cost W (2*W) g.size order g.edges (edge_label_size g)).trans
  change 1 + g.edges.length * (2 * (W + 1 + order.length * (8 * W + W + 1)) + 2) +
      (1 + g.edges.length * (4 * g.edges.length + 3)) +
      (2 * W + 1 + g.edges.length^2 * (384 * W + 47 + (2 * W + 1) + 1)) + 1 ≤ 500 * W^3
  calc
    _ ≤ 1 + W * (2 * (W + 1 + W * (8 * W + W + 1)) + 2) +
          (1 + W * (4 * W + 3)) + (2 * W + 1 + W^2 * (384 * W + 47 + (2 * W + 1) + 1)) + 1 := by
      gcongr
    _ ≤ _ := by nlinarith only [hW, h₂, h₃]

/-- Sum the scoring charges over supplied candidates, with multiplicity. -/
def batchCharge (g : Encoded.Input) (orders : List (List ℕ)) : ℕ :=
  (orders.map fun order => (score (g.size+1) (2*(g.size+1)) order g.edges).2).sum

theorem batch_cost (g : Encoded.Input) (orders : List (List ℕ))
    (h : ∀ order ∈ orders, order.length ≤ g.size) :
    batchCharge g orders ≤ orders.length * (500 * (g.size+1)^3) := by
  induction orders with
  | nil => simp [batchCharge]
  | cons order orders ih =>
    have one := candidate_cost g order (h order List.mem_cons_self)
    have rest := ih (fun o ho => h o (List.mem_cons_of_mem _ ho))
    simp only [batchCharge, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add one rest |>.trans (Nat.le_of_eq (Nat.add_comm _ _))

theorem small_batch_cost (g : Encoded.Input) (cap : ℕ) (hc : g.edges.length ≤ cap)
    (covers : ∀ x ∈ SmallSearch.vertexList g.edges, x ∈ g.vertices) :
    batchCharge g (SmallSearch.orders g.edges) ≤ (2*cap).factorial * (500 * (g.size+1)^3) := by
  have hv : (SmallSearch.vertexList g.edges).length ≤ g.vertices.length := by
    have nd : (SmallSearch.vertexList g.edges).Nodup := List.nodup_dedup _
    rw [← List.toFinset_card_of_nodup nd]
    have sub : (SmallSearch.vertexList g.edges).toFinset ⊆ g.vertices.toFinset := by
      intro x hx
      exact List.mem_toFinset.mpr (covers x (List.mem_toFinset.mp hx))
    exact (Finset.card_le_card sub).trans (List.toFinset_card_le g.vertices)
  apply (batch_cost g _ ?_).trans
  · exact Nat.mul_le_mul_right _ ((SmallSearch.orders_length g.edges).trans
      (Nat.factorial_le (Nat.mul_le_mul_left _ hc)))
  · intro order ho
    have perm := List.mem_permutations.mp ho
    rw [perm.length_eq]
    exact hv.trans g.counts_le_size.1

theorem large_batch_cost (g : Encoded.Input) (orders : List (List ℕ))
    (hc : orders.length ≤ 2 + (g.vertices.length + g.edges.length))
    (perm : ∀ order ∈ orders, order.Perm g.vertices) :
    batchCharge g orders ≤ (2 + (g.vertices.length + g.edges.length)) * (500 * (g.size+1)^3) := by
  apply (batch_cost g orders ?_).trans (Nat.mul_le_mul_right _ hc)
  intro order ho
  rw [(perm order ho).length_eq]
  exact g.counts_le_size.1

theorem lookup_fields (w x : ℕ) (order : List ℕ) :
    lookup w x.bits (order.map Nat.bits) = lookup w x order := by
  induction order with
  | nil => rfl
  | cons y ys ih => simp [lookup, ih]

theorem prepare_fields (w : ℕ) (order : List ℕ) (edges : List (ℕ × ℕ)) :
    prepare w (order.map Nat.bits) (edges.map fun (a,b) => (a.bits,b.bits)) =
      prepare w order edges := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    simp [prepare, lookup_fields, ih]

theorem score_fields (w k : ℕ) (order : List ℕ) (edges : List (ℕ × ℕ)) :
    score w k (order.map Nat.bits) (edges.map fun (a,b) => (a.bits,b.bits)) =
      score w k order edges := by
  simp [score, prepare_fields]

theorem emitOrder_fields (order : List ℕ) :
    emitOrder (order.map Nat.bits) = emitOrder order := by
  induction order with
  | nil => rfl
  | cons x xs ih => simp [emitOrder, ih]

end MRCN.Split.ScorerRuntime
