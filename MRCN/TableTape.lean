import MRCN.NumberTape
import MRCN.DenseMachine
import MRCN.RecoversHardness

/-! # The sign table of a wiring diagram on a Turing machine (5.2)

The decoder of the wiring diagram already computes the cells of the sweep,
one row of signs for each cell. Here one machine writes this table. The table
is the sign system of the sweep after its rows have been flipped at the top
cell, so its first row has only minus signs and row n has only plus signs. A
realization of the table therefore contains the two poles, and it exists
exactly when the diagram is stretchable. -/
set_option autoImplicit false
namespace MRCN.Num
open Charge Machines Machines.Prog Machines.Wire
open Arrangement Arrangement.Sweep Arrangement.Sweep.Raw
open Incidence Incidence.Wiring

/-- A table with n signs in each row, as a list of numbers in binary. -/
def tableBits (n : ℕ) (rows : List (List Bool)) : Bits := encodeFields (n :: digits rows)

/-- Write the cell table of a wiring diagram. Other inputs give a string that is not a table. -/
def tableMap (x : Bits) : Bits :=
  match decodeDiagram x with
  | none => DenseOut.noBits
  | some ⟨n, D⟩ => tableBits n (tableL D).1

theorem tableMap_value {n : ℕ} (D : Diagram n) : tableMap (diagramBits D) = tableBits n (tableL D).1 := by
  rw [tableMap, decodeDiagram_value]

def tableWriter : Machine Unit :=
  flip Reg.B Reg.D ;; flip Reg.N Reg.E ;; flip Reg.D Reg.E ;; serial (.inl Reg.E) (.inr 0) (.inr 1) (.inr 2)

def tableSize : Bound := let L : Bound := .input*.input + 1; L*(2*L + 2) + 1
def tableDecode : Bound := let m : Bound := .input; 13*m + 14 + (20*(m*m) + 80*m + 50)*(40*(2*m + 4 + 1))
def tableTime : Bound := let m : Bound := .input
  tableDecode + (((6*(m*m) + 9)*(40*(m + 1)) + (7*tableSize + 3)) + (2*(m + tableDecode) + 2 + 7))

theorem table_digits {n : ℕ} (D : Diagram n) : (digits (tableL D).1).length = count n*n := by
  show ((tableL D).1.flatten.map Bool.toNat).length = _
  rw [List.length_map, DenseOut.flatten_len n _ (row_width D), tableL_length]

theorem digits_small (rows : List (List Bool)) : ∀ x ∈ digits rows, x < 2 := by
  intro x hx
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx
  exact Bool.toNat_lt b

theorem table_bits_length {n : ℕ} (D : Diagram n) :
    (tableBits n (tableL D).1).length ≤ tableSize.eval (diagramBits D).length := by
  have hn := diagram_lower D
  have hc := count_bits D
  set m := (diagramBits D).length
  refine encode_le (m := m*m + 1) ?_ ?_
  · rw [List.length_cons, table_digits]; gcongr
  · have p : m*m + 1 < 2^(m*m + 1) := Nat.lt_two_pow_self
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · have : m ≤ m*m := by nlinarith [Nat.zero_le m, Nat.le_mul_self m]
      omega
    · exact (digits_small _ x hx).trans_le (Nat.le_self_pow (by omega) 2)

theorem tableWriter_runs {n : ℕ} (D : Diagram n) :
    ∃ s, Runs tableWriter (enc (checked n (ranks D.initial ++ D.word.map Subtype.val))) () s
      ((6*((diagramBits D).length*(diagramBits D).length) + 9)*(40*((diagramBits D).length + 1)) +
        (7*tableSize.eval (diagramBits D).length + 3)) ∧ s (.inr 2) = word (tableBits n (tableL D).1) := by
  have hn := diagram_lower D
  have hc := count_bits D
  have size := table_bits_length D
  have pos : 1 ≤ (diagramBits D).length := by unfold count at hc; omega
  obtain ⟨m, hm⟩ : ∃ m, m = (diagramBits D).length := ⟨_, rfl⟩
  rw [← hm] at hn hc size pos ⊢
  have two : 2 ≤ 2^m := Nat.le_self_pow (by omega) 2
  obtain ⟨l, hl⟩ : ∃ l, l = digits (tableL D).1 := ⟨_, rfl⟩
  have ll : l.length ≤ m*m := by rw [hl, table_digits]; gcongr
  have small : ∀ x ∈ l, x < 2^m := fun x hx => (digits_small _ x (hl ▸ hx)).trans_le two
  obtain ⟨v, hv⟩ : ∃ v, v = checked n (ranks D.initial ++ D.word.map Subtype.val) := ⟨_, rfl⟩
  have vB : v Reg.B = l.reverse := by rw [hv, hl]; simp only [checked]; rw [tableRows_eq]
  have vN : v Reg.N = [n] := by rw [hv]; rfl
  have vD : v Reg.D = [] := by rw [hv]; rfl
  have vE : v Reg.E = [] := by rw [hv]; rfl
  rw [← hv]
  have a := flip_does (w := m) (v := v) (a := Reg.B) (b := Reg.D) (by decide) l.reverse vB (by simpa using small)
  rw [List.reverse_reverse, vD, List.append_nil] at a
  have b := flip_does (w := m) (v := Function.update (Function.update v Reg.B []) Reg.D l) (a := Reg.N) (b := Reg.E) (by decide) [n]
    (by simp [vN]) (by simpa using hn.trans_lt Nat.lt_two_pow_self)
  have c := flip_does (w := m) (v := Function.update (Function.update (Function.update (Function.update v Reg.B []) Reg.D l) Reg.N []) Reg.E [n])
    (a := Reg.D) (b := Reg.E) (by decide) l (by simp) small
  have be : ([n] : List ℕ).reverse ++ (Function.update (Function.update v Reg.B []) Reg.D l) Reg.E = [n] := by simp [vE]
  rw [be] at b
  have g := serial_runs (K := Work Reg) (a := .inl Reg.E) (t := .inr 0) (u := .inr 1) (o := .inr 2) (by decide)
    (n :: l).reverse (enc (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update v Reg.B []) Reg.D l)
      Reg.N []) Reg.E [n]) Reg.D []) Reg.E (l.reverse ++ (Function.update (Function.update (Function.update (Function.update v Reg.B []) Reg.D l) Reg.N []) Reg.E [n]) Reg.E)))
    (by rw [enc_l]; simp) rfl rfl rfl
  rw [List.reverse_reverse] at g
  refine ⟨_, ((a.run.andThen (b.run.andThen (c.run.andThen g)))).mono ?_, by simp [word, tableBits, hl]⟩
  have e : encodeFields (n :: l) = tableBits n (tableL D).1 := by rw [hl]; rfl
  rw [e]
  unfold unit
  simp only [List.length_reverse, List.length_singleton]
  have : (3*l.length + 2)*(40*(m+1)) + ((3*1 + 2)*(40*(m+1)) + (3*l.length + 2)*(40*(m+1))) ≤ (6*(m*m) + 9)*(40*(m+1)) := by
    rw [← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

def tableMachine : Machine Unit := decoder.bind fun ok => if ok then tableWriter else drain ;; Dense.refuse

theorem table_stack : StackTime tableMap := by
  refine ⟨tableMachine, tableTime, fun x => ?_⟩
  have t : tableTime.eval x.length = decoderTime x.length + (((6*(x.length*x.length) + 9)*(40*(x.length + 1)) +
    (7*tableSize.eval x.length + 3)) + (2*(x.length + decoderTime x.length) + 2 + 7)) := rfl
  obtain ⟨ok, s, g, h, j⟩ := decoder_runs x
  rw [t]
  unfold tableMachine
  cases ok with
  | true =>
    obtain ⟨n, d, rfl⟩ := h.mp rfl
    rw [j n d rfl] at g
    obtain ⟨u, k, e⟩ := tableWriter_runs d
    rw [tableMap_value]
    exact ⟨u, Runs.mono (Runs.bind g k) (by omega), e⟩
  | false =>
    have no : decodeDiagram x = none := by
      cases he : decodeDiagram x with
      | none => rfl
      | some d =>
        obtain ⟨n, d⟩ := d
        exact absurd (h.mpr ⟨n, d, (decodeDiagram_iff x d).mp he⟩) (by decide)
    have bound := g.storage (decoderTime x.length)
    rw [g.halted, input_cells] at bound
    have le := cell_le s (.inr 2)
    obtain ⟨u, k, e⟩ := drain_runs s
    have q : tableMap x = DenseOut.noBits := by rw [tableMap, no]
    rw [q]
    refine ⟨_, Runs.mono (Runs.bind g (k.andThen (Dense.refuse_runs u e))) ?_, by simp⟩
    change Prog.cells s ≤ _ at bound
    omega

/-! ## Realizable tables -/

/-- Straight lines and one point for each row, with the signs of the row. -/
def RealizesTable (n : ℕ) (rows : List (List Bool)) (F : Fin n → Form) : Prop :=
  (∀ i, Source.Genuine (F i)) ∧ ∀ r ∈ rows, ∃ z, ∀ i : Fin n, Strict (r.getD i false) ((F i).val z)

/-- Tables of signs that are realized by straight lines, as a language of bit strings. -/
def tableLanguage (y : Bits) : Prop := ∃ n rows, y = tableBits n rows ∧ (∀ r ∈ rows, r.length = n) ∧ ∃ F, RealizesTable n rows F

theorem digits_injective {n : ℕ} (pos : 0 < n) : ∀ {a b : List (List Bool)}, (∀ r ∈ a, r.length = n) → (∀ r ∈ b, r.length = n) →
    digits a = digits b → a = b
  | [], [], _, _, _ => rfl
  | [], r :: b, _, h, e => by
    have := h r (by simp)
    have l := congrArg List.length e
    simp [Wire.digits] at l; omega
  | r :: a, [], h, _, e => by
    have := h r (by simp)
    have l := congrArg List.length e.symm
    simp [Wire.digits] at l; omega
  | r :: a, r' :: b, h, h', e => by
    have e : r.map Bool.toNat ++ digits a = r'.map Bool.toNat ++ digits b := by simpa [Wire.digits] using e
    obtain ⟨e1, e2⟩ := List.append_inj e (by simp [h r (by simp), h' r' (by simp)])
    have inj : Function.Injective Bool.toNat := by decide
    rw [List.map_injective_iff.mpr inj e1, digits_injective pos (fun x hx => h x (by simp [hx])) (fun x hx => h' x (by simp [hx])) e2]

theorem table_language {n : ℕ} {rows : List (List Bool)} (h : ∀ r ∈ rows, r.length = n) :
    tableLanguage (tableBits n rows) ↔ ∃ F, RealizesTable n rows F := by
  constructor
  · rintro ⟨n', rows', e0, h', F, g⟩
    have e1 := fields_injective e0
    simp only [List.cons.injEq] at e1
    obtain ⟨rfl, e⟩ := e1
    rcases Nat.eq_zero_or_pos n with rfl | pos
    · exact ⟨fun i => i.elim0, fun i => i.elim0, fun _ _ => ⟨(0, 0), fun i => i.elim0⟩⟩
    · rw [digits_injective pos h h' e]; exact ⟨F, g⟩
  · exact fun g => ⟨n, rows, rfl, h, g⟩

theorem table_cell {n : ℕ} (D : Diagram n) (F : Fin n → Form) :
    RealizesTable n (tableL D).1 F ↔ (∀ i, Source.Genuine (F i)) ∧ fits (Sweep.table (D.wiring (marked n))) F := by
  refine and_congr_right fun _ => ?_
  have at_ (v : Cell n) (i : Fin n) : (List.ofFn (below (D.wiring (marked n)) v)).getD i false = Sweep.table (D.wiring (marked n)) v i := by
    simp [List.getD_eq_getElem?_getD, Sweep.table, Diagram.wiring, marked]
  constructor
  · intro h
    choose z hz using fun v : Cell n => h _ (List.mem_of_getElem? (snapshot D v))
    exact ⟨z, fun v i => by rw [← at_ v i]; exact hz v i⟩
  · rintro ⟨z, hz⟩ r hr
    obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hr
    obtain ⟨v, he⟩ := (Serial.cellNum n).surjective ⟨c, by rwa [← tableL_length D]⟩
    have s := snapshot D v
    rw [he, List.getElem?_eq_getElem hc] at s
    refine ⟨z v, fun i => ?_⟩
    rw [Option.some.inj s, at_]
    exact hz v i

theorem stretchable_table {n : ℕ} (D : Diagram n) : ETR.Stretchable D ↔ ∃ F, RealizesTable n (tableL D).1 F := by
  simp only [table_cell]
  rw [← source_iff]
  exact ⟨source_of_stretchable D, stretchable_of_source D (recovers D (marked n))⟩

theorem table_correct (x : Bits) : stretchLanguage x ↔ tableLanguage (tableMap x) := by
  cases hd : decodeDiagram x with
  | none =>
    refine iff_of_false ?_ ?_
    · rintro ⟨n, D, rfl, -⟩
      rw [decodeDiagram_value] at hd
      contradiction
    · rw [tableMap, hd]
      rintro ⟨n, rows, e0, h, -⟩
      have e1 := fields_injective e0
      simp only [List.cons.injEq] at e1
      obtain ⟨rfl, e⟩ := e1
      have l : 1 = (rows.flatten.map Bool.toNat).length := congrArg List.length e
      rw [List.length_map, DenseOut.flatten_len _ rows h] at l
      simp at l
  | some p =>
    obtain ⟨n, D⟩ := p
    obtain rfl := (decodeDiagram_iff x D).mp hd
    rw [tableMap_value, table_language (row_width D), ← stretchable_table]
    constructor
    · rintro ⟨k, E, e, yes⟩
      have e' := decodeDiagram_value E
      rw [← e, decodeDiagram_value] at e'
      cases e'
      exact yes
    · exact fun yes => ⟨n, D, rfl, yes⟩

/-- The written table for a diagram D with n wires. For every orientation of
the wires it is the complete sign system of the sweep with its rows flipped
at the top cell. It has one row for each cell, all signs of the upper pole
are plus and all signs of the lower pole are minus. So every realization of
the table contains points on the plus side and on the minus side of all lines. -/
theorem table_poles {n : ℕ} (D : Diagram n) : (tableL D).1.length = 1 + n + n.choose 2 ∧
    (∀ (top : Fin n → Bool), let w := D.wiring top
      Complete (Sweep.table w) ∧ (∀ i, Sweep.table w (lower n) i = !Sweep.table w (upper n) i) ∧
      ∀ v : Cell n, (tableL D).1[(Serial.cellNum n v).val]? = some (List.ofFn (normalize (Sweep.table w) (upper n) v))) ∧
    (tableL D).1[n]? = some (List.replicate n true) ∧ (tableL D).1[0]? = some (List.replicate n false) ∧
    ∀ F, RealizesTable n (tableL D).1 F → (∃ p, ∀ i, 0 < (F i).val p) ∧ ∃ m, ∀ i, (F i).val m < 0 := by
  have cell (top : Fin n → Bool) (v : Cell n) :
      (tableL D).1[(Serial.cellNum n v).val]? = some (List.ofFn (normalize (Sweep.table (D.wiring top)) (upper n) v)) := by
    obtain ⟨a, b⟩ := tableL_rows D top
    have e : normalize (Sweep.table (D.wiring top)) (upper n) v = below (D.wiring top) v := funext (normalized _ v)
    rw [e]
    cases v with
    | inl k => rw [Serial.cellNum_inl]; exact a k
    | inr k => rw [Serial.cellNum_inr]; exact b k
  have up : (tableL D).1[n]? = some (List.replicate n true) := by
    have h := cell (marked n) (upper n)
    rw [upper, Serial.cellNum_inl] at h
    rw [show ((Fin.last n : Fin (n+1)) : ℕ) = n from rfl] at h
    rw [h]
    congr 1
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_ofFn, List.getElem_replicate]
    exact normalized_top _ _ _
  have low : (tableL D).1[0]? = some (List.replicate n false) := by
    have h := cell (marked n) (lower n)
    rw [lower, Serial.cellNum_inl] at h
    rw [show ((0 : Fin (n+1)) : ℕ) = 0 from rfl] at h
    rw [h]
    congr 1
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_ofFn, List.getElem_replicate]
    exact normalized_bottom (opposite _) _
  refine ⟨by rw [tableL_length]; rfl, fun top => ⟨complete _, opposite _, cell top⟩, up, low, fun F h => ?_⟩
  obtain ⟨p, hp⟩ := h.2 _ (List.mem_of_getElem? up)
  obtain ⟨m, hm⟩ := h.2 _ (List.mem_of_getElem? low)
  refine ⟨⟨p, fun i => ?_⟩, m, fun i => ?_⟩
  · have := hp i
    simpa [Strict] using this
  · have := hm i
    simpa [Strict] using this

/-- A realization of the sign system before the flips, for any orientation of
the wires, realizes the written table once the flipped lines are reversed. -/
theorem table_flips {n : ℕ} (D : Diagram n) (top : Fin n → Bool) (F : Fin n → Form) (gen : ∀ i, Source.Genuine (F i))
    (h : fits (Sweep.table (D.wiring top)) F) :
    RealizesTable n (tableL D).1 fun i => if top i then F i else ⟨-(F i).a, -(F i).b, -(F i).c⟩ := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨a, b⟩ := tableL_rows D top
  refine ⟨fun i => ?_, fun r hr => ?_⟩
  · dsimp only
    split
    · exact gen i
    · simpa [Source.Genuine] using gen i
  · obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hr
    obtain ⟨v, he⟩ := (Serial.cellNum n).surjective ⟨c, by rwa [← tableL_length D]⟩
    have s : (tableL D).1[(Serial.cellNum n v).val]? = some (List.ofFn (below (D.wiring top) v)) := by
      cases v with
      | inl k => rw [Serial.cellNum_inl]; exact a k
      | inr k => rw [Serial.cellNum_inr]; exact b k
    rw [he, List.getElem?_eq_getElem hc] at s
    refine ⟨z v, fun i => ?_⟩
    have g := hz v i
    have w : (D.wiring top).top i = top i := rfl
    have neg : (⟨-(F i).a, -(F i).b, -(F i).c⟩ : Form).val (z v) = -(F i).val (z v) := by simp only [Form.val]; ring
    rw [Option.some.inj s]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, dif_pos, Option.getD_some, Fin.eta]
    rw [Sweep.table, w] at g
    cases ht : top i <;> cases hb : below (D.wiring top) v i <;> simp only [ht, hb] at g ⊢ <;>
      simp [Strict, neg] at g ⊢ <;> exact g

/-- Lemma 5.2 on bit lists. A multitape Turing machine computes the sign
table of a wiring diagram in polynomial time. The diagram is stretchable
exactly when the table is realized by straight lines, and then the
realization contains the two poles. The last part covers realizations of the
sign system before its rows were flipped. -/
theorem table_tape : PolyTime tableMap ∧ (∀ x, stretchLanguage x ↔ tableLanguage (tableMap x)) ∧
    ∀ {n : ℕ} (D : Diagram n), tableMap (diagramBits D) = tableBits n (tableL D).1 ∧
      (tableL D).1[n]? = some (List.replicate n true) ∧ (tableL D).1[0]? = some (List.replicate n false) ∧
      (∀ F, RealizesTable n (tableL D).1 F → (∃ p, ∀ i, 0 < (F i).val p) ∧ ∃ m, ∀ i, (F i).val m < 0) ∧
      ∀ (top : Fin n → Bool) (F : Fin n → Form), (∀ i, Source.Genuine (F i)) → fits (Sweep.table (D.wiring top)) F →
        RealizesTable n (tableL D).1 fun i => if top i then F i else ⟨-(F i).a, -(F i).b, -(F i).c⟩ :=
  ⟨table_stack.polyTime, table_correct, fun D => ⟨tableMap_value D, (table_poles D).2.2.1, (table_poles D).2.2.2.1,
    (table_poles D).2.2.2.2, table_flips D⟩⟩

end MRCN.Num
