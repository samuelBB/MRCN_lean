import MRCN.PromiseGap
import MRCN.WiringLanguage
import MRCN.WiringList

/-!
# The binary output of the unweighted reduction

The output is one record of natural fields: the number of vertices, the threshold and
the two ends of each edge. The reader edges are listed cell by cell, so that one pass
over the sign table suffices. This permutes the list `Serial.edgesL`, which does not
change the problem (`mrcn_perm`). `translate` is total on bit lists and `translate_correct`
transfers the language, including the diagram without wires.
-/

set_option autoImplicit false
namespace MRCN.DenseOut
open Arrangement Arrangement.Serial Arrangement.Sweep Arrangement.Sweep.Raw Incidence.Wiring

def flat (es : List (ℕ × ℕ)) : List ℕ := es.flatMap fun e => [e.1, e.2]

@[simp] theorem flat_nil : flat [] = [] := rfl
@[simp] theorem flat_append (a b : List (ℕ × ℕ)) : flat (a ++ b) = flat a ++ flat b := by simp [flat]
@[simp] theorem flat_cons (e : ℕ × ℕ) (b : List (ℕ × ℕ)) : flat (e :: b) = e.1 :: e.2 :: flat b := rfl

theorem flat_length (es : List (ℕ × ℕ)) : (flat es).length = 2 * es.length := by
  simp [flat, List.length_flatMap, Nat.mul_comm]

theorem flat_injective : Function.Injective flat := by
  intro a
  induction a with
  | nil => intro b h; cases b <;> simp at h ⊢
  | cons e a ih =>
    intro b h
    cases b with
    | nil => simp at h
    | cons f b =>
      simp only [flat_cons, List.cons.injEq] at h
      rw [ih h.2.2, Prod.ext h.1 h.2.1]

def graphBits (N K : ℕ) (es : List (ℕ × ℕ)) : List Bool := encodeFields (N :: K :: flat es)

theorem graphBits_injective {N K N' K' : ℕ} {es es' : List (ℕ × ℕ)}
    (h : graphBits N K es = graphBits N' K' es') : N = N' ∧ K = K' ∧ es = es' := by
  have e := fields_injective h
  simp only [List.cons.injEq] at e
  exact ⟨e.1, e.2.1, flat_injective e.2.2⟩

/-- A simple graph on the vertices below N, one entry per edge. -/
def Plain (N : ℕ) (es : List (ℕ × ℕ)) : Prop :=
  (∀ e ∈ es, e.1 < N ∧ e.2 < N) ∧ (∀ e ∈ es, e.1 ≠ e.2) ∧ es.Nodup ∧ ∀ e ∈ es, e.swap ∉ es

/-- Maximum rectilinear crossing number on simple graphs, as a language. -/
def plainLanguage (y : List Bool) : Prop :=
  ∃ N K es, y = graphBits N K es ∧ Plain N es ∧ ETR.MRCN (⟨List.range N, es⟩, K)

theorem mrcn_perm {V : List ℕ} {es es' : List (ℕ × ℕ)} {K : ℕ} (p : es.Perm es') (nd : es.Nodup)
    (h : ETR.MRCN (⟨V, es⟩, K)) : ETR.MRCN (⟨V, es'⟩, K) := by
  obtain ⟨wf, le⟩ := h
  have nd' := p.nodup_iff.mp nd
  have wf' : Wf ⟨V, es'⟩ := fun e he => wf e (p.mem_iff.mpr he)
  let τ : Fin es'.length ≃ Fin es.length :=
    (nd'.getEquiv es').trans ((Equiv.subtypeEquivRight fun _ => p.mem_iff.symm).trans (nd.getEquiv es).symm)
  have hτ (j : Fin es'.length) : es[(τ j).val]'(τ j).isLt = es'[j.val]'j.isLt := by
    have := congrArg Subtype.val ((nd.getEquiv es).apply_symm_apply
      ((Equiv.subtypeEquivRight fun _ => p.mem_iff.symm) (nd'.getEquiv es' j)))
    exact this
  refine ⟨wf', le.trans_eq ?_⟩
  norm_cast
  rw [← opt_straight_equiv (graph ⟨V, es⟩ wf) (Equiv.refl _) τ]
  congr 1
  funext j
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · exact congrArg Prod.fst (hτ j)
  · exact congrArg Prod.snd (hτ j)

/-! The emitted list. Here b is the number of cells and poles, q the core size. -/

def coreEdges (n b q : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i => (List.range q).flatMap fun u =>
    (List.range q).map fun v => (b + ((i * 2 + 1) * q + u), b + (i * 2 * q + v))

/-- The two reader edges of entry x in column i of row c. -/
def readerPair (b q c i x : ℕ) : List (ℕ × ℕ) :=
  [(c, b + (i * 2 * q + x)), (c, b + ((i * 2 + 1) * q + x))]

def readerEdges (n b q : ℕ) (g : ℕ → ℕ) : List (ℕ × ℕ) :=
  (List.range b).flatMap fun c => (List.range n).flatMap fun i => readerPair b q c i (g (c * n + i))

def emitted (n b q : ℕ) (g : ℕ → ℕ) : List (ℕ × ℕ) :=
  coreEdges n b q ++ (b - 1, b - 2) :: readerEdges n b q g

theorem emitted_length (n b q : ℕ) (g : ℕ → ℕ) :
    (emitted n b q g).length = n * (q * q) + 1 + 2 * (b * n) := by
  simp [emitted, coreEdges, readerEdges, readerPair, List.length_flatMap, List.map_const']
  ring

/-- The sign table followed by the rows of the two poles. -/
def signs (n : ℕ) (rows : List (List Bool)) : List ℕ :=
  rows.flatten.map Bool.toNat ++ (List.replicate n 0 ++ List.replicate n 1)

theorem flatten_get {α : Type} (n : ℕ) (rows : List (List α)) (h : ∀ r ∈ rows, r.length = n) (c i : ℕ) (hi : i < n) :
    rows.flatten[c * n + i]? = rows[c]?.bind fun r => r[i]? := by
  induction rows generalizing c with
  | nil => simp
  | cons r rows ih =>
    have hr := h r List.mem_cons_self
    cases c with
    | zero => rw [List.flatten_cons, List.getElem?_append_left (by omega)]; simp
    | succ c =>
      rw [List.flatten_cons, List.getElem?_append_right (by rw [hr, Nat.succ_mul]; omega), hr,
        show (c + 1) * n + i - n = c * n + i by rw [Nat.succ_mul]; omega, ih (fun r hr => h r (List.mem_cons_of_mem _ hr))]
      simp

theorem flatten_len {α : Type} (n : ℕ) (rows : List (List α)) (h : ∀ r ∈ rows, r.length = n) :
    rows.flatten.length = rows.length * n := by
  induction rows with
  | nil => simp
  | cons r rows ih =>
    rw [List.flatten_cons, List.length_append, h r List.mem_cons_self, ih fun r hr => h r (List.mem_cons_of_mem _ hr),
      List.length_cons]
    ring

theorem signs_length (n : ℕ) (rows : List (List Bool)) (h : ∀ r ∈ rows, r.length = n) :
    (signs n rows).length = (rows.length + 2) * n := by
  simp only [signs, List.length_append, List.length_map, List.length_replicate, flatten_len n rows h]
  ring

theorem signs_get (n : ℕ) (rows : List (List Bool)) (h : ∀ r ∈ rows, r.length = n) (c i : ℕ) (hi : i < n)
    (hc : c < rows.length + 2) :
    (signs n rows).getD (c * n + i) 0 = Serial.bit (posN (m := rows.length) (lookup rows) i c) := by
  have fl := flatten_len n rows h
  have b (x : Bool) : x.toNat = Serial.bit x := by cases x <;> rfl
  unfold signs posN
  rw [List.getD_eq_getElem?_getD]
  split_ifs with lt
  · have pos : c * n + i < rows.flatten.length := by rw [fl]; nlinarith
    have g := flatten_get n rows h c i hi
    rw [List.getElem?_append_left (by rw [List.length_map]; exact pos), List.getElem?_map, ← b, lookup, ← g,
      List.getElem?_eq_getElem pos]
    rfl
  · have le := Nat.mul_le_mul_right n (not_lt.mp lt)
    rw [List.getElem?_append_right (by rw [List.length_map, fl]; omega), List.length_map, fl]
    obtain rfl | rfl : c = rows.length ∨ c = rows.length + 1 := by omega
    · rw [Nat.add_sub_cancel_left, List.getElem?_append_left (by simpa using hi)]
      simp [hi, Serial.bit]
    · rw [show (rows.length + 1) * n + i - rows.length * n = n + i by rw [Nat.succ_mul]; omega,
        List.getElem?_append_right (by simp)]
      simp [hi, Serial.bit]

/-! The list for a wiring diagram. -/

variable {n : ℕ}

theorem table_rows (D : Diagram n) : ∀ r ∈ (tableL D).1, r.length = n := by
  have out : ∀ (ks : List (Pos n)) (r : List ℕ), ∀ x ∈ (emitL r ks).1, x.length = r.length := by
    intro ks
    induction ks with
    | nil => intro r x h; simp [emitL] at h
    | cons k ks ih =>
      intro r x h
      simp only [emitL, List.mem_cons] at h
      rcases h with rfl | h
      · simp
      · simpa using ih _ x h
  intro r h
  simp only [tableL, List.mem_append, initialRows, List.mem_map] at h
  rcases h with ⟨c, _, rfl⟩ | h
  · simp [ranks_length]
  · rw [out _ _ r h, ranks_length]

def width (n : ℕ) : ℕ := 2 * (n * (count n + 2)) + 3
def vertices (n : ℕ) : ℕ := count n + 2 + n * 2 * width n

def edges (D : Diagram n) : List (ℕ × ℕ) :=
  emitted n (count n + 2) (width n) fun p => (signs n (tableL D).1).getD p 0

theorem edges_perm (D : Diagram n) : (input D).edges.Perm (edges D) := by
  have core : coreL (I := Fin n) (V := Cell n) (m := count n) (nI := n) = coreEdges n (count n + 2) (width n) := by
    simp only [coreL, coreEdges, siteN, width_eq, Serial.bit, width]
    simp
  have res : (resL (I := Fin n) (V := Cell n) (m := count n) (nI := n) (lookup (tableL D).1)).Perm
      (readerEdges n (count n + 2) (width n) fun p => (signs n (tableL D).1).getD p 0) := by
    have e : readerEdges n (count n + 2) (width n) (fun p => (signs n (tableL D).1).getD p 0) =
        (List.range (count n + 2)).flatMap fun c => (List.range n).flatMap fun i =>
          [false, true].map fun a => (c, siteN (count n) (Arrangement.width (Fin n) (Cell n)) i a
            (Serial.bit (posN (m := count n) (lookup (tableL D).1) i c))) := by
      have len := tableL_length D
      refine List.flatMap_congr fun c hc => List.flatMap_congr fun i hi => ?_
      have g := signs_get n (tableL D).1 (table_rows D) c i (List.mem_range.mp hi) (by rw [len]; exact List.mem_range.mp hc)
      rw [len] at g
      dsimp only
      rw [g]
      simp [readerPair, siteN, width_eq, width, Serial.bit]
    rw [e, ← Multiset.coe_eq_coe]
    unfold resL
    simp only [← Multiset.coe_bind]
    exact Multiset.bind_bind _ _
  show (edgesL (I := Fin n) (V := Cell n) (m := count n) (nI := n) (lookup (tableL D).1)).Perm _
  unfold edgesL edges emitted
  rw [core]
  exact (res.cons _).append_left _

theorem input_plain (D : Diagram n) : Plain (vertices n) (input D).edges := by
  obtain ⟨-, mem, len⟩ := input_spec D fun _ => true
  have inj := enum_injective D fun _ => true
  have simple := Graph.simple (bip D fun _ => true) (.inr true) (.inr false) (by simp)
  have vinj := vnum_injective (table (D.wiring fun _ => true)) (upper n) (cellNum n) (Equiv.refl (Fin n))
  refine ⟨fun e he => ?_, fun e he => ?_, ?_, fun e he hs => ?_⟩
  · have h := wf_input D e he
    have v : (input D).vertices = List.range (vertices n) := by
      show List.range _ = _
      rw [width_eq]
      rfl
    rw [v] at h
    exact ⟨List.mem_range.mp h.1, List.mem_range.mp h.2⟩
  · obtain ⟨ℓ, rfl⟩ := (mem e).mp he
    exact fun h => simple.1 ℓ (vinj h)
  · rw [← Multiset.coe_nodup, ← Multiset.toFinset_card_eq_card_iff_nodup]
    have im : (↑(input D).edges : Multiset (ℕ × ℕ)).toFinset = Finset.univ.image
        (enum (table (D.wiring fun _ => true)) (upper n) (cellNum n) (Equiv.refl (Fin n))) := by
      ext e
      simpa using mem e
    rw [im, Finset.card_image_of_injective _ inj, Finset.card_univ, Multiset.coe_card, len]
  · obtain ⟨ℓ, rfl⟩ := (mem e).mp he
    obtain ⟨k, hk⟩ := (mem _).mp hs
    refine simple.2.2 k ℓ (Prod.ext (vinj ?_) (vinj ?_))
    · exact congrArg Prod.fst hk
    · exact congrArg Prod.snd hk

theorem plain_perm {N : ℕ} {es es' : List (ℕ × ℕ)} (p : es.Perm es') (h : Plain N es) : Plain N es' :=
  ⟨fun e he => h.1 e (p.mem_iff.mpr he), fun e he => h.2.1 e (p.mem_iff.mpr he), p.nodup_iff.mp h.2.2.1,
    fun e he hs => h.2.2.2 e (p.mem_iff.mpr he) (p.mem_iff.mpr hs)⟩

theorem edges_plain (D : Diagram n) : Plain (vertices n) (edges D) := plain_perm (edges_perm D) (input_plain D)

/-- The emitted instance is equivalent to stretchability, for every number of wires. -/
theorem edges_correct (D : Diagram n) :
    ETR.Stretchable D ↔ ETR.MRCN (⟨List.range (vertices n), edges D⟩, ETR.level n) := by
  have v : (input D).vertices = List.range (vertices n) := by
    show List.range _ = _
    rw [width_eq]
    rfl
  have e : ETR.MRCN (input D, ETR.level n) ↔ ETR.MRCN (⟨List.range (vertices n), edges D⟩, ETR.level n) := by
    rw [← v]
    exact ⟨mrcn_perm (edges_perm D) (input_plain D).2.2.1, mrcn_perm (edges_perm D).symm (edges_plain D).2.2.1⟩
  rw [← e]
  rcases Nat.eq_zero_or_pos n with rfl | pos
  · refine iff_of_true ⟨D, rfl, .refl, ⟨⟨fun i => i.elim0, fun i => i.elim0, fun e => Fin.elim0 e, fun e => Fin.elim0 e,
      fun _ _ _ i => i.elim0⟩⟩⟩ ⟨wf_input D, ?_⟩
    have : ETR.level 0 = 0 := by decide
    simp [this]
  · haveI : NeZero n := ⟨pos.ne'⟩
    have h := ETR.red_correct' D fun _ => true
    rwa [ETR.red, ETR.redK_eq] at h

def outBits (D : Diagram n) : List Bool := graphBits (vertices n) (ETR.level n) (edges D)

/-- A fixed instance without edges and with threshold one. -/
def noBits : List Bool := graphBits 0 1 []

def translate (x : List Bool) : List Bool :=
  match decodeDiagram x with
  | none => noBits
  | some ⟨_, D⟩ => outBits D

theorem translate_value (D : Diagram n) : translate (diagramBits D) = outBits D := by
  simp [translate, decodeDiagram_value]

theorem no_instance : ¬plainLanguage noBits := by
  rintro ⟨N, K, es, e, -, wf, le⟩
  obtain ⟨rfl, rfl, rfl⟩ := graphBits_injective e
  have b := ETR.opt_le_choose Split.straight (graph ⟨List.range 0, []⟩ wf)
  have z : Split.choose2 (Fintype.card (Fin ([] : List (ℕ × ℕ)).length)) = 0 := rfl
  have : (1 : ℕ) ≤ Split.opt Split.straight (graph ⟨List.range 0, []⟩ wf) := by exact_mod_cast le
  exact absurd (this.trans (b.trans_eq z)) (by decide)

/-- Stretchability of wiring diagrams reduces to the crossing language on all bit lists. -/
theorem translate_correct (x : List Bool) : stretchLanguage x ↔ plainLanguage (translate x) := by
  cases hd : decodeDiagram x with
  | none =>
    refine iff_of_false ?_ (by rw [translate, hd]; exact no_instance)
    rintro ⟨n, D, rfl, -⟩
    rw [decodeDiagram_value] at hd
    contradiction
  | some p =>
    obtain ⟨n, D⟩ := p
    obtain rfl := (decodeDiagram_iff x D).mp hd
    rw [translate_value]
    constructor
    · rintro ⟨k, E, e, yes⟩
      rw [← translate_value, e, translate_value]
      exact ⟨_, _, _, rfl, edges_plain E, (edges_correct E).mp yes⟩
    · rintro ⟨N, K, es, e, -, yes⟩
      obtain ⟨rfl, rfl, rfl⟩ := graphBits_injective e
      exact ⟨n, D, rfl, (edges_correct D).mpr yes⟩

end MRCN.DenseOut
