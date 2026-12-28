import MRCN.TripleTape
import MRCN.FormulaTape
import MRCN.ETRWeighted

/-! # Weighted crossing number on a Turing machine (5.4)

A weighted graph is written as a vertex count, a threshold and a list of
triples, one for each edge: the two ends and a positive weight. `unitOut`
gives every edge weight one, and `weighOut` writes the formula `wformula`.
Both run in polynomial time on a multitape machine, so the weighted straight
threshold lies between stretchability and true existential sentences. -/
set_option autoImplicit false
namespace MRCN.Num
open Finset (range sum_congr)
open Split hiding no
open DenseOut StarOut Split.Cert ETR Exp Incidence.Wiring

def endsOf (ts : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ) := ts.map fun t => (t.1, t.2.1)
def weightsOf (ts : List (ℕ × ℕ × ℕ)) : List ℕ := ts.map fun t => t.2.2

def weightBits (N K : ℕ) (ts : List (ℕ × ℕ × ℕ)) : Charge.Bits := encodeFields (N :: K :: pack id ts)

/-- A simple graph with positive integer weights. -/
def Weighted (N : ℕ) (ts : List (ℕ × ℕ × ℕ)) : Prop := Plain N (endsOf ts) ∧ ∀ t ∈ ts, 0 < t.2.2

/-- The weighted straight threshold as a language of bit strings. -/
def weightLanguage (y : Charge.Bits) : Prop := ∃ N K ts, y = weightBits N K ts ∧ Weighted N ts ∧
  WMRCN (⟨List.range N, endsOf ts⟩, weightsOf ts, K)

theorem weightBits_injective {N K N' K' : ℕ} {ts ts' : List (ℕ × ℕ × ℕ)} (h : weightBits N K ts = weightBits N' K' ts') :
    N = N' ∧ K = K' ∧ ts = ts' := by
  have e := fields_injective h
  simp only [List.cons.injEq] at e
  exact ⟨e.1, e.2.1, pack_injective Function.injective_id e.2.2⟩

theorem weight_language {N K : ℕ} {ts : List (ℕ × ℕ × ℕ)} (g : Weighted N ts) :
    weightLanguage (weightBits N K ts) ↔ WMRCN (⟨List.range N, endsOf ts⟩, weightsOf ts, K) := by
  constructor
  · rintro ⟨N', K', ts', e, -, h⟩
    obtain ⟨rfl, rfl, rfl⟩ := weightBits_injective e
    exact h
  · exact fun h => ⟨N, K, ts, rfl, g, h⟩

/-! ## Unit weights -/

def unitOut : Emit := .app (.one (get 0 (num 0))) (.app (.one (get 0 (num 1)))
  (.each nEdges (.app (.one (tailAt (var 0))) (.app (.one (headAt (var 0))) (.one (num 1))))))

def unitOf (es : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ) := es.map fun e => (e.1, e.2, 1)

open scoped Classical in
/-- Give each edge weight one. Other inputs go to a fixed graph with no crossing. -/
noncomputable def unitMap (x : Charge.Bits) : Charge.Bits :=
  match StarOut.decode x with
  | none => noBits
  | some (N, K, es) => weightBits N K (unitOf es)

theorem unit_out {M : Store} {N K : ℕ} {es : List (ℕ × ℕ)} (h : M 0 = N :: K :: flat es) :
    unitOut.out M [] = N :: K :: pack id (unitOf es) := by
  have a : (M 0).getD 0 0 = N := by rw [h]; rfl
  have b : (M 0).getD 1 0 = K := by rw [h]; rfl
  have r : pack id (unitOf es) = (List.range es.length).flatMap fun i => [(es.getD i (0,0)).1, (es.getD i (0,0)).2, 1] := by
    have g : es = (List.range es.length).map fun i => es.getD i (0,0) :=
      List.ext_getElem (by simp) fun i h1 h2 => by simp [List.getD_eq_getElem?_getD, h1]
    conv_lhs => rw [g]
    simp only [unitOf, pack, List.flatMap_map, List.map_map, Function.comp_def, id]
  simp only [unitOut, Emit.out, val, edges_val h, a, b, r, List.cons_append, List.nil_append]
  congr 2
  refine List.flatMap_congr fun i hi => ?_
  have hi := List.mem_range.mp hi
  obtain ⟨p, q⟩ := ends_at (N := N) (c := K) hi
  simp only [tailAt, headAt, val, List.getD_cons_zero, h, p, q]
  simp [List.getD_eq_getElem?_getD, hi]

theorem unitOut_fine : unitOut.fine = true := by decide

theorem unit_stack : StackTime unitMap := by
  refine select_stack (g := guard) (o := unitOut) (G := fun xs => ∃ N c es, xs = N :: c :: flat es ∧ Plain N es) guard_fine
    unitOut_fine (fun xs M h => by rw [guard_spec, h]) ?_ fun x h => ?_
  · rintro _ ⟨N, c, es, rfl, p⟩
    have d := (decode_iff (graphBits N c es) N c es).mpr ⟨rfl, p⟩
    rw [unit_out (M := single (N :: c :: flat es)) (Function.update_self _ _ _)]
    change unitMap (graphBits N c es) = _
    rw [unitMap, d]
    rfl
  · rw [unitMap]
    cases hd : StarOut.decode x with
    | none => rfl
    | some a =>
      obtain ⟨N, c, es⟩ := a
      obtain ⟨e, p⟩ := (decode_iff x N c es).mp hd
      exact absurd e.symm (h _ ⟨N, c, es, rfl, p⟩)

theorem ends_unit (es : List (ℕ × ℕ)) : endsOf (unitOf es) = es := by simp [endsOf, unitOf, Function.comp_def]
theorem weights_unit (es : List (ℕ × ℕ)) : weightsOf (unitOf es) = List.replicate es.length 1 := by
  simp [weightsOf, unitOf, Function.comp_def, List.map_const']

theorem unit_threshold {N K : ℕ} {es : List (ℕ × ℕ)} (p : Plain N es) :
    weightLanguage (weightBits N K (unitOf es)) ↔ MRCN (⟨List.range N, es⟩, K) := by
  rw [weight_language ⟨by rwa [ends_unit], ?_⟩, ends_unit, weights_unit]
  · exact unit_weights ⟨List.range N, es⟩ K
  · intro t ht
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp ht
    exact Nat.one_pos

theorem unit_correct (x : Charge.Bits) : crossLanguage .straight x ↔ weightLanguage (unitMap x) := by
  rw [straight_language, unitMap]
  cases hd : StarOut.decode x with
  | none =>
    refine iff_of_false ?_ fun h => ?_
    · rintro ⟨N, K, es, rfl, p, -⟩
      rw [(decode_iff _ N K es).mpr ⟨rfl, p⟩] at hd
      cases hd
    · have p : Plain 0 ([] : List (ℕ × ℕ)) := ⟨by simp, by simp, by simp, by simp⟩
      exact DenseOut.no_instance ⟨0, 1, [], rfl, p, (unit_threshold p).mp h⟩
  | some a =>
    obtain ⟨N, K, es⟩ := a
    obtain ⟨rfl, p⟩ := (decode_iff x N K es).mp hd
    refine Iff.trans ?_ (unit_threshold p).symm
    constructor
    · rintro ⟨N', K', es', e, -, h⟩
      obtain ⟨rfl, rfl, rfl⟩ := graphBits_injective e
      exact h
    · exact fun h => ⟨N, K, es, rfl, p, h⟩

/-! ## The weighted formula -/

def freePair : Exp :=
  .and (no (.and (eq (t1 (var 0)) (t1 (var 1))) (eq (t2 (var 0)) (t2 (var 1)))))
    (no (.and (eq (t1 (var 0)) (t2 (var 1))) (eq (t2 (var 0)) (t1 (var 1)))))
def goodEdge : Exp :=
  .and (.and (lt (t1 (var 0)) (get 0 (num 0))) (lt (t2 (var 0)) (get 0 (num 0))))
    (.and (no (eq (t1 (var 0)) (t2 (var 0)))) (.all (var 0) freePair))
/-- The first list codes a simple graph with positive weights. -/
def weightGuard : Exp := .and tripleShape (.all nTriples (.and goodEdge (lt (num 0) (t3 (var 0)))))

theorem weight_guard {M : Store} {s : List ℕ} :
    weightGuard.Tr M s ↔ ∃ N K ts, M 0 = N :: K :: pack id ts ∧ Weighted N ts := by
  have key {N K : ℕ} {ts : List (ℕ × ℕ × ℕ)} (h : M 0 = N :: K :: pack id ts) :
      (Exp.all nTriples (.and goodEdge (lt (num 0) (t3 (var 0))))).Tr M s ↔ Weighted N ts := by
    have z : (M 0).getD 0 0 = N := by rw [h]; rfl
    have w : (∀ t ∈ ts, 0 < t.2.2) ↔ ∀ i, ∀ hi : i < ts.length, 0 < ts[i].2.2 := List.forall_mem_iff_getElem
    rw [tr_all, triples_val h, Weighted, plain_iff, w]
    have l : (endsOf ts).length = ts.length := by simp [endsOf]
    have at_ {i : ℕ} (hi : i < ts.length) : ts.getD i (0,0,0) = ts[i] := getD_of_lt _ hi _
    rw [← forall_and]
    refine forall_congr' fun i => ?_
    by_cases hi : i < ts.length
    swap
    · exact iff_of_true (fun a => absurd a hi) ⟨fun a => absurd (l ▸ a) hi, fun a => absurd a hi⟩
    rw [forall_prop_of_true hi, forall_prop_of_true (l.symm ▸ hi), forall_prop_of_true hi]
    simp only [goodEdge, freePair, tr_and, tr_lt, tr_no, tr_eq, tr_all, t1_val h, t2_val h, t3_val h, val, z,
      List.getD_cons_zero, List.getD_cons_succ, at_ hi, endsOf, List.getElem_map, ne_eq]
    refine and_congr (and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => ?_) Iff.rfl
    rw [at_ (hj.trans hi)]
  constructor
  · intro h
    simp only [weightGuard, tr_and] at h
    obtain ⟨N, K, ts, e⟩ := triple_shape.mp h.1
    exact ⟨N, K, ts, e, (key e).mp h.2⟩
  · rintro ⟨N, K, ts, e, p⟩
    simp only [weightGuard, tr_and]
    exact ⟨triple_shape.mpr ⟨N, K, ts, e⟩, (key e).mpr p⟩

/-- Variables 1 and 0 are the two edges. -/
def clauseN : Emit :=
  bin 8 (tag 5 (bin 4 (zN (var 1) (var 0)) (bin 3 (zN (var 1) (var 0)) (constE (num 1)))))
    (bin 9 (tag 5 (zN (var 1) (var 0))) (bin 8 (tag 6 (sideN (t1 (var 1)) (t2 (var 1)) (t1 (var 0)) (t2 (var 0))))
      (tag 6 (sideN (t1 (var 0)) (t2 (var 0)) (t1 (var 1)) (t2 (var 1))))))

def termN : Emit := bin 4 (constE (.mul (t3 (var 1)) (t3 (var 0)))) (zN (var 1) (var 0))

def weighOut : Emit :=
  tag 8 (.app (.app (.each nTriples (.each nTriples (tag 8 clauseN))) (.one (num 10)))
    (tag 7 (tag 3 (.app (constE (.mul (num 2) (get 0 (num 1))))
      (.app (.each nTriples (.each nTriples (tag 2 termN))) (.app (.one (num 1)) (.app (.one (num 0)) (.one (num 0)))))))))

theorem weigh_out {M : Store} {N K : ℕ} {ts : List (ℕ × ℕ × ℕ)} (h : M 0 = N :: K :: pack id ts) :
    weighOut.out M [] = (wformula ⟨List.range N, endsOf ts⟩ (weightsOf ts) K).code := by
  have l : (endsOf ts).length = ts.length := by simp [endsOf]
  have ge (i : ℕ) : (endsOf ts).getD i (0,0) = ((ts.getD i (0,0,0)).1, (ts.getD i (0,0,0)).2.1) := by
    simp only [endsOf, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases ts[i]? <;> rfl
  have gw (i : ℕ) : (weightsOf ts).getD i 0 = (ts.getD i (0,0,0)).2.2 := by
    simp only [weightsOf, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases ts[i]? <;> rfl
  have two : (constE (.mul (num 2) (get 0 (num 1)))).out M [] = (Poly.const (2 * K)).code := by
    have e := out_const (M := M) (s := []) (a := .mul (num 2) (get 0 (num 1))) (i := 2*K) (by simp [val, h])
    unfold OutP at e
    rw [e]; push_cast; rfl
  have c (i j : ℕ) : clauseN.out M [j, i] = (clause (endsOf ts) i j).code := by
    have z : OutP M [j, i] (zN (var 1) (var 0)) (zv i j) := out_z rfl rfl
    have i0 : (t1 (var 1)).val M [j, i] = ((endsOf ts).getD i (0,0)).1 := by rw [t1_val h, ge]; rfl
    have i1 : (t2 (var 1)).val M [j, i] = ((endsOf ts).getD i (0,0)).2 := by rw [t2_val h, ge]; rfl
    have j0 : (t1 (var 0)).val M [j, i] = ((endsOf ts).getD j (0,0)).1 := by rw [t1_val h, ge]; rfl
    have j1 : (t2 (var 0)).val M [j, i] = ((endsOf ts).getD j (0,0)).2 := by rw [t2_val h, ge]; rfl
    exact (z.mul (z.sub (out_const rfl))).eq.and (z.eq.or ((out_side i0 i1 j0 j1).lt.and (out_side j0 j1 i0 i1).lt))
  have t (i j : ℕ) : termN.out M [j, i] =
      (Poly.mul (.const ((weightsOf ts).getD i 0 * (weightsOf ts).getD j 0)) (zv i j)).code := by
    have e := (out_const (M := M) (s := [j, i]) (a := .mul (t3 (var 1)) (t3 (var 0)))
      (i := (weightsOf ts).getD i 0 * (weightsOf ts).getD j 0) (by simp only [val, t3_val h, gw]; rfl)).mul
        (out_z (a := var 1) (b := var 0) (i := i) (j := j) rfl rfl)
    unfold OutP at e
    rw [termN, e]; push_cast; rfl
  unfold wformula
  simp only [weighOut, out_tag, Emit.out, triples_val h, two, c, t, val, ETR.Form.code, Form.code_all, Poly.code_sum, Poly.code,
    ETR.pairs, l, List.flatMap_map, List.map_flatMap, List.flatMap_assoc, List.map_map, Function.comp_def, List.append_assoc,
    List.cons_append, List.nil_append]

theorem weigh_fine : weightGuard.fine = true ∧ weighOut.fine = true := by decide

open scoped Classical in
/-- Write the weighted formula. Other inputs go to a string that is not a sentence. -/
noncomputable def weightMap (x : Charge.Bits) : Charge.Bits :=
  if h : ∃ a : ℕ × ℕ × List (ℕ × ℕ × ℕ), x = weightBits a.1 a.2.1 a.2.2 ∧ Weighted a.1 a.2.2 then
    bits (wformula ⟨List.range h.choose.1, endsOf h.choose.2.2⟩ (weightsOf h.choose.2.2) h.choose.2.1) else noBits

theorem weightMap_value {N K : ℕ} {ts : List (ℕ × ℕ × ℕ)} (g : Weighted N ts) :
    weightMap (weightBits N K ts) = bits (wformula ⟨List.range N, endsOf ts⟩ (weightsOf ts) K) := by
  have h : ∃ a : ℕ × ℕ × List (ℕ × ℕ × ℕ), weightBits N K ts = weightBits a.1 a.2.1 a.2.2 ∧ Weighted a.1 a.2.2 := ⟨(N, K, ts), rfl, g⟩
  have e := weightBits_injective h.choose_spec.1
  rw [weightMap, dif_pos h, ← e.1, ← e.2.1, ← e.2.2]

theorem weightMap_other {x : Charge.Bits} (h : ∀ N K ts, Weighted N ts → x ≠ weightBits N K ts) : weightMap x = noBits :=
  dif_neg fun ⟨a, e, g⟩ => h a.1 a.2.1 a.2.2 g e

theorem weight_stack : StackTime weightMap := by
  refine select_stack (g := weightGuard) (o := weighOut) (G := fun xs => ∃ N K ts, xs = N :: K :: pack id ts ∧ Weighted N ts)
    weigh_fine.1 weigh_fine.2 (fun xs M h => by rw [weight_guard, h]) ?_ fun x h => ?_
  · rintro _ ⟨N, K, ts, rfl, g⟩
    rw [weigh_out (M := single (N :: K :: pack id ts)) (Function.update_self _ _ _)]
    exact weightMap_value g
  · exact weightMap_other fun N K ts g => h _ ⟨N, K, ts, rfl, g⟩

theorem not_sentence : ¬etrLanguage noBits := by
  rintro ⟨φ, e, -⟩
  have e := fields_injective e
  cases φ <;> simp [ETR.Form.code] at e

theorem weight_correct (x : Charge.Bits) : weightLanguage x ↔ etrLanguage (weightMap x) := by
  by_cases h : ∃ N K ts, x = weightBits N K ts ∧ Weighted N ts
  · obtain ⟨N, K, ts, rfl, g⟩ := h
    rw [weightMap_value g, language_bits, weight_language g]
    have wf : Arrangement.Serial.Wf ⟨List.range N, endsOf ts⟩ := fun e he =>
      ⟨List.mem_range.mpr (g.1.1 e he).1, List.mem_range.mpr (g.1.1 e he).2⟩
    exact ⟨fun ⟨_, a⟩ => (wmember _ wf _ _).mp a, fun a => ⟨wf, (wmember _ wf _ _).mpr a⟩⟩
  · rw [weightMap_other fun N K ts g e => h ⟨N, K, ts, e, g⟩]
    exact iff_of_false (fun ⟨N, K, ts, e, g, _⟩ => h ⟨N, K, ts, e, g⟩) not_sentence

/-- Corollary 5.4 on bit lists. Stretchability of wiring diagrams reduces to
the straight threshold with positive integer weights, already with all
weights one, and that threshold reduces to true existential sentences over
the reals. Both maps run in polynomial time on a multitape Turing machine. -/
theorem weighted_tape : (PolyTime (unitMap ∘ DenseOut.translate) ∧ ∀ x, stretchLanguage x ↔ weightLanguage (unitMap (DenseOut.translate x))) ∧
    PolyTime weightMap ∧ ∀ y, weightLanguage y ↔ etrLanguage (weightMap y) :=
  ⟨⟨(dense_stack.comp unit_stack).polyTime, fun x => (straight_between.1 x).trans (unit_correct _)⟩, weight_stack.polyTime, weight_correct⟩

end MRCN.Num
