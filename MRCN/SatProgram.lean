import MRCN.SatCalc

/-! # A counted reduction from 3SAT to cubic MaxCut and to crossings

`program` reads a list of literal codes and writes a simple cubic graph with a
cut threshold. `toCut` states that it reduces 3SAT to the exact cut threshold
on every bit list, and `toCutGap` that it carries a satisfiability gap with
bounded occurrences to a MaxCut gap. These are joined
with the crossing reductions of Theorem 1.3 in `SatHard`. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Split.Sat
open Finset Costed Charge Charge.Bound StarOut DenseOut Incidence.Wiring Split.InputParser Split.ScorerRuntime
open Incidence.Wiring.Header (leq leq_charge)
open Chain.Lists (cutYes cutNo cubicCross GapReduction)

/-! ## The shape test -/

def shapeC : Calc (fun _ : List ℕ => True) sz fun ks =>
    (if 3*size ks = ks.length then 1 else 0) * (if 0 < ks.length then 1 else 0) :=
  (Chain.Lists.Exact.same ((Calc.num 3).mul cM) cLen).mul ((Calc.num 0).less cLen (.num 1) (.num 0))
def twoC : Calc (fun _ : List ℕ => True) sz fun ks => 2*ks.length := (Calc.num 2).mul cLen

def guard (fs : List Field) : Bool × ℕ :=
  let ks := fs.map payloadNat
  let r := every (fun f => leq false f (2*ks.length).bits) fs
  (decide ((if 3*size ks = ks.length then 1 else 0) * (if 0 < ks.length then 1 else 0) = 1) && r.1,
    shapeC.cost ks + twoC.cost ks + r.2 + 1)

theorem guard_spec (ks : List ℕ) : (guard (ks.map Nat.bits)).1 = true ↔ Proper ks := by
  simp only [guard, nat_back, Bool.and_eq_true, decide_eq_true_eq, every_spec, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, less_bits, Proper]
  by_cases a : 3*size ks = ks.length <;> by_cases b : 0 < ks.length <;> simp [a, b]

def guardPoly : Bound := shapeC.time + twoC.time + (input*(input + width (fixed 2*input) + 2) + 1) + 1

theorem guard_cost (ks : List ℕ) : (guard (ks.map Nat.bits)).2 ≤ guardPoly.eval (sz ks) := by
  have e : guardPoly.eval (sz ks) = shapeC.time.eval (sz ks) + twoC.time.eval (sz ks) +
    (sz ks*(sz ks + (width (fixed 2*input)).eval (sz ks) + 2) + 1) + 1 := rfl
  rw [e]
  have c : ks.length ≤ sz ks := count_small ks
  have w : (2*ks.length).bits.length ≤ (width (fixed 2*input)).eval (sz ks) :=
    width_le (fixed 2*input) (Nat.mul_le_mul_left 2 c)
  have r := every_cost (fun f => leq false f (2*ks.length).bits) (ks.map Nat.bits)
    (sz ks + (width (fixed 2*input)).eval (sz ks) + 1) fun f hf => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hf
      have : k.bits.length ≤ sz ks := bits_small hk
      rw [leq_charge]; omega
  rw [List.length_map] at r
  have r' := Nat.mul_le_mul_right (sz ks + (width (fixed 2*input)).eval (sz ks) + 1 + 1) c
  have a := shapeC.time_le ks trivial
  have b := twoC.time_le ks trivial
  simp only [guard, nat_back]
  have : sz ks*(sz ks + (width (fixed 2*input)).eval (sz ks) + 1 + 1) = sz ks*(sz ks + (width (fixed 2*input)).eval (sz ks) + 2) := rfl
  omega

/-! ## The program -/

def program : Charge.Map := fun x =>
  let r := numbers x
  match r.1 with
  | none => (noBits, r.2 + noBits.length)
  | some fs =>
    let g := guard fs
    let ks := fs.map payloadNat
    if g.1 then ((emitOrder (outs ks)).1, r.2 + g.2 + outsE.total ks) else (noBits, r.2 + g.2 + noBits.length)

theorem program_proper {ks : List ℕ} (h : Proper ks) :
    (program (encodeFields ks)).1 = graphBits (64*size ks) (92*size ks) (edges ks) := by
  simp only [program, numbers_encode, (guard_spec ks).mpr h, if_true, nat_back]
  rw [emitOrder_value, ← encodeFields_eq]; rfl

theorem program_other {x : Bits} (h : ¬∃ ks, x = encodeFields ks ∧ Proper ks) : (program x).1 = noBits := by
  cases e : (numbers x).1 with
  | none => simp only [program, e]
  | some fs =>
    obtain ⟨ks, rfl, rfl⟩ := numbers_some e
    have g : ¬(guard (ks.map Nat.bits)).1 = true := fun t => h ⟨ks, rfl, (guard_spec ks).mp t⟩
    simp only [program, e, if_neg g]

def sizeBound : Bound := outsE.size + 7
def costBound : Bound := numbersPoly + guardPoly + (outsE.time + 3*outsE.size) + 7

theorem program_bounds (x : Bits) :
    (program x).1.length ≤ sizeBound.eval x.length ∧ (program x).2 ≤ costBound.eval x.length := by
  have r := numbers_cost x
  have se : sizeBound.eval x.length = outsE.size.eval x.length + 7 := rfl
  have ce : costBound.eval x.length = numbersPoly.eval x.length + guardPoly.eval x.length +
    (outsE.time + 3*outsE.size).eval x.length + 7 := rfl
  rw [se, ce]
  cases e : (numbers x).1 with
  | none => simp only [program, e, no_length]; omega
  | some fs =>
    obtain ⟨ks, rfl, rfl⟩ := numbers_some e
    have g := guard_cost ks
    change _ ≤ guardPoly.eval (encodeFields ks).length at g
    simp only [program, e, nat_back]
    split
    · rename_i t
      have h := (guard_spec ks).mp t
      have s := outsE.size_le ks h
      have t := outsE.total_le ks h
      rw [emitOrder_value, ← encodeFields_eq]
      dsimp only [sz] at s t ⊢
      exact ⟨by omega, by omega⟩
    · simp only [no_length]
      exact ⟨by omega, by omega⟩

/-! ## The languages -/

/-- Satisfiable 3CNF formulas, as lists of literal codes. -/
def satYes (x : Bits) : Prop := ∃ ks, x = encodeFields ks ∧ Proper ks ∧ ∃ α : ℕ → Bool, ∀ j < size ks, Clause ks α j

open scoped Classical in
/-- Every variable occurs at most b times and every assignment violates at
least one clause in q. -/
def satNo (b q : ℕ) (x : Bits) : Prop := ∃ ks, x = encodeFields ks ∧ Proper ks ∧
  (∀ v, ((range ks.length).filter fun o => name ks o = v).card ≤ b) ∧
  ∀ α : ℕ → Bool, size ks ≤ q * ((range (size ks)).filter fun j => ¬Clause ks α j).card

theorem size_pos {ks : List ℕ} (h : Proper ks) : 0 < size ks := by have := h.1; have := h.2.1; omega

theorem no_cut : ¬cutYes noBits := by
  rintro ⟨n, c, es, p, -, pos, e, -⟩
  obtain ⟨-, -, rfl⟩ := graphBits_injective e
  exact absurd pos (lt_irrefl _)

theorem correct (x : Bits) : satYes x ↔ cutYes (program x).1 := by
  constructor
  · rintro ⟨ks, rfl, h, α, sat⟩
    refine ⟨_, _, _, edges_plain ks, edges_cubic ks, ?_, program_proper h, ?_⟩
    · rw [edges_length]; exact Nat.mul_pos (by decide) (size_pos h)
    · rw [edges_mc]
      exact (formula ks).exact.mpr ⟨α, fun j => (holds_iff ks α j).mpr (sat j j.isLt)⟩
  · intro y
    by_cases p : ∃ ks, x = encodeFields ks ∧ Proper ks
    · obtain ⟨ks, rfl, h⟩ := p
      rw [program_proper h] at y
      obtain ⟨n, c, es, q, -, -, e, le⟩ := y
      obtain ⟨rfl, rfl, rfl⟩ := graphBits_injective e
      rw [edges_mc] at le
      obtain ⟨α, sat⟩ := (formula ks).exact.mp le
      exact ⟨ks, rfl, h, α, fun j hj => (holds_iff ks α ⟨j, hj⟩).mp (sat ⟨j, hj⟩)⟩
    · rw [program_other p] at y
      exact absurd y no_cut

theorem occurrences {ks : List ℕ} (h : Proper ks) {b : ℕ}
    (occ : ∀ v, ((range ks.length).filter fun o => name ks o = v).card ≤ b) (v : ℕ) :
    (univ.filter fun o => (formula ks).var o = v).card ≤ b := by
  refine (card_le_card_of_injOn at' (fun o ho => ?_) at_inj.injOn).trans (occ v)
  simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, mem_range] at ho ⊢
  exact ⟨h.1 ▸ at_lt o, ho⟩

theorem gap_correct {b q : ℕ} {x : Bits} (h : satNo b q x) : cutNo (288*b*q) (program x).1 := by
  classical
  obtain ⟨ks, rfl, p, occ, far⟩ := h
  refine ⟨_, _, _, edges_plain ks, edges_cubic ks, ?_, program_proper p, ?_⟩
  · rw [edges_length]; exact Nat.mul_pos (by decide) (size_pos p)
  rw [edges_mc, edges_length]
  obtain ⟨α, H⟩ := (formula ks).gap (occurrences p occ)
  have f := far α
  have e : ((range (size ks)).filter fun j => ¬Clause ks α j).card ≤ (univ.filter fun j => ¬(formula ks).Holds α j).card := by
    rw [← card_map Fin.valEmbedding]
    refine card_le_card fun j hj => ?_
    obtain ⟨hj, n⟩ := mem_filter.mp hj
    exact mem_map.mpr ⟨⟨j, mem_range.mp hj⟩, mem_filter.mpr ⟨mem_univ _, fun t => n ((holds_iff ks α _).mp t)⟩, rfl⟩
  have g := f.trans (Nat.mul_le_mul_left q e)
  have H' := Nat.mul_le_mul_left q H
  generalize (univ.filter fun j => ¬(formula ks).Holds α j).card = V at *
  generalize mc (formula ks).graph = M at *
  generalize size ks = m at *
  have a : q*(V + 3*b*M) = q*V + 3*b*q*M := by ring
  have c : q*(3*b*(92*m)) = 3*b*q*(92*m) := by ring
  rw [a] at H'
  rw [c] at H'
  calc 288*b*q*M + 96*m = 96*(m + 3*b*q*M) := by ring
    _ ≤ 96*(3*b*q*(92*m)) := Nat.mul_le_mul_left _ ((Nat.add_le_add_right g _).trans H')
    _ = _ := by ring

/-! ## The reductions -/

/-- A charged map between promise problems. -/
structure PairReduction (Yes No Yes' No' : Bits → Prop) (f : Charge.Map) where
  size : Bound
  cost : Bound
  yes : ∀ x, Yes x → Yes' (f x).1
  no : ∀ x, No x → No' (f x).1
  length_le : ∀ x, (f x).1.length ≤ size.eval x.length
  cost_le : ∀ x, (f x).2 ≤ cost.eval x.length

/-- 3SAT to exact MaxCut on simple cubic graphs, on every bit list. -/
def toCut : Charge.Reduction satYes cutYes program where
  size := sizeBound
  cost := costBound
  correct := correct
  length_le x := (program_bounds x).1
  cost_le x := (program_bounds x).2

/-- A satisfiability gap with bounded occurrences gives a cubic MaxCut gap. -/
def toCutGap (b q : ℕ) : PairReduction satYes (satNo b q) cutYes (cutNo (288*b*q)) program where
  size := sizeBound
  cost := costBound
  yes x h := (correct x).mp h
  no _ h := gap_correct h
  length_le x := (program_bounds x).1
  cost_le x := (program_bounds x).2

end MRCN.Split.Sat
