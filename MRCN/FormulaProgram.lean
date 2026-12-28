import MRCN.FormulaCode

/-! # A counted program that writes the existential formula (2.1)

On every bit string the program validates the graph, renumbers its vertices
by positions in the edge list, and writes the membership formula. This is a
charged reduction from the straight crossing threshold to the language of
true existential sentences. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.ETR
open Finset Split Costed Charge Charge.Bound DenseOut StarOut Split.Cert Split.Chain.Lists Split.ScorerRuntime
open Incidence.Wiring Incidence.Wiring.Header
open PlanarOut (Data bitSize)

section
variable {α : Type} {P : α → Prop} {sz : α → ℕ}

/-- Programs that write polynomials and formulas. -/
abbrev PE (P : α → Prop) (sz : α → ℕ) (p : α → Poly) := Emit P sz fun a => (p a).code
abbrev FE (P : α → Prop) (sz : α → ℕ) (p : α → Form) := Emit P sz fun a => (p a).code

def tag {f : α → List ℕ} (c : ℕ) (x : Emit P sz f) : Emit P sz fun a => c :: f a :=
  ((Emit.one (.num c)).append x).cast fun _ _ => rfl

variable {f g : α → ℕ} {p q : α → Poly} {φ ψ : α → Form}

def varE (x : Calc P sz f) : PE P sz fun a => .var (f a) := tag 0 (.one x)
def constE (x : Calc P sz f) : PE P sz fun a => .const (f a) :=
  (tag 1 ((Emit.one x).append (.one (.num 0)))).cast fun a _ => by simp [Poly.code]
def addE (x : PE P sz p) (y : PE P sz q) : PE P sz fun a => .add (p a) (q a) := tag 2 (x.append y)
def subE (x : PE P sz p) (y : PE P sz q) : PE P sz fun a => .sub (p a) (q a) := tag 3 (x.append y)
def mulE (x : PE P sz p) (y : PE P sz q) : PE P sz fun a => .mul (p a) (q a) := tag 4 (x.append y)
def eqE (x : PE P sz p) : FE P sz fun a => .eq (p a) := tag 5 x
def ltE (x : PE P sz p) : FE P sz fun a => .lt (p a) := tag 6 x
def leE (x : PE P sz p) : FE P sz fun a => .le (p a) := tag 7 x
def andE (x : FE P sz φ) (y : FE P sz ψ) : FE P sz fun a => .and (φ a) (ψ a) := tag 8 (x.append y)
def orE (x : FE P sz φ) (y : FE P sz ψ) : FE P sz fun a => .or (φ a) (ψ a) := tag 9 (x.append y)

def pairC (x : Calc P sz f) (y : Calc P sz g) : Calc P sz fun a => Nat.pair (f a) (g a) :=
  (x.less y ((y.mul y).add x) (((x.mul x).add x).add y)).cast fun _ _ => rfl

def zE (x : Calc P sz f) (y : Calc P sz g) : PE P sz fun a => zv (f a) (g a) :=
  varE (((Calc.num 3).mul (pairC x y)).add (.num 2))
def xE (x : Calc P sz f) : PE P sz fun a => xv (f a) := varE ((Calc.num 3).mul x)
def yE (x : Calc P sz f) : PE P sz fun a => yv (f a) := varE (((Calc.num 3).mul x).add (.num 1))

variable {a b c d : α → ℕ}

def detE (x : Calc P sz a) (y : Calc P sz b) (z : Calc P sz c) : PE P sz fun t => detP (a t) (b t) (c t) :=
  addE (addE (mulE (subE (yE x) (yE y)) (xE z)) (mulE (subE (xE y) (xE x)) (yE z)))
    (subE (mulE (xE x) (yE y)) (mulE (yE x) (xE y)))

def sideE (x : Calc P sz a) (y : Calc P sz b) (z : Calc P sz c) (w : Calc P sz d) :
    PE P sz fun t => sideP (a t, b t) (c t, d t) := mulE (detE x y z) (detE x y w)
end

/-! ## Renumbering -/

/-- Number of ends before i with no earlier or equal copy of the end at i. -/
def lead (p : Case) (i : ℕ) : ℕ :=
  ∑ j ∈ range i, (decide (∀ k < j+1, decide (endAt p.1.2.2 k = endAt p.1.2.2 i) = false)).toNat

theorem lead_eq (p : Case) {i : ℕ} (h : i < 2*p.1.2.2.length) :
    lead p i = place p.1.2.2 (endAt p.1.2.2 i) := by
  have hl : i < (flat p.1.2.2).length := by rw [flat_length]; exact h
  have e : endAt p.1.2.2 i = (flat p.1.2.2)[i] := getD_of_lt _ hl 0
  have m : endAt p.1.2.2 i ∈ flat p.1.2.2 := e ▸ List.getElem_mem hl
  have first := List.getElem_idxOf (List.idxOf_lt_length_of_mem m)
  have at_ : endAt p.1.2.2 ((flat p.1.2.2).idxOf (endAt p.1.2.2 i)) = endAt p.1.2.2 i :=
    (getD_of_lt _ (List.idxOf_lt_length_of_mem m) 0).trans first
  have before {k : ℕ} (hk : k < (flat p.1.2.2).idxOf (endAt p.1.2.2 i)) : endAt p.1.2.2 k ≠ endAt p.1.2.2 i := by
    have kl : k < (flat p.1.2.2).length := hk.trans (List.idxOf_lt_length_of_mem m)
    have n : ((flat p.1.2.2)[k] == endAt p.1.2.2 i) = false := by
      simpa using List.not_of_lt_findIdx (p := (· == endAt p.1.2.2 i)) hk
    have ek : endAt p.1.2.2 k = (flat p.1.2.2)[k] := getD_of_lt _ kl 0
    rw [ek]; simpa using n
  have le : (flat p.1.2.2).idxOf (endAt p.1.2.2 i) ≤ i := by
    by_contra lt
    exact before (not_le.mp lt) rfl
  rw [place, if_pos m]
  set r := (flat p.1.2.2).idxOf (endAt p.1.2.2 i)
  have term (j : ℕ) : (decide (∀ k < j+1, decide (endAt p.1.2.2 k = endAt p.1.2.2 i) = false)).toNat =
      if j < r then 1 else 0 := by
    by_cases hj : j < r
    · rw [if_pos hj, decide_eq_true fun k hk => decide_eq_false (before (by omega))]; rfl
    · rw [if_neg hj, decide_eq_false fun a => by simpa [at_] using a r (by omega)]; rfl
  unfold lead
  simp only [term]
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  have : (range i).filter (· < r) = range r := by ext x; simp; omega
  rw [this, card_range]

section
variable {β : Type} {P : β → Prop} {sz f : β → ℕ} (c : β → Case) (hs : ∀ b, P b → caseSize (c b) ≤ sz b)

def leadC (x : Calc P sz f) : Calc P sz fun b => lead (c b) (f b) :=
  Calc.sum x (noneF (x.idx.add (.num 1))
    (sameF (P := Calc.Under (Calc.Under P f) fun p => p.2 + 1) (sz := Calc.Size (Calc.Size sz))
      (fun q => c q.1.1) (fun _ h => hs _ h.1.1) (x.idx.add (.num 1)).idx x.up.up))
end
attribute [local irreducible] lead

/-! ## The formula -/

abbrev I1 := Calc.Under All fun p => p.1.2.2.length
abbrev I2 := Calc.Under I1 fun p => p.1.1.2.2.length
abbrev Z1 := Calc.Size caseSize
abbrev Z2 := Calc.Size Z1

/-- One clause, with ends given by their renumbered positions. -/
def cell (q : (Case × ℕ) × ℕ) : Form :=
  let L := lead q.1.1
  let e := (L (2*q.1.2), L (2*q.1.2+1))
  let f := (L (2*q.2), L (2*q.2+1))
  .and (.eq (.mul (zv q.1.2 q.2) (.sub (zv q.1.2 q.2) (.const (1:ℕ)))))
    (.or (.eq (zv q.1.2 q.2)) (.and (.lt (sideP e f)) (.lt (sideP f e))))

def iC : Calc I2 Z2 fun q => q.1.2 := mC.idx.up
def jC : Calc I2 Z2 fun q => q.2 := mC.up.idx
def leadI {f : (Case × ℕ) × ℕ → ℕ} (x : Calc I2 Z2 f) : Calc I2 Z2 fun q => lead q.1.1 (f q) :=
  leadC (P := I2) (sz := Z2) (fun q => q.1.1) (fun _ _ => le_rfl) x
def a0 : Calc I2 Z2 fun q => lead q.1.1 (2*q.1.2) := leadI ((Calc.num 2).mul iC)
def a1 : Calc I2 Z2 fun q => lead q.1.1 (2*q.1.2+1) := leadI (((Calc.num 2).mul iC).add (.num 1))
def b0 : Calc I2 Z2 fun q => lead q.1.1 (2*q.2) := leadI ((Calc.num 2).mul jC)
def b1 : Calc I2 Z2 fun q => lead q.1.1 (2*q.2+1) := leadI (((Calc.num 2).mul jC).add (.num 1))

def cellE : FE I2 Z2 cell :=
  andE (eqE (mulE (zE iC jC) (subE (zE iC jC) (constE (.num 1)))))
    (orE (eqE (zE iC jC)) (andE (ltE (sideE a0 a1 b0 b1)) (ltE (sideE b0 b1 a0 a1))))

/-- The capped threshold. The stored target is compared once. -/
def limit (p : Case) : ℕ := min p.1.2.1 (p.1.2.2.length*p.1.2.2.length+1)

def sqC : Calc All caseSize fun p => p.1.2.2.length*p.1.2.2.length+1 := (mC.mul mC).add (.num 1)

def capC : Calc All caseSize limit where
  cost p := sqC.cost p + (leq true p.1.2.1.bits (p.1.2.2.length*p.1.2.2.length+1).bits).2 + (limit p).bits.length + 1
  val := sqC.val
  time := sqC.time + (input + Costed.width sqC.val + 1) + Costed.width sqC.val + 1
  val_le p h := (min_le_right _ _).trans (sqC.val_le p h)
  time_le p h := by
    have a := sqC.time_le p h
    have b := sqC.wide p h
    have c := PlanarOut.threshold_small p.1
    have d := width_le sqC.val ((min_le_right p.1.2.1 _).trans (sqC.val_le p h))
    rw [leq_charge]
    change _ ≤ sqC.time.eval _ + (caseSize p + (Costed.width sqC.val).eval _ + 1) + (Costed.width sqC.val).eval _ + 1
    unfold limit
    dsimp only [caseSize] at *
    omega

def whole (p : Case) : Form := shortFormula p.1.2.2 (limit p)

/-- The numbers written by the program. -/
def tokens (p : Case) : List ℕ :=
  8 :: ((((List.range p.1.2.2.length).flatMap fun i => (List.range p.1.2.2.length).flatMap fun j =>
      8 :: (cell ((p, i), j)).code) ++ [10]) ++
    7 :: 3 :: ((Poly.const ((2 * limit p : ℕ) : ℤ)).code ++
      (((List.range p.1.2.2.length).flatMap fun i => (List.range p.1.2.2.length).flatMap fun j => 2 :: (zv i j).code) ++
        [1, 0, 0])))

def clauses1 : Emit I1 Z1 fun q => (List.range q.1.1.2.2.length).flatMap fun j => 8 :: (cell (q, j)).code :=
  Emit.each mC.up (tag 8 cellE)
def sums1 : Emit I1 Z1 fun q => (List.range q.1.1.2.2.length).flatMap fun j => 2 :: (zv q.2 j).code :=
  Emit.each mC.up (tag 2 (zE iC jC))

def three (a b c : ℕ) : Emit All caseSize fun _ => [a, b, c] :=
  ((Emit.one (.num a)).append ((Emit.one (.num b)).append (.one (.num c)))).cast fun _ _ => rfl

def tokensE : Emit All caseSize tokens :=
  tag 8 (((Emit.each mC clauses1).append (.one (.num 10))).append
    (tag 7 (tag 3 ((constE ((Calc.num 2).mul capC)).append ((Emit.each mC sums1).append (three 1 0 0))))))

theorem tokens_eq (p : Case) : tokens p = (whole p).code := by
  have len : (short p.1.2.2).length = p.1.2.2.length := by simp [short]
  have get {i : ℕ} (hi : i < p.1.2.2.length) :
      (short p.1.2.2).getD i (0,0) = (lead p (2*i), lead p (2*i+1)) := by
    have e := end_pair p.1.2.2 i hi
    rw [lead_eq p (by omega), lead_eq p (by omega), e.1, e.2, getD_of_lt _ (len ▸ hi)]
    simp [short]
  have cellEq {i j : ℕ} (hi : i < p.1.2.2.length) (hj : j < p.1.2.2.length) :
      cell ((p, i), j) = clause (short p.1.2.2) i j := by
    unfold cell clause
    rw [get hi, get hj]
    rfl
  unfold whole shortFormula formula
  dsimp only
  rw [len]
  simp only [Form.code, Form.code_all, Poly.code_sum, Poly.code, tokens, pairs, List.flatMap_map, List.map_flatMap,
    List.flatMap_assoc, List.map_map, Function.comp_def, List.cons_append]
  congr 3
  refine List.flatMap_congr fun i hi => List.flatMap_congr fun j hj => ?_
  rw [cellEq (List.mem_range.mp hi) (List.mem_range.mp hj)]

/-! ## The program -/

/-- A false sentence. -/
def never : Form := .lt (.const 0)
theorem never_false : ¬Holds never := by
  rintro ⟨x, h⟩; simp [never, Form.eval, Poly.eval] at h

def writer : Charge.Map := fun x =>
  let r := checked x
  match r.1 with
  | none => ((emitOrder never.code).1, r.2 + (emitOrder never.code).2)
  | some (N, c, es) =>
    let a : Case := ((payloadNat N, payloadNat c, es.map unspell), [])
    ((emitOrder (tokens a)).1, r.2 + tokensE.total a)

theorem writer_correct (x : List Bool) : crossLanguage .straight x ↔ etrLanguage (writer x).1 := by
  have e := checked_spec x
  cases hd : StarOut.decode x with
  | none =>
    rw [hd, Option.map_none] at e
    simp only [writer, e]
    rw [emitOrder_value, ← encodeFields_eq]
    refine iff_of_false ?_ fun h => never_false ((language_bits never).mp h)
    rintro ⟨N, K, es, h, rfl, -⟩
    rw [(decode_iff _ N K es).mpr ⟨rfl, h⟩] at hd
    cases hd
  | some a =>
    obtain ⟨N, K, es⟩ := a
    rw [hd, Option.map_some] at e
    obtain ⟨hx, p⟩ := (decode_iff x N K es).mp hd
    simp only [writer, e, payloadNat_bits, unspell_all]
    rw [emitOrder_value, ← encodeFields_eq, tokens_eq]
    refine Iff.trans ?_ (language_bits _).symm
    refine Iff.trans ?_ (short_correct p _)
    refine Iff.trans ?_ (cap_iff p K)
    constructor
    · rintro ⟨N', K', es', h, e', le⟩
      obtain ⟨rfl, rfl, rfl⟩ := graphBits_injective (hx.trans e')
      exact le
    · exact fun le => ⟨N, K, es, p, hx.symm, le⟩

def writerSize : Bound := tokensE.size + fixed (emitOrder never.code).1.length
def writerCost : Bound :=
  (cellPoly + testPoly) + (tokensE.time + 3*tokensE.size) + fixed (emitOrder never.code).2

theorem writer_bounds (x : List Bool) :
    (writer x).1.length ≤ writerSize.eval x.length ∧ (writer x).2 ≤ writerCost.eval x.length := by
  have e := checked_spec x
  obtain ⟨cc, -⟩ := checked_cost x
  change _ ≤ (cellPoly + testPoly).eval x.length at cc
  have s : writerSize.eval x.length = tokensE.size.eval x.length + (emitOrder never.code).1.length := rfl
  have t : writerCost.eval x.length = (cellPoly + testPoly).eval x.length +
    (tokensE.time + 3*tokensE.size).eval x.length + (emitOrder never.code).2 := rfl
  rw [s, t]
  cases hd : StarOut.decode x with
  | none =>
    rw [hd, Option.map_none] at e
    simp only [writer, e]
    exact ⟨Nat.le_add_left _ _, by omega⟩
  | some a =>
    obtain ⟨N, K, es⟩ := a
    rw [hd, Option.map_some] at e
    obtain ⟨hx, p⟩ := (decode_iff x N K es).mp hd
    have l : bitSize (N, K, es) = x.length := congrArg List.length hx
    have s1 := tokensE.size_le ((N, K, es), []) trivial
    have s2 := tokensE.total_le ((N, K, es), []) trivial
    dsimp only [caseSize] at s1 s2
    rw [l] at s1 s2
    simp only [writer, e, payloadNat_bits, unspell_all]
    rw [emitOrder_value, ← encodeFields_eq]
    exact ⟨by omega, by omega⟩

/-- Lemma 2.1 on bit strings: the straight crossing threshold reduces to
true existential sentences by a counted program with polynomial bounds. -/
def straightWriter : Charge.Reduction (crossLanguage .straight) etrLanguage writer where
  size := writerSize
  cost := writerCost
  correct := writer_correct
  length_le x := (writer_bounds x).1
  cost_le x := (writer_bounds x).2

/-- Theorem 1.1 on bit strings, relative to stretchability of wiring
diagrams: the straight threshold language lies between two explicit maps. -/
theorem straight_between : (∀ x, stretchLanguage x ↔ crossLanguage .straight (DenseOut.translate x)) ∧
    ∀ y, crossLanguage .straight y ↔ etrLanguage (writer y).1 :=
  ⟨fun x => (DenseOut.translate_correct x).trans (straight_language _).symm, writer_correct⟩
end MRCN.ETR
