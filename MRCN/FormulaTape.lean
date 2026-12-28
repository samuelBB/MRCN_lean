import MRCN.NumberGraph
import MRCN.FormulaProgram
import MRCN.DenseMachine

/-! # The existential formula on a Turing machine (2.1)

`writerPlan` is the program of `FormulaProgram` in the numerical language. It
validates the graph, stores the short vertex numbers, and lists the tokens of
the formula. So the reduction from the straight crossing threshold to true
existential sentences runs in polynomial time on a multitape machine. -/
set_option autoImplicit false
namespace MRCN.Num
open Finset (range sum_congr)
open Split hiding no
open DenseOut StarOut Split.Cert ETR Exp Incidence.Wiring Split.ScorerRuntime
open Split.Chain.Lists (unspell_all)

/-! ## Writing formulas -/

def tag (c : ℕ) (x : Emit) : Emit := .app (.one (num c)) x
def varE (x : Exp) : Emit := tag 0 (.one x)
def constE (x : Exp) : Emit := tag 1 (.app (.one x) (.one (num 0)))
def bin (c : ℕ) (x y : Emit) : Emit := tag c (.app x y)

section
variable {M : Store} {s : List ℕ}

/-- The program lists the code of a polynomial or of a formula. -/
def OutP (M : Store) (s : List ℕ) (x : Emit) (p : Poly) : Prop := x.out M s = p.code
def OutF (M : Store) (s : List ℕ) (x : Emit) (p : ETR.Form) : Prop := x.out M s = p.code

theorem out_tag (c : ℕ) (x : Emit) : (tag c x).out M s = c :: x.out M s := rfl

variable {x y : Emit} {p q : Poly} {φ ψ : ETR.Form}
theorem out_var {a : Exp} {i : ℕ} (h : a.val M s = i) : OutP M s (varE a) (.var i) := by subst h; rfl
theorem out_const {a : Exp} {i : ℕ} (h : a.val M s = i) : OutP M s (constE a) (.const i) := by
  subst h; simp [OutP, constE, tag, Emit.out, val, Poly.code]
theorem OutP.add (h : OutP M s x p) (g : OutP M s y q) : OutP M s (bin 2 x y) (.add p q) := by
  unfold OutP at *; simp [bin, tag, Emit.out, val, Poly.code, h, g]
theorem OutP.sub (h : OutP M s x p) (g : OutP M s y q) : OutP M s (bin 3 x y) (.sub p q) := by
  unfold OutP at *; simp [bin, tag, Emit.out, val, Poly.code, h, g]
theorem OutP.mul (h : OutP M s x p) (g : OutP M s y q) : OutP M s (bin 4 x y) (.mul p q) := by
  unfold OutP at *; simp [bin, tag, Emit.out, val, Poly.code, h, g]
theorem OutP.eq (h : OutP M s x p) : OutF M s (tag 5 x) (.eq p) := by
  unfold OutP OutF at *; simp [tag, Emit.out, val, ETR.Form.code, h]
theorem OutP.lt (h : OutP M s x p) : OutF M s (tag 6 x) (.lt p) := by
  unfold OutP OutF at *; simp [tag, Emit.out, val, ETR.Form.code, h]
theorem OutF.and (h : OutF M s x φ) (g : OutF M s y ψ) : OutF M s (bin 8 x y) (.and φ ψ) := by
  unfold OutF at *; simp [bin, tag, Emit.out, val, ETR.Form.code, h, g]
theorem OutF.or (h : OutF M s x φ) (g : OutF M s y ψ) : OutF M s (bin 9 x y) (.or φ ψ) := by
  unfold OutF at *; simp [bin, tag, Emit.out, val, ETR.Form.code, h, g]

def cantorN (x y : Exp) : Exp := less x y (.add (.mul y y) x) (.add (.add (.mul x x) x) y)
theorem cantorN_val (x y : Exp) : (cantorN x y).val M s = Nat.pair (x.val M s) (y.val M s) := rfl

def zN (x y : Exp) : Emit := varE (.add (.mul (num 3) (cantorN x y)) (num 2))
def xN (x : Exp) : Emit := varE (.mul (num 3) x)
def yN (x : Exp) : Emit := varE (.add (.mul (num 3) x) (num 1))

variable {a b c d : Exp} {i j k l : ℕ}
theorem out_z (h : a.val M s = i) (g : b.val M s = j) : OutP M s (zN a b) (zv i j) := by subst h g; rfl
theorem out_x (h : a.val M s = i) : OutP M s (xN a) (xv i) := by subst h; rfl
theorem out_y (h : a.val M s = i) : OutP M s (yN a) (yv i) := by subst h; rfl

def detN (x y z : Exp) : Emit :=
  bin 2 (bin 2 (bin 4 (bin 3 (yN x) (yN y)) (xN z)) (bin 4 (bin 3 (xN y) (xN x)) (yN z)))
    (bin 3 (bin 4 (xN x) (yN y)) (bin 4 (yN x) (xN y)))
theorem out_det (h1 : a.val M s = i) (h2 : b.val M s = j) (h3 : c.val M s = k) : OutP M s (detN a b c) (detP i j k) :=
  (((out_y h1).sub (out_y h2)).mul (out_x h3) |>.add (((out_x h2).sub (out_x h1)).mul (out_y h3))).add
    (((out_x h1).mul (out_y h2)).sub ((out_y h1).mul (out_x h2)))

def sideN (x y z w : Exp) : Emit := bin 4 (detN x y z) (detN x y w)
theorem out_side (h1 : a.val M s = i) (h2 : b.val M s = j) (h3 : c.val M s = k) (h4 : d.val M s = l) :
    OutP M s (sideN a b c d) (sideP (i, j) (k, l)) := (out_det h1 h2 h3).mul (out_det h1 h2 h4)
end

/-! ## The tokens -/

/-- Short number of the end at place i, for i in variable 0. -/
def leadN : Exp := .sum (var 0) (.all (.add (var 0) (num 1)) (no (.eq (get 0 (.add (var 0) (num 2))) (get 0 (.add (var 2) (num 2))))))
def leadsN : Emit := .each (.mul (num 2) nEdges) (.one leadN)

/-- Variables 1 and 0 are the two edges. The short numbers are in list 1. -/
def cellN : Emit :=
  let e (k o : ℕ) : Exp := get 1 (.add (.mul (num 2) (var k)) (num o))
  bin 8 (tag 5 (bin 4 (zN (var 1) (var 0)) (bin 3 (zN (var 1) (var 0)) (constE (num 1)))))
    (bin 9 (tag 5 (zN (var 1) (var 0))) (bin 8 (tag 6 (sideN (e 1 0) (e 1 1) (e 0 0) (e 0 1))) (tag 6 (sideN (e 0 0) (e 0 1) (e 1 0) (e 1 1)))))

def limitN : Exp :=
  let q := Exp.add (.mul nEdges nEdges) (num 1)
  less (get 0 (num 1)) q (get 0 (num 1)) q

def tokensN : Emit :=
  tag 8 (.app (.app (.each nEdges (.each nEdges (tag 8 cellN))) (.one (num 10)))
    (tag 7 (tag 3 (.app (constE (.mul (num 2) limitN))
      (.app (.each nEdges (.each nEdges (tag 2 (zN (var 1) (var 0))))) (.app (.one (num 1)) (.app (.one (num 0)) (.one (num 0)))))))))

/-- The code of the false sentence. -/
def neverN : Emit := tag 6 (constE (num 0))

def writerPlan : Plan :=
  .seq (.set 1 leadsN) (.seq (.set 2 tokensN) (.seq (.set 3 neverN) (.set 4 (choose guard 2 3))))

theorem writerPlan_fine : writerPlan.fine = true := by decide
theorem writerPlan_straight : writerPlan.straight = true := rfl

section
variable {M : Store} {N c : ℕ} {es : List (ℕ × ℕ)}

theorem end_get (h : M 0 = N :: c :: flat es) (e : Exp) (s : List ℕ) :
    (get 0 (.add e (num 2))).val M s = endAt es (e.val M s) := by
  simp [val, h, endAt]

open scoped Classical in
theorem leadN_val (h : M 0 = N :: c :: flat es) (i : ℕ) (s : List ℕ) :
    leadN.val M (i :: s) = lead ((N, c, es), []) i := by
  simp only [leadN, val, List.getD_cons_zero, lead]
  refine sum_congr rfl fun j _ => ?_
  have t (b : Exp) (hb : (Exp.all (.add (var 0) (num 1)) b).Tr M (j :: i :: s) ∨ ¬(Exp.all (.add (var 0) (num 1)) b).Tr M (j :: i :: s)) :
      (Exp.all (.add (var 0) (num 1)) b).val M (j :: i :: s) = if (Exp.all (.add (var 0) (num 1)) b).Tr M (j :: i :: s) then 1 else 0 := by
    simp only [Tr, Exp.all, val]
    split <;> simp
  rw [t _ (em _)]
  have e : (Exp.all (.add (var 0) (num 1)) (no (.eq (get 0 (.add (var 0) (num 2))) (get 0 (.add (var 2) (num 2)))))).Tr M (j :: i :: s) ↔
      ∀ k < j+1, decide (endAt es k = endAt es i) = false := by
    have g (k : ℕ) : (M 0).getD (k+2) 0 = endAt es k := by simp [h, endAt]
    simp only [tr_all, tr_no, tr_eq, val, g, List.getD_cons_zero, List.getD_cons_succ, decide_eq_false_iff_not]
  by_cases g : ∀ k < j+1, decide (endAt es k = endAt es i) = false
  · rw [if_pos (e.mpr g), decide_eq_true g]; rfl
  · rw [if_neg (fun x => g (e.mp x)), decide_eq_false g]; rfl

theorem leads_out (h : M 0 = N :: c :: flat es) :
    leadsN.out M [] = (List.range (2*es.length)).map fun i => lead ((N, c, es), []) i := by
  simp only [leadsN, Emit.out, val, edges_val h, leadN_val h, List.map_eq_flatMap]

theorem limit_val (h : M 0 = N :: c :: flat es) (s : List ℕ) : limitN.val M s = limit ((N, c, es), []) := by
  simp only [limitN, val, edges_val h, limit, h]
  simp only [List.getD_cons_succ, List.getD_cons_zero]
  split <;> omega

theorem cell_out (g : M 1 = (List.range (2*es.length)).map fun i => lead ((N, c, es), []) i)
    {i j : ℕ} (hi : i < es.length) (hj : j < es.length) (s : List ℕ) :
    cellN.out M (j :: i :: s) = (cell ((((N, c, es), []), i), j)).code := by
  have get (k o r : ℕ) (hr : (j :: i :: s).getD k 0 = r) (hr' : r < es.length) (ho : o < 2) :
      (Exp.get 1 (.add (.mul (num 2) (var k)) (num o))).val M (j :: i :: s) = lead ((N, c, es), []) (2*r+o) := by
    simp only [val, hr, g]
    rw [getD_of_lt _ (by simp; omega)]
    simp
  have z : OutP M (j :: i :: s) (zN (var 1) (var 0)) (zv i j) := out_z rfl rfl
  have i0 := get 1 0 i rfl hi (by decide)
  have i1 := get 1 1 i rfl hi (by decide)
  have j0 := get 0 0 j rfl hj (by decide)
  have j1 := get 0 1 j rfl hj (by decide)
  exact (z.mul (z.sub (out_const rfl))).eq.and (z.eq.or ((out_side i0 i1 j0 j1).lt.and (out_side j0 j1 i0 i1).lt))

theorem tokens_out (h : M 0 = N :: c :: flat es)
    (g : M 1 = (List.range (2*es.length)).map fun i => lead ((N, c, es), []) i) :
    tokensN.out M [] = tokens ((N, c, es), []) := by
  have two : (constE (.mul (num 2) limitN)).out M [] = (Poly.const ((2 * limit ((N, c, es), []) : ℕ) : ℤ)).code :=
    out_const (by simp only [val, limit_val h])
  have z (i j : ℕ) : (zN (var 1) (var 0)).out M [j, i] = (zv i j).code := out_z rfl rfl
  have cells : ((List.range es.length).flatMap fun i => (List.range es.length).flatMap fun j => 8 :: cellN.out M [j, i]) =
      (List.range es.length).flatMap fun i => (List.range es.length).flatMap fun j => 8 :: (cell ((((N, c, es), []), i), j)).code :=
    List.flatMap_congr fun i hi => List.flatMap_congr fun j hj => by
      rw [cell_out g (List.mem_range.mp hi) (List.mem_range.mp hj)]
  simp only [tokensN, out_tag, Emit.out, edges_val h, two, z, cells, tokens, val, List.append_assoc, List.cons_append, List.nil_append]
end

/-- The result of the plan on every list of numbers. -/
theorem writerPlan_run (xs : List ℕ) :
    (∃ N c es, xs = N :: c :: flat es ∧ Plain N es ∧ writerPlan.run (single xs) 4 = tokens ((N, c, es), [])) ∨
    ((¬∃ N c es, xs = N :: c :: flat es ∧ Plain N es) ∧ writerPlan.run (single xs) 4 = never.code) := by
  classical
  have nv (M : Store) : neverN.out M [] = never.code := rfl
  simp only [writerPlan, Plan.run, Function.update_self, choose_out, nv]
  have s0 : single xs 0 = xs := Function.update_self _ _ _
  by_cases h : ∃ N c es, xs = N :: c :: flat es ∧ Plain N es
  · left
    obtain ⟨N, c, es, e, p⟩ := h
    refine ⟨N, c, es, e, p, ?_⟩
    rw [if_pos (guard_spec.mpr ⟨N, c, es, by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide), s0, e], p⟩)]
    simp only [ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_self]
    exact tokens_out (by rw [Function.update_of_ne (by decide), s0, e]) (by simp only [Function.update_self]; exact leads_out (by rw [s0, e]))
  · right
    refine ⟨h, ?_⟩
    rw [if_neg fun t => h (by obtain ⟨N, c, es, e, p⟩ := guard_spec.mp t; exact ⟨N, c, es, by simpa [s0] using e, p⟩)]

theorem writer_value (x : Charge.Bits) : (writer x).1 =
    match StarOut.decode x with
    | none => encodeFields never.code
    | some a => encodeFields (tokens (a, [])) := by
  have e := checked_spec x
  cases hd : StarOut.decode x with
  | none =>
    rw [hd, Option.map_none] at e
    simp only [writer, e]
    rw [emitOrder_value, ← encodeFields_eq]
  | some a =>
    obtain ⟨N, K, es⟩ := a
    rw [hd, Option.map_some] at e
    simp only [writer, e, payloadNat_bits, unspell_all]
    rw [emitOrder_value, ← encodeFields_eq]

/-- The formula writer runs on one multitape machine in polynomial time. -/
theorem writer_stack : StackTime fun x => (writer x).1 := by
  refine .straight writerPlan 4 (encodeFields never.code) writerPlan_straight writerPlan_fine (fun xs => ?_) fun x h => ?_
  · dsimp only
    rw [writer_value]
    rcases writerPlan_run xs with ⟨N, c, es, e, p, r⟩ | ⟨n, r⟩
    · rw [(decode_iff _ N c es).mpr ⟨by rw [e]; rfl, p⟩, r]
    · rw [r]
      cases hd : StarOut.decode (encodeFields xs) with
      | none => rfl
      | some a =>
        obtain ⟨N, c, es⟩ := a
        obtain ⟨e, p⟩ := (decode_iff _ N c es).mp hd
        exact absurd ⟨N, c, es, (fields_injective e).symm, p⟩ n
  · dsimp only
    rw [writer_value]
    cases hd : StarOut.decode x with
    | none => rfl
    | some a =>
      obtain ⟨N, c, es⟩ := a
      exact absurd ((decode_iff _ N c es).mp hd).1.symm (h _)

/-- Lemma 2.1 with machine time: the straight crossing threshold reduces
to true existential sentences by a polynomial-time multitape machine. -/
theorem writer_tape : PolyTime (fun x => (writer x).1) ∧
    ∀ x, crossLanguage .straight x ↔ etrLanguage (writer x).1 := ⟨writer_stack.polyTime, writer_correct⟩

/-- The reduction of Theorem 1.1 in the same sense. -/
theorem dense_stack : StackTime DenseOut.translate :=
  ⟨Machines.Wire.Dense.reduction, Machines.Wire.Dense.clockPoly, Machines.Wire.Dense.reduction_runs⟩

/-- Theorem 1.1 on bit lists. Both maps run in polynomial time on a
multitape Turing machine, so the straight threshold language lies between
stretchability and the existential theory of the reals. -/
theorem straight_tape : (PolyTime DenseOut.translate ∧ ∀ x, stretchLanguage x ↔ crossLanguage .straight (DenseOut.translate x)) ∧
    PolyTime (fun x => (writer x).1) ∧ ∀ y, crossLanguage .straight y ↔ etrLanguage (writer y).1 :=
  ⟨⟨dense_stack.polyTime, straight_between.1⟩, writer_tape⟩

end MRCN.Num
