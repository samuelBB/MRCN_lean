import MRCN.CubicOut
import MRCN.SatTape
import MRCN.SatHard

/-! # Theorem 1.3 on a Turing machine

`cubicPlan` is the second reduction of Theorem 1.3 in the numerical language,
for a fixed gap scale and for the scale equal to the number of edges. An input
that fails the test is first replaced by a single edge, so every later step
works on a simple graph. Together with `SatTape` this gives both halves of
Theorem 1.3 with polynomial time on a deterministic multitape machine. -/
set_option autoImplicit false
namespace MRCN.Num
open Finset (range sum_congr)
open Split hiding no
open Exp Charge DenseOut StarOut Incidence.Wiring
open Split.Chain.Lists (Fine core' copied outFields start_fits copied_length unspell_all)
open PlanarOut (Data bitSize)

/-! ## The program -/

section
variable (K X : Exp) (d : ℕ)

/-- The input is a simple graph with usable numbers and property X. -/
def testN : Exp := .and guard (.and (.and (lt (num 0) nEdges) (.and (no (lt (.mul (num 2) nEdges) (get 0 (num 0)))) (no (lt nEdges cutN)))) X)
/-- One edge on two vertices. -/
def edgeN : Emit := .app (pairN (num 2) (num 0)) (pairN (num 0) (num 1))
def flagN : Exp := get 6 (num 0)

def firstPlan : Plan := .seq (.set 6 (.one (testN X))) (.seq (.set 1 edgeN) (.seq (.set 0 (choose flagN 0 1))
  (.seq (.set 1 (copyN K)) (.seq (.set 3 (blankN (baseN K))) (.seq (.set 1 startN) (.set 3 (blankN (.add (len 3) (num 2)))))))))
def loopPlan : Plan := .iter (.sub (wideN K) (num 1)) (roundN (baseN K))
def lastPlan : Plan := .seq (.set 2 (finalN K d)) (.seq (.set 5 noneN) (.set 5 (choose flagN 2 5)))
def cubicPlan : Plan := .seq (firstPlan K X) (.seq (loopPlan K) (lastPlan K d))

/-- A bound for the stores of the loop, from a bound for the first store. -/
def roomPoly : Bound := .input + (.fixed 2*(.fixed 200*K.wide (.fixed 0)*(.input*(.fixed 2*.input + .fixed 2) + .fixed 1) + .fixed 5) + .fixed 6)
def cubicPoly : Bound := (lastPlan K d).grow.after ((roomPoly K).after (firstPlan K X).grow)
end

theorem cubicPlan_fine {K X : Exp} (d : ℕ) (k1 : K.fine = true) (k2 : K.small = true) (x1 : X.fine = true) :
    (cubicPlan K X d).fine = true := by
  have r := round_fine (P := baseN K) (by simp only [baseN, copiesN, Exp.fine, k1, Bool.and_true, Bool.true_and]; decide)
  simp only [cubicPlan, loopPlan, Plan.fine, r, Bool.and_true, Bool.and_eq_true]
  refine ⟨?_, ?_, ?_⟩
  · simp only [firstPlan, testN, copyN, blankN, baseN, copiesN, Plan.fine, Emit.fine, Exp.fine, Exp.small, Exp.and, k1, k2, x1, Bool.and_true, Bool.true_and]
    decide
  · simp only [wideN, copiesN, Exp.fine, Exp.small, k1, k2, Bool.and_true, Bool.true_and]
    decide
  · simp only [lastPlan, finalN, topN, fanRowN, wrapN, boundN, cutoffN, chooseN, lowN, sizeN, fanN, wideN, baseN, copiesN, pairN,
      Plan.fine, Emit.fine, Exp.fine, Exp.small, k1, k2, Bool.and_true, Bool.true_and]
    decide

/-! ## Correctness and size -/

theorem run_set {r : Slot} {c : Emit} {M : Store} {l : List ℕ} (h : c.out M [] = l) :
    (Plan.set r c).run M = Function.update M r l := by rw [Plan.run, h]
theorem run_seq (p q : Plan) (M : Store) : (Plan.seq p q).run M = q.run (p.run M) := rfl

/-- What the scale K and the test X compute. -/
structure Spec (K X : Exp) (k : Data → ℕ) (G : Data → Prop) : Prop where
  scale : ∀ a, Fine a → Fixed K (code a) (k a)
  pos : ∀ a, Fine a → 1 ≤ k a
  test : ∀ a (M : Store) s, M 0 = code a → Fine a → (X.Tr M s ↔ G a)

variable {K X : Exp} {k : Data → ℕ} {G : Data → Prop} (S : Spec K X k G) (d : ℕ)
include S

theorem test_iff (M : Store) (s : List ℕ) : (testN X).Tr M s ↔ ∃ a, M 0 = code a ∧ Fine a ∧ G a := by
  have key {a : Data} (h : M 0 = code a) : (Exp.and (lt (num 0) nEdges) (.and (no (lt (.mul (num 2) nEdges) (get 0 (num 0))))
      (no (lt nEdges cutN)))).Tr M s ↔ 0 < a.2.2.length ∧ a.1 ≤ 2*a.2.2.length ∧ a.2.1 ≤ a.2.2.length := by
    have g : (M 0).getD 0 0 = a.1 := by rw [h]; rfl
    simp only [tr_and, tr_no, tr_lt, val, edge_val h, cut_val h, g, not_lt]
  rw [testN, tr_and, tr_and, guard_spec]
  constructor
  · rintro ⟨⟨N, c, es, h, p⟩, q, x⟩
    have h : M 0 = code (N, c, es) := h
    have f : Fine (N, c, es) := ⟨p, (key h).mp q⟩
    exact ⟨_, h, f, (S.test _ M s h f).mp x⟩
  · rintro ⟨a, h, f, g⟩
    exact ⟨⟨a.1, a.2.1, a.2.2, h, f.1⟩, (key h).mpr f.2, (S.test _ M s h f).mpr g⟩

omit S in
theorem edge_fine : Fine (2, 0, [(0, 1)]) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp

/-- The store after the first part. -/
theorem first_run (xs : List ℕ) : let L := (firstPlan K X).run (single xs)
    ∃ a, Fine a ∧ Rep (code a) L (Split.Chain.Lists.start (40*k a*a.1) (copied (40*k a) a.1 a.2.2)) ∧
      ((flagN.Tr L [] ∧ G a ∧ xs = code a) ∨ (¬flagN.Tr L [] ∧ ¬∃ b, xs = code b ∧ Fine b ∧ G b)) := by
  classical
  let t := (testN X).val (single xs) []
  let M1 : Store := Function.update (single xs) 6 [t]
  let M2 : Store := Function.update M1 1 (code (2, 0, [(0, 1)]))
  have s0 : M2 0 = xs := by
    simp only [M2, M1]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact Function.update_self _ _ _
  have tr : flagN.Tr M2 [] ↔ ∃ b, xs = code b ∧ Fine b ∧ G b := by
    have : flagN.Tr M2 [] ↔ (testN X).Tr (single xs) [] := Iff.rfl
    rw [this, test_iff S]; exact Iff.rfl
  obtain ⟨a, fa, ha, cs⟩ : ∃ a, Fine a ∧ (choose flagN 0 1).out M2 [] = code a ∧
      ((flagN.Tr M2 [] ∧ G a ∧ xs = code a) ∨ (¬flagN.Tr M2 [] ∧ ¬∃ b, xs = code b ∧ Fine b ∧ G b)) := by
    rw [choose_out, s0]
    by_cases h : flagN.Tr M2 []
    · obtain ⟨b, e, f, g⟩ := tr.mp h
      exact ⟨b, f, by rw [if_pos h, e], .inl ⟨h, g, e⟩⟩
    · exact ⟨_, edge_fine, by rw [if_neg h]; rfl, .inr ⟨h, fun g => h (tr.mpr g)⟩⟩
  have hK := S.scale a fa
  let M3 : Store := Function.update M2 0 (code a)
  let M4 : Store := Function.update M3 1 (flat (copied (40*k a) a.1 a.2.2))
  let M5 : Store := Function.update M4 3 (List.replicate (40*k a*a.1) 0)
  let N := Split.Chain.Lists.start (40*k a*a.1) (copied (40*k a) a.1 a.2.2)
  let M6 : Store := Function.update M5 1 (flat N.es)
  let M7 : Store := Function.update M6 3 (List.replicate N.n 0)
  have e4 : (copyN K).out M3 [] = flat (copied (40*k a) a.1 a.2.2) := copy_out rfl fa hK
  have e5 : (blankN (baseN K)).out M4 [] = List.replicate (40*k a*a.1) 0 := by
    rw [blank_out, base_val (a := a) rfl fa hK]
  have l5 : (M5 3).length = 40*k a*a.1 := List.length_replicate
  have e6 : startN.out M5 [] = flat N.es := start_out rfl l5
  have e7 : (blankN (.add (len 3) (num 2))).out M6 [] = List.replicate N.n 0 := by
    rw [blank_out]
    have : (Exp.add (len 3) (num 2)).val M6 [] = (M5 3).length + 2 := rfl
    rw [this, l5]; rfl
  have run : (firstPlan K X).run (single xs) = M7 := by
    rw [firstPlan, run_seq, run_set (l := [t]) rfl, run_seq, run_set (l := code (2, 0, [(0, 1)])) rfl, run_seq, run_set ha, run_seq,
      run_set e4, run_seq, run_set e5, run_seq, run_set e6, run_set e7]
  intro L
  have hL : L = M7 := run
  rw [hL]
  refine ⟨a, fa, ⟨rfl, rfl, ?_, rfl⟩, cs⟩
  exact List.length_replicate

/-- The whole program: its output and a bound for all its stores. -/
theorem cubicPlan_run (k1 : K.fine = true) (k2 : K.small = true) (x1 : X.fine = true) {n : ℕ} (xs : List ℕ) (hn : Fits n (single xs)) :
    ((cubicPlan K X d).Safe ((cubicPoly K X d).eval n) (single xs) ∧ Fits ((cubicPoly K X d).eval n) ((cubicPlan K X d).run (single xs))) ∧
    ((∃ a, xs = code a ∧ Fine a ∧ G a ∧ (cubicPlan K X d).run (single xs) 5 = outFields (k a) d a) ∨
      ((¬∃ b, xs = code b ∧ Fine b ∧ G b) ∧ (cubicPlan K X d).run (single xs) 5 = [0, 1])) := by
  classical
  have fine := cubicPlan_fine d k1 k2 x1
  simp only [cubicPlan, Plan.fine, Bool.and_eq_true] at fine
  obtain ⟨a1, a2⟩ := (firstPlan K X).safe_straight rfl fine.1 hn
  obtain ⟨a, fa, r, cs⟩ := first_run S xs
  obtain ⟨L, hL⟩ : ∃ L, L = (firstPlan K X).run (single xs) := ⟨_, rfl⟩
  obtain ⟨n1, hn1⟩ : ∃ n1, n1 = (firstPlan K X).grow.eval n := ⟨_, rfl⟩
  rw [← hL] at r cs a2
  rw [← hn1] at a1 a2
  have hK := S.scale a fa
  have hk := S.pos a fa
  have l0 : L 0 = code a := r.source
  have bk : k a ≤ (K.wide (.fixed 0)).eval n1 := by
    have := (K.bound (s := []) a2 k1 (q := .fixed 0) fun x h => absurd h List.not_mem_nil).2 k2
    rwa [hK L [] l0] at this
  have bs : bitSize a ≤ n1*(2*n1+2) + 1 := by
    have f0 := a2 0
    rw [l0] at f0
    exact encode_le f0.1 f0.2
  obtain ⟨m, hm⟩ : ∃ m, m = (roomPoly K).eval n1 := ⟨_, rfl⟩
  have em : m = n1 + (2*(200*(K.wide (.fixed 0)).eval n1*(n1*(2*n1+2) + 1) + 5) + 6) := hm
  have room : 2*(80*k a*bitSize a + 5 + 3*((copied (40*k a) a.1 a.2.2).length - 1)) + 6 ≤ m := by
    have b := Split.Chain.Lists.budget (k := k a) a
    change _ ≤ 200*k a*bitSize a + 5 at b
    have c : 200*k a*bitSize a ≤ 200*(K.wide (.fixed 0)).eval n1*(n1*(2*n1+2) + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ bk) bs
    omega
  have le1 : n1 ≤ m := by omega
  have lim : (Exp.sub (wideN K) (num 1)).val L [] = (copied (40*k a) a.1 a.2.2).length - 1 := by
    rw [copied_length]
    simp only [val, wide_val l0 hK, Split.Chain.Lists.fW]
  obtain ⟨b1, b2, b3, b4⟩ := rounds_near r (P := baseN K) (fun M s h => base_val h fa hK s) (start_fits fa hk) room (a2.mono le1)
  obtain ⟨R, hR⟩ : ∃ R, R = (loopPlan K).run L := ⟨_, rfl⟩
  have eR : R = (roundN (baseN K)).run^[(copied (40*k a) a.1 a.2.2).length - 1] L := by
    simp only [hR, loopPlan, Plan.run, lim]
  rw [← eR] at b2 b3 b4
  have core : Rep (code a) R (core' (k a) a) := b3
  have safe2 : (loopPlan K).Safe m L := ⟨a2.mono le1, by rw [lim]; exact b1⟩
  obtain ⟨c1, c2⟩ := (lastPlan K d).safe_straight rfl fine.2.2 b2
  have le2 : m ≤ (lastPlan K d).grow.eval m := Plan.le_grow _ _
  have eg : (cubicPoly K X d).eval n = (lastPlan K d).grow.eval m := by
    rw [cubicPoly, Bd.after, Bd.after, hm, hn1]
  have all : (cubicPlan K X d).run (single xs) = (lastPlan K d).run R := by rw [cubicPlan, run_seq, run_seq, ← hL, ← hR]
  have safe : (cubicPlan K X d).Safe ((cubicPoly K X d).eval n) (single xs) := by
    rw [eg]
    refine ⟨a1.mono (le1.trans le2), ?_⟩
    rw [← hL]
    refine ⟨safe2.mono le2, ?_⟩
    rw [← hR]
    exact c1
  refine ⟨⟨safe, by rw [all, eg]; exact c2⟩, ?_⟩
  have pp : (core' (k a) a).p = 40*k a*a.1 := by
    have np (N : Split.Chain.Lists.Net) : (next N).p = N.p := by unfold next; split <;> rfl
    have it (N : Split.Chain.Lists.Net) (i : ℕ) : (next^[i] N).p = N.p := by
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply', np, ih]
    change (Split.Chain.Lists.Net.run _ _).p = _
    rw [run_next, it]; rfl
  have o := final_out d core.source fa hK core.edges core.verts pp core.last
  have final : (cubicPlan K X d).run (single xs) 5 = if flagN.Tr L [] then outFields (k a) d a else [0, 1] := by
    rw [all, lastPlan, run_seq, run_set o, run_seq, run_set (show noneN.out _ [] = [0, 1] from rfl), run_set choose_out, Function.update_self]
    refine if_congr ?_ rfl rfl
    change (R 6).getD 0 0 ≠ 0 ↔ (L 6).getD 0 0 ≠ 0
    rw [b4]
  rw [final]
  rcases cs with ⟨t, g, e⟩ | ⟨t, e⟩
  · exact .inl ⟨a, e, fa, g, if_pos t⟩
  · exact .inr ⟨e, if_neg t⟩

theorem cubic_stack (k1 : K.fine = true) (k2 : K.small = true) (x1 : X.fine = true) {f : Charge.Bits → Charge.Bits}
    (yes : ∀ a, Fine a → G a → f (graphBits a.1 a.2.1 a.2.2) = encodeFields (outFields (k a) d a))
    (other : ∀ x, (∀ a, Fine a → G a → x ≠ graphBits a.1 a.2.1 a.2.2) → f x = noBits) : StackTime f := by
  refine .plan (cubicPlan K X d) 5 noBits (cubicPoly K X d) (cubicPlan_fine d k1 k2 x1)
    (fun xs => (cubicPlan_run S d k1 k2 x1 xs (single_fits xs)).1) (fun xs => ?_) fun x h => other x fun a _ _ e => h _ e
  rcases (cubicPlan_run S d k1 k2 x1 xs (single_fits xs)).2 with ⟨a, e, fa, g, r⟩ | ⟨n, r⟩
  · rw [r, e]; exact yes a fa g
  · rw [r]
    exact other _ fun a fa g e => n ⟨a, fields_injective e, fa, g⟩

/-! ## The two programs of Theorem 1.3 -/

omit S in
theorem no_decode {x : Charge.Bits} (h : StarOut.decode x = none) : (checked x).1 = none := by
  rw [checked_spec, h]; rfl

omit S in
/-- The gap program with a fixed scale. -/
theorem gap_stack {k : ℕ} (hk : 1 ≤ k) (d : ℕ) : StackTime fun x => (Split.Chain.Lists.program k d x).1 := by
  refine cubic_stack (K := num k) (X := num 1) (k := fun _ => k) (G := fun _ => True)
    ⟨fun _ _ _ _ _ => rfl, fun _ _ => hk, fun _ _ _ _ _ => by simp [Tr, val]⟩ d rfl rfl rfl (fun a h _ => ?_) fun x h => ?_
  · dsimp only
    rw [Split.Chain.Lists.program_fine hk h, ← Split.Chain.Lists.fields_value hk h]
  · dsimp only
    cases e : StarOut.decode x with
    | none => simp only [Split.Chain.Lists.program, no_decode e]
    | some a =>
      obtain ⟨n, c, es⟩ := a
      obtain ⟨rfl, p⟩ := (decode_iff x n c es).mp e
      exact Split.Chain.Lists.program_other (a := (n, c, es)) p fun f => h _ f trivial rfl

/-- The number of ends of edges at the vertex in variable 0. -/
def endsN : Exp := .sum nEdges (.add (.eq (tailAt (var 0)) (var 1)) (.eq (headAt (var 0)) (var 1)))
/-- Every vertex has degree three. -/
def cubicN : Exp := .eq (.sum vertN (.eq endsN (num 3))) vertN

open Split.Chain.Lists.Exact (good ends scale good_iff)

omit S in
theorem cubic_spec : Spec nEdges cubicN scale (fun a => good a = a.1) where
  scale a _ M s h := edge_val h s
  pos _ f := f.2.1
  test a M s h f := by
    have v (s : List ℕ) : vertN.val M s = a.1 := vert_val h s f.2.2.1
    simp only [cubicN, tr_eq, endsN, val, eq_val, v, edge_val h, tail0_val h, head0_val h, List.getD_cons_zero, List.getD_cons_succ]
    rfl

omit S in
/-- The exact program, whose scale is the number of edges. -/
theorem exact_stack (d : ℕ) : StackTime fun x => (Split.Chain.Lists.Exact.program d x).1 := by
  refine cubic_stack cubic_spec d (by decide) (by decide) (by decide) (fun a h g => ?_) fun x h => ?_
  · dsimp only
    rw [Split.Chain.Lists.Exact.program_cubic d h ((good_iff h.1 a.2.1).mp g), ← Split.Chain.Lists.fields_value h.2.1 h]
  · dsimp only
    cases e : StarOut.decode x with
    | none => simp only [Split.Chain.Lists.Exact.program, no_decode e]
    | some a =>
      obtain ⟨n, c, es⟩ := a
      obtain ⟨rfl, p⟩ := (decode_iff x n c es).mp e
      exact Split.Chain.Lists.Exact.program_other d (a := (n, c, es)) p fun f => h _ f.1 ((good_iff p c).mpr f.2) rfl

/-! ## Both reductions from 3SAT -/

open Split.Sat (satYes satNo gapScale scale_pos exact_iff scheme_decides_sat)
open Split.Chain.Lists (cubicCross)

omit S in
/-- The hardness half of Theorem 1.3 on bit lists. A multitape Turing machine
computes the reduction from 3SAT in polynomial time. The output is a connected
cubic graph (d = 1), or a connected 2-degenerate graph with two vertices of
degree two and all others of degree three (d = 0). -/
theorem cubic_tape {d : ℕ} (hd : d ≤ 1) :
    PolyTime (fun x => (chain Split.Sat.program (Split.Chain.Lists.Exact.program d) x).1) ∧
    ∀ (κ : Kind) x, satYes x ↔ cubicCross κ d (chain Split.Sat.program (Split.Chain.Lists.Exact.program d) x).1 :=
  ⟨(sat_stack.comp (exact_stack d)).polyTime, fun κ x => exact_iff hd κ x⟩

omit S in
/-- The approximation half of Theorem 1.3 on bit lists. For fixed b and q, a
multitape Turing machine computes the reduction in polynomial time. Its output
is a graph of the stated class with a threshold N', and any value within the
factor 1 - 1/(49k²) below one of the three optima separates satisfiable
formulas from formulas in which every assignment violates a fraction 1/q of
the clauses. -/
theorem scheme_tape {b q : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q) {d : ℕ} (hd : d ≤ 1) :
    PolyTime (fun x => (chain Split.Sat.program (Split.Chain.Lists.program (gapScale b q) d) x).1) ∧
    ∀ x, satYes x ∨ satNo b q x → ∃ N N' es, ∃ h : Plain N es,
      (chain Split.Sat.program (Split.Chain.Lists.program (gapScale b q) d) x).1 = graphBits N N' es ∧
      (d = 1 → Split.ConnectedCubic (table N es h.1)) ∧ (d = 0 → Split.TwoShort (table N es h.1)) ∧
      ∀ (κ : Kind) (z : ℝ), Split.Chain.ratio (gapScale b q) * κ.best (table N es h.1) ≤ z → z ≤ κ.best (table N es h.1) →
        (satYes x ↔ (N':ℝ) - 1 < z) :=
  ⟨(sat_stack.comp (gap_stack (scale_pos hb hq) d)).polyTime, scheme_decides_sat hb hq hd⟩

end MRCN.Num
