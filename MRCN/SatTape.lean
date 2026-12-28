import MRCN.NumberGraph
import MRCN.SatHard

/-! # The 3SAT reduction on a Turing machine

`satPlan` is the program of `SatProgram` in the numerical language. It tests
the shape of the formula, stores the next occurrence of every literal place,
and lists the cubic graph. -/
set_option autoImplicit false
namespace MRCN.Num
open Finset (range sum_congr)
open Split hiding no
open DenseOut StarOut Exp Incidence.Wiring Split.Sat Split.ScorerRuntime
open Split.Chain.Lists (floor_sum)

namespace Emit
/-- A fixed list of programs. -/
def many : List Emit → Emit
  | [] => nil
  | a :: l => app a (many l)

theorem many_out (l : List Emit) (M : Store) (s : List ℕ) : (many l).out M s = l.flatMap fun a => a.out M s := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [many, out, ih]

theorem many_fine {l : List Emit} (h : ∀ a ∈ l, a.fine = true) : (many l).fine = true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [many, fine, Bool.and_eq_true]
    exact ⟨h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)⟩
end Emit

/-- The number of clauses. -/
def clausesN : Exp := .sum (len 0) (less (.mul (num 3) (.add (var 0) (num 1))) (.add (len 0) (num 1)) (num 1) (num 0))
/-- The number of literal places. -/
def placesN : Exp := .mul (num 3) clausesN
def nameN (i : ℕ) : Exp := half (get 0 (var i))

/-- The next place with the same variable, for the place in variable 0. -/
def goalN : Exp :=
  let late := Exp.sum placesN (less (.sum (.add (var 0) (num 1)) (less (var 2) (var 0) (.eq (nameN 0) (nameN 2)) (num 0))) (num 1) (num 1) (num 0))
  let first := Exp.sum placesN (less (.sum (.add (var 0) (num 1)) (.eq (nameN 0) (nameN 2))) (num 1) (num 1) (num 0))
  less late placesN late first

/-- A third of entry var 0 of list 1. -/
def lineN : Exp := .sum placesN (less (.mul (num 3) (.add (var 0) (num 1))) (.add (get 1 (var 1)) (num 1)) (num 1) (num 0))

def placeN (t : ℕ) : Exp := .add (.mul (num 3) (var 0)) (num t)
def signN (t : ℕ) : Exp := .sub (get 0 (placeN t)) (.mul (num 2) (half (get 0 (placeN t))))

def entryN (i : ℕ) : Exp :=
  .sub (.add (num (base.getD i 0)) (.add (.add (.mul (signN 0) (num ((tip 0).getD i 0 - base.getD i 0)))
      (.mul (signN 1) (num ((tip 1).getD i 0 - base.getD i 0)))) (.mul (signN 2) (num ((tip 2).getD i 0 - base.getD i 0)))))
    (.add (.add (.mul (signN 0) (num (base.getD i 0 - (tip 0).getD i 0))) (.mul (signN 1) (num (base.getD i 0 - (tip 1).getD i 0))))
      (.mul (signN 2) (num (base.getD i 0 - (tip 2).getD i 0))))

def headN (i : ℕ) : Emit := .one (.add (.mul (num 64) (var 0)) (entryN i))
def lastN (p : Fin 3 × Fin 4) : Emit :=
  .app (.one (.add (.mul (num 64) (var 0)) (num (outN p.1 p.2))))
    (.one (.add (.mul (num 64) (get 2 (placeN p.1.val))) (.add (num (shift p.2))
      (.mul (num 4) (.sub (get 1 (placeN p.1.val)) (.mul (num 3) (get 2 (placeN p.1.val))))))))
def rowN : Emit := .app (.many ((List.range 168).map headN)) (.many (tail12.map lastN))
def satOut : Emit := .app (.one (.mul (num 64) clausesN)) (.app (.one (.mul (num 92) clausesN)) (.each clausesN rowN))

/-- The formula has at least one clause and small variable numbers. -/
def properN : Exp := .and (.and (.eq placesN (len 0)) (lt (num 0) (len 0))) (.all (len 0) (lt (get 0 (var 0)) (.mul (num 2) (len 0))))

/-- The fixed graph without edges. -/
def noneN : Emit := .app (.one (num 0)) (.one (num 1))

def satPlan : Plan :=
  .seq (.set 1 (.each placesN (.one goalN))) (.seq (.set 2 (.each placesN (.one lineN)))
    (.seq (.set 3 satOut) (.seq (.set 4 noneN) (.set 5 (choose properN 3 4)))))

theorem rowN_fine : rowN.fine = true := by
  simp only [rowN, Emit.fine, Bool.and_eq_true]
  refine ⟨Emit.many_fine fun a h => ?_, Emit.many_fine fun a h => ?_⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp h; rfl
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp h; rfl

theorem satPlan_fine : satPlan.fine = true := by
  have r := rowN_fine
  simp only [satPlan, Plan.fine, satOut, Emit.fine, r, Bool.and_true, Bool.and_eq_true]
  decide

section
variable {M : Store} {ks : List ℕ} (h : M 0 = ks)
include h

theorem clauses_val (s : List ℕ) : clausesN.val M s = size ks := by
  simp only [clausesN, val, h, List.getD_cons_zero]
  exact floor_sum (k := 3) (X := ks.length) (L := ks.length) (by decide) (by omega)

theorem places_val (s : List ℕ) : placesN.val M s = 3*size ks := by simp only [placesN, val, clauses_val h]

theorem name_val (i : ℕ) (s : List ℕ) : (nameN i).val M s = name ks (s.getD i 0) := by
  simp only [nameN, val, h]; rfl

theorem goal_val (o : ℕ) (s : List ℕ) : goalN.val M (o :: s) = goal ks o := by
  have e (r : ℕ) : (if o < r then if name ks r = name ks o then 1 else 0 else 0) =
      if o < r ∧ name ks r = name ks o then 1 else 0 := by
    by_cases p : o < r <;> simp [p]
  simp only [goalN, val, places_val h, name_val h, eq_val, List.getD_cons_zero, List.getD_cons_succ, e]
  rfl

omit h in
theorem firstHit_le (Q : ℕ → Prop) [DecidablePred Q] (N : ℕ) : firstHit Q N ≤ N := by
  by_cases e : ∃ s < N, Q s
  · exact (firstHit_spec Q N e).1.le
  · exact (firstHit_none Q N fun s hs q => e ⟨s, hs, q⟩).le

omit h in
theorem goal_le (o : ℕ) : goal ks o ≤ 3*size ks := by
  unfold goal nxt later
  split <;> exact firstHit_le _ _

theorem line_val (g : M 1 = (List.range (3*size ks)).map (goal ks)) {o : ℕ} (ho : o < 3*size ks) (s : List ℕ) :
    lineN.val M (o :: s) = goal ks o / 3 := by
  have e : (M 1).getD o 0 = goal ks o := by rw [g, List.getD_eq_getElem?_getD]; simp [ho]
  simp only [lineN, val, places_val h, List.getD_cons_zero, List.getD_cons_succ, e]
  exact floor_sum (k := 3) (X := goal ks o) (L := 3*size ks) (by decide) (by have := goal_le (ks := ks) o; omega)

theorem sign_val (t j : ℕ) (s : List ℕ) : (signN t).val M (j :: s) = sgn (3*j+t) ks := by
  simp only [signN, placeN, val, h, List.getD_cons_zero]; rfl

theorem row_val (g1 : M 1 = (List.range (3*size ks)).map (goal ks)) (g2 : M 2 = (List.range (3*size ks)).map fun o => goal ks o / 3)
    {j : ℕ} (hj : j < size ks) (s : List ℕ) : rowN.out M (j :: s) = Sat.row ks j := by
  have e1 {o : ℕ} (ho : o < 3*size ks) : (M 1).getD o 0 = goal ks o := by rw [g1, List.getD_eq_getElem?_getD]; simp [ho]
  have e2 {o : ℕ} (ho : o < 3*size ks) : (M 2).getD o 0 = goal ks o / 3 := by rw [g2, List.getD_eq_getElem?_getD]; simp [ho]
  simp only [rowN, Emit.out, Emit.many_out, List.flatMap_map, Sat.row]
  congr 1
  · rw [List.map_eq_flatMap]
    refine List.flatMap_congr fun i _ => ?_
    simp only [headN, Emit.out, entryN, val, sign_val h, List.getD_cons_zero]
    rfl
  · refine List.flatMap_congr fun p _ => ?_
    have := p.1.isLt
    simp only [lastN, placeN, Emit.out, val, List.getD_cons_zero, e1 (show 3*j+p.1.val < 3*size ks by omega),
      e2 (show 3*j+p.1.val < 3*size ks by omega)]
    rfl

theorem satOut_val (g1 : M 1 = (List.range (3*size ks)).map (goal ks)) (g2 : M 2 = (List.range (3*size ks)).map fun o => goal ks o / 3) :
    satOut.out M [] = outs ks := by
  simp only [satOut, Emit.out, val, clauses_val h, outs, out_flat, List.cons_append, List.nil_append]
  congr 2
  exact List.flatMap_congr fun j hj => row_val h g1 g2 (List.mem_range.mp hj) _

theorem proper_iff (s : List ℕ) : properN.Tr M s ↔ Proper ks := by
  simp only [properN, tr_and, tr_eq, tr_lt, tr_all, places_val h, val, h, List.getD_cons_zero, Proper, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun a k hk => ?_, fun a i hi => a _ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
    have := a i hi
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at this
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
end

theorem satPlan_run (ks : List ℕ) : satPlan.run (single ks) 5 = open Classical in if Proper ks then outs ks else [0, 1] := by
  classical
  have s0 : single ks 0 = ks := Function.update_self _ _ _
  have g1 : (Emit.each placesN (.one goalN)).out (single ks) [] = (List.range (3*size ks)).map (goal ks) := by
    simp only [Emit.out, places_val s0, goal_val s0, List.map_eq_flatMap]
  let A : Store := Function.update (single ks) 1 ((List.range (3*size ks)).map (goal ks))
  have a0 : A 0 = ks := by rw [← s0]; exact Function.update_of_ne (by decide) _ _
  have a1 : A 1 = (List.range (3*size ks)).map (goal ks) := Function.update_self _ _ _
  have g2 : (Emit.each placesN (.one lineN)).out A [] = (List.range (3*size ks)).map fun o => goal ks o / 3 := by
    simp only [Emit.out, places_val a0]
    rw [List.map_eq_flatMap]
    exact List.flatMap_congr fun o ho => by rw [line_val a0 a1 (List.mem_range.mp ho)]
  let B : Store := Function.update A 2 ((List.range (3*size ks)).map fun o => goal ks o / 3)
  have b0 : B 0 = ks := by rw [← a0]; exact Function.update_of_ne (by decide) _ _
  have b1 : B 1 = _ := (Function.update_of_ne (by decide) _ _).trans a1
  have b2 : B 2 = _ := Function.update_self _ _ _
  have g3 := satOut_val b0 b1 b2
  simp only [satPlan, Plan.run, g1]
  rw [g2, g3, Function.update_self, choose_out]
  have c0 : (Function.update (Function.update B 3 (outs ks)) 4 (noneN.out (Function.update B 3 (outs ks)) []) : Store) 0 = ks := by
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), b0]
  rw [if_congr (proper_iff c0 _) rfl rfl]
  rfl

/-- The reduction from 3SAT to MaxCut on cubic graphs runs in polynomial time. -/
theorem sat_stack : StackTime fun x => (program x).1 := by
  classical
  have nb : encodeFields [0, 1] = noBits := rfl
  refine .straight satPlan 5 noBits rfl satPlan_fine (fun ks => ?_) fun x h => program_other fun ⟨ks, e, _⟩ => h ks e
  dsimp only
  rw [satPlan_run]
  split
  · rename_i p; rw [program_proper p]; rfl
  · rename_i p
    rw [program_other fun ⟨l, e, q⟩ => p (fields_injective e ▸ q), nb]

end MRCN.Num
