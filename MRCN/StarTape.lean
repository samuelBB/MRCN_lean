import MRCN.CertTape
import MRCN.CubicTape

/-! # The star reduction on a Turing machine (3.5)

`StarOut.program` adds a star to the graph. Its size is q times one more than
the number of independent edge pairs. The same output in the numerical
language gives a polynomial-time multitape machine. -/
set_option autoImplicit false
namespace MRCN.Num
open Finset (range sum_congr)
open Split hiding no
open DenseOut StarOut Exp Incidence.Wiring
open PlanarOut (Data)

/-! ## Maps that test the input and list one output -/

def selectPlan (g : Exp) (o : Emit) : Plan := .seq (.set 1 o) (.seq (.set 2 noneN) (.set 3 (choose g 1 2)))

/-- A map that lists its output if a test holds, and a fixed graph otherwise. -/
theorem select_stack {f : Charge.Bits → Charge.Bits} {g : Exp} {o : Emit} {G : List ℕ → Prop} (gf : g.fine = true) (of : o.fine = true)
    (test : ∀ xs (M : Store), M 0 = xs → (g.Tr M [] ↔ G xs))
    (yes : ∀ xs, G xs → f (encodeFields xs) = encodeFields (o.out (single xs) []))
    (other : ∀ x, (∀ xs, G xs → x ≠ encodeFields xs) → f x = noBits) : StackTime f := by
  classical
  refine .straight (selectPlan g o) 3 noBits rfl ?_ (fun xs => ?_) fun x h => other x fun xs _ => h xs
  · have a : noneN.fine = true := rfl
    simp [selectPlan, Plan.fine, choose, Emit.fine, Exp.fine, Exp.small, Exp.and, Exp.no, a, gf, of]
  · have s0 : single xs 0 = xs := Function.update_self _ _ _
    have e : (selectPlan g o).run (single xs) 3 = if G xs then o.out (single xs) [] else [0, 1] := by
      have t := test xs (Function.update (Function.update (single xs) 1 (o.out (single xs) [])) 2 [0, 1])
        (((Function.update_of_ne (by decide) _ _).trans (Function.update_of_ne (by decide) _ _)).trans s0)
      have n (M : Store) : noneN.out M [] = [0, 1] := rfl
      simp only [selectPlan, Plan.run, Function.update_self, choose_out, n]
      refine (if_congr t ?_ ?_)
      · rw [Function.update_of_ne (by decide), Function.update_self]
      · rfl
    rw [e]
    split
    · rename_i h; exact yes xs h
    · rename_i h; exact other _ fun ys hy q => h (fields_injective q ▸ hy)

/-! ## The star -/

theorem countP_range {α : Type} (p : α → Bool) (d : α) (l : List α) :
    l.countP p = ∑ j ∈ range l.length, (p (l.getD j d)).toNat := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.countP_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    cases p a <;> rfl

theorem map_range {α : Type} (f : α → ℕ) (d : α) (l : List α) : (l.map f).sum = ∑ j ∈ range l.length, f (l.getD j d) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    exact Nat.add_comm _ _

/-- Edges var 1 and var 0 have no common end. -/
def freeN : Exp :=
  .and (.and (.and (no (.eq (tailAt (var 1)) (tailAt (var 0)))) (no (.eq (tailAt (var 1)) (headAt (var 0)))))
    (no (.eq (headAt (var 1)) (tailAt (var 0))))) (no (.eq (headAt (var 1)) (headAt (var 0))))
def looseN : Exp := .sum nEdges (.sum nEdges freeN)
def leavesN (q : ℕ) : Exp := .mul (num q) (.add (half looseN) (num 1))
def copyEdges : Emit := .each (.mul (num 2) nEdges) (.one (get 0 (.add (var 0) (num 2))))
def starOut (q : ℕ) : Emit :=
  .app (.one (.add (get 0 (num 0)) (.add (num 1) (leavesN q)))) (.app (.one (.mul (leavesN q) (get 0 (num 1))))
    (.app copyEdges (.each (leavesN q) (pairN (get 0 (num 0)) (.add (get 0 (num 0)) (.add (num 1) (var 0)))))))

section
variable {M : Store} {a : Data} (h : M 0 = code a)
include h

theorem loose_val (s : List ℕ) : looseN.val M s = loose a.2.2 := by
  rw [looseN, val, edge_val h, loose, map_range _ (0, 0)]
  refine sum_congr rfl fun i _ => ?_
  rw [val, edge_val h, countP_range _ (0, 0)]
  refine sum_congr rfl fun j _ => ?_
  have t (i : Exp) (s : List ℕ) := tail0_val h s i
  have u (i : Exp) (s : List ℕ) := head0_val h s i
  exact (((shows_eq (t _ _) (t _ _)).no.and (shows_eq (t _ _) (u _ _)).no).and (shows_eq (u _ _) (t _ _)).no).and
    (shows_eq (u _ _) (u _ _)).no

theorem leaves_val (q : ℕ) (s : List ℕ) : (leavesN q).val M s = leaves q a.2.2 := by
  simp only [leavesN, val, loose_val h, leaves]

theorem copy_edges : copyEdges.out M [] = flat a.2.2 := by
  have g (i : ℕ) : (M 0).getD (i+2) 0 = (flat a.2.2).getD i 0 := by rw [h]; rfl
  simp only [copyEdges, Emit.out, val, edge_val h, List.getD_cons_zero, g]
  rw [← DenseOut.flat_length, range_getD]

theorem star_out (q : ℕ) : (starOut q).out M [] = code (a.1 + (1 + leaves q a.2.2), leaves q a.2.2 * a.2.1, starList q a.1 a.2.2) := by
  have g : (M 0).getD 0 0 = a.1 := by rw [h]; rfl
  have g' : (M 0).getD 1 0 = a.2.1 := by rw [h]; rfl
  simp only [starOut, Emit.out, pairN, copy_edges h, val, leaves_val h, g, g', List.getD_cons_zero, code, starList, flat_append,
    spokeList, PlanarOut.flat_map]
  rfl
end

theorem starOut_fine (q : ℕ) : (starOut q).fine = true := by
  simp only [starOut, leavesN, Emit.fine, Exp.fine, Exp.small, Bool.true_and]
  decide

theorem star_stack (q : ℕ) : StackTime fun x => (StarOut.program q x).1 := by
  refine select_stack (g := guard) (o := starOut q) (G := fun xs => ∃ N c es, xs = N :: c :: flat es ∧ Plain N es) guard_fine
    (starOut_fine q) (fun xs M h => by rw [guard_spec, h]) ?_ fun x h => ?_
  · rintro _ ⟨N, c, es, rfl, p⟩
    have d := (decode_iff (graphBits N c es) N c es).mpr ⟨rfl, p⟩
    rw [program_value, star_out (M := single (N :: c :: flat es)) (a := (N, c, es)) (Function.update_self _ _ _) q]
    change StarOut.translate q (graphBits N c es) = _
    rw [StarOut.translate, d]
    rfl
  · dsimp only
    rw [program_value, StarOut.translate]
    cases hd : StarOut.decode x with
    | none => rfl
    | some a =>
      obtain ⟨N, c, es⟩ := a
      obtain ⟨e, p⟩ := (decode_iff x N c es).mp hd
      exact absurd e.symm (h _ ⟨N, c, es, rfl, p⟩)

/-- The exact half of Corollary 3.5 on bit lists. A multitape Turing machine
computes the reduction from threshold MaxCut in polynomial time, and one
output is correct for the three optima and for drawings with arbitrary
pseudolinear curves. -/
theorem star_tape {q : ℕ} (hq : 0 < q) : PolyTime (fun x => (StarOut.program q x).1) ∧
    (∀ (κ : Kind) x, cutLanguage x ↔ crossLanguage κ (StarOut.program q x).1) ∧
    ∀ x, cutLanguage x ↔ curveLanguage (StarOut.program q x).1 :=
  ⟨(star_stack q).polyTime, fun κ x => (starMap hq κ).correct x, fun x => (starCurve hq).correct x⟩

/-- The approximation half of Corollary 3.5. For a fixed ratio one multiplier
q gives a polynomial-time Turing machine whose outputs keep the MaxCut gap. -/
theorem star_gap_tape {ρ hi lo : ℝ} (pos : 0 ≤ ρ) (gap : lo < ρ*hi) :
    ∃ (q : ℕ) (b : ℚ), 0 < q ∧ PolyTime (fun x => (StarOut.program q x).1) ∧
      ∀ {N c : ℕ} {es : List (ℕ × ℕ)} (h : Plain N es),
      (StarOut.program q (graphBits N c es)).1 = starBits q N c es ∧ ∀ (Q : ℕ), 0 < Q → ∀ (κ : Kind) (v : ℝ),
        let z := κ.best (table _ (starList q N es) (star_lt h.1))
        ρ*z ≤ v → v ≤ z →
        (hi*Q ≤ mc (table N es h.1) → (b:ℝ) < v/(leaves q es*(Q:ℝ))) ∧
        ((mc (table N es h.1):ℝ) ≤ lo*Q → v/(leaves q es*(Q:ℝ)) < b) := by
  obtain ⟨q, b, hq, H⟩ := program_gap pos gap
  exact ⟨q, b, hq, (star_stack q).polyTime, H⟩
end MRCN.Num
