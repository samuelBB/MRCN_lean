import MRCN.StarTape
import MRCN.PlanarClass

/-! # The planar reduction on a Turing machine (3.7)

Every number of `PlanarNumbers` and every output field of `PlanarProgram` as
an expression in the numerical language. The vertex count is at most one more
than the number of arcs, so all loops stay small. -/
set_option autoImplicit false
namespace MRCN.Num
open Finset (range sum_congr)
open Split hiding no
open DenseOut Exp Incidence.Wiring
open PlanarOut (Data fL fS fK fA fB fT fC fCut fV nameD nameB bundleB letterAt wordPair fields)
open StarOut (crossLanguage)

/-! ## Numbers -/

/-- The number of vertices, as a loop limit. -/
def dotN : Exp := .sum (.add nEdges (num 1)) (less (var 0) (get 0 (num 0)) (num 1) (num 0))
def lnN : Exp := .mul (.mul (num 2) nEdges) dotN
def snN : Exp := .sum lnN (.sub lnN (var 0))
def knN : Exp := .add (.add (.mul (.mul (num 2) lnN) (.add (.add (.add snN (num 1)) snN) (.add dotN (.add dotN (num 1))))) (chooseN lnN)) (num 1)
def anN : Exp := .add (.mul knN (.add snN (num 1))) (.mul knN snN)
def bnN : Exp := .add (.mul knN dotN) (.mul knN (.add dotN (num 1)))
/-- The first path of bundle var 0. -/
def tnN : Exp := .add (.mul knN (.add snN (num 1))) (.mul knN (.sum (var 0) (.sub lnN (var 0))))

/-- The crossing constant from its parameters. -/
def constN (K A B L h r S T : Exp) : Exp :=
  let full := .add (.add (.add (.add (.add (.add (.add (.add
    (.mul (num 2) (.add (chooseN A) (.mul (.mul K (.add S (num 1))) (.mul K S)))) (.mul A A))
    (.mul (num 2) (.add (chooseN B) (.mul (.mul K (.add r (num 1))) (.mul K r))))) (.mul B B))
    (.mul (num 8) (.mul A B))) (.mul (num 2) (.mul L A))) (.mul (num 2) (.mul L B)))
    (.add (.mul (num 2) (.sum L T)) (.mul (.mul (num 4) h) (.mul r B))))
    (.mul (num 2) (.add (.mul (chooseN (.mul (num 2) h)) (chooseN r)) (.mul h (chooseN r))))
  .sub (.sub (.sub full (.add (.mul (.mul K (.add S (num 1))) (.mul K (.add S (num 1))))
      (.sum L (.mul (.mul K (.sub L (var 0))) (.mul K (.sub L (var 0)))))))
    (.add (.mul r (.mul K K)) (.mul (.mul K (.add r (num 1))) (.mul K (.add r (num 1))))))
    (.mul (.mul (num 4) h) (.sum r (.mul K (.add (var 0) (num 1)))))
def cnN : Exp := constN knN anN bnN lnN nEdges dotN snN tnN
def limN : Exp := half (.sub (.add (.add cnN (.mul (num 2) nEdges)) (num 1)) (.mul (num 4) (get 0 (num 1))))
def totalN : Exp := .add (num 2) (.add (.add lnN (num 1)) (.add (.add dotN (num 1)) (.add anN bnN)))

section
variable {M : Store} {a : Data} (h : M 0 = code a) (g : a.1 ≤ a.2.2.length + 1)
include h g

theorem dot_val (s : List ℕ) : dotN.val M s = a.1 := by
  have e : (M 0).getD 0 0 = a.1 := by rw [h]; rfl
  simp only [dotN, val, edge_val h, e, List.getD_cons_zero]
  rw [← Finset.card_filter]
  have f : (range (a.2.2.length + 1)).filter (fun i => i < a.1) = range a.1 := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [f, Finset.card_range]

theorem ln_val (s : List ℕ) : lnN.val M s = fL a := by simp only [lnN, val, edge_val h, dot_val h g]; rfl
theorem sn_val (s : List ℕ) : snN.val M s = fS a := by simp only [snN, val, ln_val h g, List.getD_cons_zero]; rfl
theorem kn_val (s : List ℕ) : knN.val M s = fK a := by
  simp only [knN, chooseN, val, ln_val h g, sn_val h g, dot_val h g]; rfl
theorem an_val (s : List ℕ) : anN.val M s = fA a := by simp only [anN, val, sn_val h g, kn_val h g]; rfl
theorem bn_val (s : List ℕ) : bnN.val M s = fB a := by simp only [bnN, val, dot_val h g, kn_val h g]; rfl
theorem tn_val (j : ℕ) (s : List ℕ) : tnN.val M (j :: s) = fT (a, j) := by
  simp only [tnN, val, sn_val h g, kn_val h g, ln_val h g, List.getD_cons_zero]; rfl
theorem cn_val (s : List ℕ) : cnN.val M s = fC a := by
  simp only [cnN, constN, chooseN, val, an_val h g, bn_val h g, sn_val h g, kn_val h g, ln_val h g, tn_val h g, dot_val h g,
    edge_val h, List.getD_cons_zero]
  simp only [fC, Planar.Numbered.pairsOf, Nat.add_assoc]
theorem lim_val (s : List ℕ) : limN.val M s = fCut a := by
  have e : (M 0).getD 1 0 = a.2.1 := by rw [h]; rfl
  simp only [limN, val, cn_val h g, edge_val h, e]; rfl
theorem total_val (s : List ℕ) : totalN.val M s = fV a := by
  simp only [totalN, val, an_val h g, bn_val h g, ln_val h g, dot_val h g]; rfl
end

/-! ## Letters -/

def skipN (x y z : Exp) : Exp := less z x z (less (.add z (num 1)) y (.add z (num 1)) (.add z (num 2)))
def restN (x y z : Exp) : Exp := less x y (skipN x y z) (skipN y x z)
def letterN (n x y i : Exp) : Exp :=
  less i n (less i (num 1) x (less i (num 2) y (restN x y (.sub i (num 2)))))
    (less i (.add n (.sub n (num 2))) (restN x y (.sub (.sub n (num 3)) (.sub i n))) (less i (.add n (.sub n (num 1))) x y))

theorem letter_val {M : Store} {s : List ℕ} {n x y i : Exp} {r u v t : ℕ} (hn : n.val M s = r) (hx : x.val M s = u)
    (hy : y.val M s = v) (hi : i.val M s = t) : (letterN n x y i).val M s = letterAt r u v t := by
  simp only [letterN, restN, skipN, val, hn, hx, hy, hi]; rfl

def pathN (m : Exp) : Exp := .add (num 2) (.add (.add lnN (num 1)) (.add (.add dotN (num 1)) m))
def baseB (q : Exp) : Exp := .add (num 2) (.add (.add lnN (num 1)) q)

/-- All output fields in order. -/
def planarN : Emit :=
  .app (.one totalN) (.app (.one limN) (.app (.each anN (pairN (pathN (var 0)) (num 1)))
    (.app (.each anN (pairN (pathN (var 0)) (.add (num 2) (.sum lnN (less tnN (.add (var 1) (num 1)) (num 1) (num 0))))))
    (.app (.each bnN (pairN (pathN (.add anN (var 0))) (num 0)))
    (.app (.each bnN (pairN (pathN (.add anN (var 0)))
      (baseB (.sum dotN (less (.mul knN (.add (var 0) (num 1))) (.add (var 1) (num 1)) (num 1) (num 0))))))
    (.each nEdges (.each (.mul (num 2) dotN)
      (pairN (.add (num 2) (.add (.add (.mul (var 1) (.mul (num 2) dotN)) (var 0)) (num 1)))
        (baseB (letterN dotN (tailAt (var 1)) (headAt (var 1)) (var 0)))))))))))

theorem planar_out {M : Store} {a : Data} (h : M 0 = code a) (g : a.1 ≤ a.2.2.length + 1) : planarN.out M [] = fields a := by
  have w (c t : ℕ) : (letterN dotN (tailAt (var 1)) (headAt (var 1)) (var 0)).val M [t, c] =
      letterAt a.1 (a.2.2.getD c (0, 0)).1 (a.2.2.getD c (0, 0)).2 t :=
    letter_val (dot_val h g _) (tail0_val h _ _) (head0_val h _ _) rfl
  simp only [planarN, pathN, baseB, pairN, Emit.out, val, w, an_val h g, bn_val h g, kn_val h g, ln_val h g, tn_val h g,
    dot_val h g, edge_val h, lim_val h g, total_val h g, List.getD_cons_zero, List.getD_cons_succ]
  rfl

/-! ## The input test -/

/-- The first list codes arcs without loops on few vertices. -/
def arcsN : Exp :=
  .and (.and (.and (lt (num 1) (len 0)) (.eq (.mul (num 2) nEdges) (.sub (len 0) (num 2)))) (no (lt (.add nEdges (num 1)) (get 0 (num 0)))))
    (.all nEdges (.and (.and (lt (tailAt (var 0)) (get 0 (num 0))) (lt (headAt (var 0)) (get 0 (num 0)))) (no (.eq (tailAt (var 0)) (headAt (var 0))))))

theorem arcs_spec {M : Store} {s : List ℕ} : arcsN.Tr M s ↔ ∃ a : Data, M 0 = code a ∧ PlanarOut.Good a := by
  have key {a : Data} (h : M 0 = code a) : (.and (no (lt (.add nEdges (num 1)) (get 0 (num 0))))
      (.all nEdges (.and (.and (lt (tailAt (var 0)) (get 0 (num 0))) (lt (headAt (var 0)) (get 0 (num 0))))
        (no (.eq (tailAt (var 0)) (headAt (var 0)))))) : Exp).Tr M s ↔ PlanarOut.Good a := by
    have e (s : List ℕ) : (get 0 (num 0)).val M s = a.1 := by simp only [val, h]; rfl
    simp only [tr_and, tr_no, tr_lt, tr_all, tr_eq, edge_val h, e, tail0_val h, head0_val h, not_lt]
    rw [and_comm]
    refine and_congr ?_ (by simp only [val, edge_val h])
    simp only [val, List.getD_cons_zero]
    constructor
    · intro k e he
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      have := k i hi
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at this
    · exact fun k i hi => k _ (PlanarOut.getD_mem hi)
  rw [tr_and] at key
  rw [arcsN, tr_and, tr_and, and_assoc]
  constructor
  · rintro ⟨h1, h2⟩
    simp only [tr_and, tr_lt, tr_eq, nEdges, val] at h1
    obtain ⟨h1, h3⟩ := h1
    rcases e : M 0 with _ | ⟨N, _ | ⟨c, l⟩⟩
    · simp [e] at h1
    · simp [e] at h1
    · rw [e] at h3
      simp only [List.length_cons] at h3
      have f := flat_unflat l (by omega)
      have e' : M 0 = code (N, c, StarOut.unflat l) := by rw [e, code, f]
      exact ⟨_, by rw [← e, e'], (key e').mp h2⟩
  · rintro ⟨a, h, p⟩
    refine ⟨?_, (key h).mpr p⟩
    simp [nEdges, val, h, code, DenseOut.flat_length]

/-! ## The machine -/

theorem planarN_fine : planarN.fine = true := by decide +kernel

theorem planar_stack : StackTime fun x => (PlanarOut.program x).1 := by
  refine select_stack (g := arcsN) (o := planarN) (G := fun xs => ∃ a : Data, xs = code a ∧ PlanarOut.Good a) (by decide)
    planarN_fine (fun xs M h => by rw [arcs_spec, h]) ?_ fun x h => ?_
  · rintro _ ⟨a, rfl, p⟩
    rw [planar_out (M := single (code a)) (a := a) (Function.update_self _ _ _) p.2, PlanarOut.fields_value p, PlanarOut.program_value]
    exact PlanarOut.translate_value p
  · dsimp only
    rw [PlanarOut.program_value, PlanarOut.translate]
    cases hd : PlanarOut.decode x with
    | none => rfl
    | some a =>
      obtain ⟨e, p⟩ := (PlanarOut.decode_iff x a.1 a.2.1 a.2.2).mp hd
      exact absurd e.symm (h _ ⟨a, rfl, p⟩)

/-- Theorem 3.7 on bit lists. A multitape Turing machine computes the
reduction from feedback arc set in polynomial time. The output has the stated
graph class, and one output is correct for the three optima and for drawings
with arbitrary pseudolinear curves. -/
theorem planar_tape : PolyTime (fun x => (PlanarOut.program x).1) ∧
    (∀ (κ : Kind) x, PlanarOut.fasLanguage x ↔ crossLanguage κ (PlanarOut.program x).1) ∧
    (∀ (κ : Kind) x, PlanarOut.fasArcs x → PlanarOut.planarCross κ (PlanarOut.program x).1) ∧
    (∀ x, PlanarOut.fasArcs x → planarCurve (PlanarOut.program x).1) ∧
    ∀ x, ¬PlanarOut.fasLanguage x → ¬planarCurve (PlanarOut.program x).1 :=
  ⟨planar_stack.polyTime, fun κ x => (PlanarOut.planarMap κ).correct x, fun κ x => (PlanarOut.planarShape κ).yes x,
    planarCurves.yes, planarCurves.no⟩
end MRCN.Num
