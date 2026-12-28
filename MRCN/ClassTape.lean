import MRCN.CompleteTape
import MRCN.ConnectedTape

/-! # Theorem 1.3 on its two classes

The class (d = 1) of connected cubic graphs, and the class (d = 0) of connected
graphs with two vertices of degree two and all others of degree three, are
decided by polynomial-time multitape Turing machines. Hence the convex and the
pseudolinear threshold restricted to either class are in NP, and with the
reductions of `CompleteTape` they are NP-complete there. The input graph is
tested, not promised. -/
set_option autoImplicit false
namespace MRCN.Num
open Finset (range)
open Split hiding no
open Charge Incidence.Wiring DenseOut StarOut Split.Cert
open Exp
open Split.Sat (satYes)
open Split.Chain.Lists (cubicCross)

/-- The two classes of Theorem 1.3, as sets of bit lists. The threshold K is
arbitrary. -/
def cubicClass (d : ℕ) (x : Bits) : Prop := ∃ N K es, ∃ h : Plain N es,
  (d = 1 → ConnectedCubic (table N es h.1)) ∧ (d = 0 → TwoShort (table N es h.1)) ∧ x = graphBits N K es

theorem cross_class (κ : Kind) (d : ℕ) : cubicCross κ d = fun x => cubicClass d x ∧ crossLanguage κ x := by
  funext x
  refine propext ⟨?_, ?_⟩
  · rintro ⟨N, K, es, h, a, b, e, k⟩; exact ⟨⟨N, K, es, h, a, b, e⟩, N, K, es, h, e, k⟩
  · rintro ⟨⟨N, K, es, h, a, b, rfl⟩, N', K', es', h', e, k⟩
    obtain ⟨rfl, rfl, rfl⟩ := graphBits_injective e
    exact ⟨_, _, _, h, a, b, rfl, k⟩

namespace Degrees

/-! ## Degrees from the list of ends -/

/-- The number of ends at x. -/
def deg (es : List (ℕ × ℕ)) (x : ℕ) : ℕ := ∑ i ∈ range (2*es.length), if endAt es i = x then 1 else 0

theorem sum_two (f : ℕ → ℕ) (n : ℕ) : ∑ i ∈ range (2*n), f i = ∑ i ∈ range n, (f (2*i) + f (2*i+1)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [show 2*(n+1) = 2*n+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring

variable {N : ℕ} {es : List (ℕ × ℕ)} (g : Plain N es)

theorem degree_eq (x : Fin N) : degree (table N es g.1) x = deg es x := by
  classical
  rw [deg, sum_two, Finset.sum_range, degree]
  refine Finset.sum_congr rfl fun e _ => ?_
  obtain ⟨a, b⟩ := end_pair es e e.isLt
  have ne := g.2.1 _ (List.getElem_mem e.isLt)
  rw [a, b, tick, touches]
  have e1 : (table N es g.1 e).1 = x ↔ (es[e.val]'e.isLt).1 = x := Fin.ext_iff
  have e2 : (table N es g.1 e).2 = x ↔ (es[e.val]'e.isLt).2 = x := Fin.ext_iff
  simp only [e1, e2]
  split_ifs <;> simp_all

/-- Every vertex has degree two or three, and exactly k have degree two. -/
def Shape (k N : ℕ) (es : List (ℕ × ℕ)) : Prop :=
  (∀ x < N, deg es x = 2 ∨ deg es x = 3) ∧ ((range N).filter fun x => deg es x = 2).card = k

/-- The classes of Theorem 1.3 by degrees. The first one has no vertex of
degree two, the second one has two. -/
theorem class_iff {d : ℕ} (hd : d ≤ 1) :
    (d = 1 → ConnectedCubic (table N es g.1)) ∧ (d = 0 → TwoShort (table N es g.1)) ↔
      linked (table N es g.1) ∧ Shape (2*(1-d)) N es := by
  have simple := table_simple g
  have eq := degree_eq g
  have cases : d = 1 ∨ d = 0 := by omega
  rcases cases with rfl | rfl
  · simp only [true_implies, one_ne_zero, false_implies, and_true, ConnectedCubic, Shape, Nat.sub_self, mul_zero,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_range]
    constructor
    · rintro ⟨-, conn, cub⟩
      have all (x) (hx : x < N) : deg es x = 3 := (eq ⟨x, hx⟩).symm.trans (cub ⟨x, hx⟩)
      exact ⟨conn, fun x hx => .inr (all x hx), fun x hx => by rw [all x hx]; decide⟩
    · rintro ⟨conn, a, b⟩
      exact ⟨simple, conn, fun x => (eq x).trans ((a x x.isLt).resolve_left (b x.isLt))⟩
  · simp only [zero_ne_one, false_implies, true_implies, true_and, TwoShort, Shape, Nat.sub_zero, mul_one, Finset.card_eq_two]
    constructor
    · rintro ⟨-, conn, ⟨a, b, ne, da, db, rest⟩, -⟩
      rw [eq] at da db
      have all (x) (hx : x < N) : x ≠ a → x ≠ b → deg es x = 3 := fun p q =>
        (eq ⟨x, hx⟩).symm.trans (rest ⟨x, hx⟩ (fun e => p (congrArg Fin.val e)) fun e => q (congrArg Fin.val e))
      refine ⟨conn, fun x hx => ?_, a, b, fun e => ne (Fin.ext e), ?_⟩
      · by_cases p : x = a
        · exact .inl (p ▸ da)
        · by_cases q : x = b
          · exact .inl (q ▸ db)
          · exact .inr (all x hx p q)
      · ext x
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, two⟩
          by_contra n
          rw [not_or] at n
          rw [all x hx n.1 n.2] at two
          omega
        · rintro (rfl | rfl)
          · exact ⟨a.isLt, da⟩
          · exact ⟨b.isLt, db⟩
    · rintro ⟨conn, all, a, b, ne, s⟩
      have mem (x : ℕ) : (x < N ∧ deg es x = 2) ↔ x = a ∨ x = b := by
        have := Finset.ext_iff.mp s x
        simpa only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] using this
      obtain ⟨la, da⟩ := (mem a).mpr (.inl rfl)
      obtain ⟨lb, db⟩ := (mem b).mpr (.inr rfl)
      refine ⟨simple, conn, ⟨⟨a, la⟩, ⟨b, lb⟩, fun e => ne (congrArg Fin.val e), (eq _).trans da, (eq _).trans db, fun x p q => ?_⟩, ?_⟩
      · refine (eq x).trans ((all x x.isLt).resolve_left fun two => ?_)
        rcases (mem x).mp ⟨x.isLt, two⟩ with e | e
        · exact p (Fin.ext e)
        · exact q (Fin.ext e)
      · refine degenerate _ conn (fun x => ?_) ⟨⟨a, la⟩, ?_⟩
        · rw [eq]; rcases all x x.isLt with e | e <;> omega
        · rw [eq]; simp only [da]; decide

/-! ## The test -/

/-- The degree of variable 0. -/
def degN : Exp := .sum nEnds (eq (endN (var 0)) (var 1))
def isVert : Exp := lt (var 0) Reach.vertsN
/-- Every vertex below the number of ends has degree two or three, and k of
them have degree two. -/
def shapeN (k : ℕ) : Exp :=
  .and (.all nEnds (no (.and isVert (.and (no (eq degN (num 2))) (no (eq degN (num 3)))))))
    (eq (.sum nEnds (.and isVert (eq degN (num 2)))) (num k))
def classN (k : ℕ) : Exp := .and guard (.and Reach.test (.and (no (lt nEnds Reach.vertsN)) (shapeN k)))

variable {c : ℕ} {M : Store}

theorem deg_val (h0 : M 0 = N :: c :: flat es) (x : ℕ) (s : List ℕ) : degN.val M (x :: s) = deg es x := by
  simp only [degN, val, nEnds_val h0, deg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eq_val, endN_val h0 (show (var 0).val M (i :: x :: s) = i from rfl)]
  rfl

theorem few {k : ℕ} (h : Shape k N es) : N ≤ 2*es.length := by
  refine Reach.few (es := es) fun x hx => ?_
  by_contra n
  push_neg at n
  have z : deg es x = 0 := Finset.sum_eq_zero fun i hi => if_neg (n i (Finset.mem_range.mp hi))
  rcases h.1 x hx with e | e <;> omega

theorem shape_iff (h0 : M 0 = N :: c :: flat es) (k : ℕ) (s : List ℕ) :
    (.and (no (lt nEnds Reach.vertsN)) (shapeN k) : Exp).Tr M s ↔ Shape k N es := by
  classical
  have v (s : List ℕ) : Reach.vertsN.val M s = N := by simp [Reach.vertsN, val, h0]
  have key : (.and (no (lt nEnds Reach.vertsN)) (shapeN k) : Exp).Tr M s ↔ N ≤ 2*es.length ∧
      (∀ x < 2*es.length, x < N → deg es x = 2 ∨ deg es x = 3) ∧
      ((range (2*es.length)).filter fun x => x < N ∧ deg es x = 2).card = k := by
    have two : (Exp.sum nEnds (.and (lt (var 0) Reach.vertsN) (eq degN (num 2)))).val M s =
        ((range (2*es.length)).filter fun x => x < N ∧ deg es x = 2).card := by
      rw [Finset.card_filter, val, nEnds_val h0]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [and_val]
      refine if_congr ?_ rfl rfl
      rw [tr_lt, tr_eq, v, deg_val h0]; rfl
    simp only [shapeN, tr_and, tr_no, tr_all, isVert, tr_lt, tr_eq, nEnds_val h0, v, deg_val h0, two]
    simp only [val, List.getD_cons_zero, not_lt]
    refine and_congr_right fun _ => and_congr_left fun _ => forall₂_congr fun x _ => ?_
    tauto
  rw [key]
  have same (le : N ≤ 2*es.length) : ((range (2*es.length)).filter fun x => x < N ∧ deg es x = 2) =
      (range N).filter fun x => deg es x = 2 := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  constructor
  · rintro ⟨le, a, b⟩
    exact ⟨fun x hx => a x (by omega) hx, by rw [← same le]; exact b⟩
  · intro h
    have le := few h
    exact ⟨le, fun x _ => h.1 x, by rw [same le]; exact h.2⟩

/-- The classes as a plan and a test. -/
def tested {d : ℕ} (hd : d ≤ 1) : PlanTest (cubicClass d) where
  plan := Reach.plan
  test := classN (2*(1-d))
  good := Reach.good
  fine := Reach.fine
  test_fine := by
    have : ∀ k, (classN k).fine = true := fun k => by
      rw [show (classN k).fine = (classN 0).fine from rfl]; decide
    exact this _
  test_small := by
    have : ∀ k, (classN k).small = true := fun k => by
      rw [show (classN k).small = (classN 0).small from rfl]; decide
    exact this _
  keep M r h := Reach.keep M (by rcases h with rfl | rfl | rfl <;> decide)
  spec xs M h := by
    have k0 := Reach.keep M (r := 0) (by decide)
    rw [classN, tr_and, guard_spec, k0, h]
    constructor
    · rintro ⟨⟨N, c, es, rfl, g⟩, t⟩
      rw [tr_and, Reach.test_iff g h, shape_iff (k0.trans h)] at t
      exact ⟨N, c, es, g, ((class_iff g hd).mpr t).1, ((class_iff g hd).mpr t).2, rfl⟩
    · rintro ⟨N, c, es, g, a, b, e⟩
      obtain rfl := fields_injective e
      refine ⟨⟨N, c, es, rfl, g⟩, ?_⟩
      rw [tr_and, Reach.test_iff g h, shape_iff (k0.trans h)]
      exact (class_iff g hd).mp ⟨a, b⟩
  enc := by rintro x ⟨N, c, es, g, -, -, rfl⟩; exact ⟨_, rfl⟩
end Degrees

/-! ## Theorem 1.3 -/

/-- One polynomial-time multitape Turing machine decides each class. -/
theorem class_decides {d : ℕ} (hd : d ≤ 1) : PolyDecides (cubicClass d) := (Degrees.tested hd).decides.poly

/-- The convex threshold on each class is in NP. -/
theorem class_convex_np {d : ℕ} (hd : d ≤ 1) : NPTime (cubicCross .convex d) := by
  rw [cross_class]; exact (Degrees.tested hd).np convexVerifier convex_stack

/-- The threshold for arbitrary pseudolinear curves on each class is in NP. -/
theorem class_curve_np {d : ℕ} (hd : d ≤ 1) : NPTime (cubicCurve d) := by
  rw [cubic_curve, cross_class]; exact (Degrees.tested hd).np pseudolinearVerifier pseudolinear_stack

/-- The exact half of Theorem 1.3. On connected cubic graphs (d = 1), and on
connected graphs with exactly two vertices of degree two and all others of
degree three (d = 0), the convex and the pseudolinear threshold are
NP-complete and the rectilinear threshold is NP-hard. A yes instance must
encode a graph of the class, and the verifier tests this. -/
theorem class_complete {d : ℕ} (hd : d ≤ 1) :
    (NPTime (cubicCross .convex d) ∧ SatHard (cubicCross .convex d)) ∧
    (NPTime (cubicCurve d) ∧ SatHard (cubicCurve d)) ∧ SatHard (cubicCross .straight d) :=
  ⟨⟨class_convex_np hd, _, (cubic_tape hd).1, (cubic_tape hd).2 .convex⟩,
    ⟨class_curve_np hd, _, (cubic_tape hd).1, sat_curve hd⟩, _, (cubic_tape hd).1, (cubic_tape hd).2 .straight⟩
end MRCN.Num
