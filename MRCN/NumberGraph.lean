import MRCN.NumberTape
import MRCN.ConvexCert

/-! # Tests and the graph guard in the numerical language

A test is an expression that is nonzero exactly when it holds. `guard` tests
that the first list of the store is a vertex count, a threshold and the edge
list of a simple graph. `choose` returns one of two prepared lists. -/
set_option autoImplicit false
namespace MRCN.Num
open Split hiding no
open DenseOut StarOut Split.Cert

namespace Exp

/-- An expression used as a test. -/
def Tr (e : Exp) (M : Store) (s : List ℕ) : Prop := e.val M s ≠ 0

def lt (a b : Exp) : Exp := less a b (num 1) (num 0)
def eq (a b : Exp) : Exp := less a b (num 0) (less b a (num 0) (num 1))
def no (a : Exp) : Exp := less a (num 1) (num 1) (num 0)
def and (a b : Exp) : Exp := less (mul a b) (num 1) (num 0) (num 1)
/-- The test b for every value of variable 0 below n. -/
def all (n b : Exp) : Exp := less (sum n b.no) (num 1) (num 1) (num 0)

variable {M : Store} {s : List ℕ} {a b n : Exp}

@[simp] theorem tr_lt : (lt a b).Tr M s ↔ a.val M s < b.val M s := by simp [Tr, lt, val]
@[simp] theorem tr_eq : (eq a b).Tr M s ↔ a.val M s = b.val M s := by
  simp only [Tr, eq, val]
  split
  · simp; omega
  · split <;> simp <;> omega
@[simp] theorem tr_no : (no a).Tr M s ↔ ¬a.Tr M s := by simp [Tr, no, val]
@[simp] theorem tr_and : (and a b).Tr M s ↔ a.Tr M s ∧ b.Tr M s := by simp [Tr, and, val]
@[simp] theorem tr_all : (all n b).Tr M s ↔ ∀ i < n.val M s, b.Tr M (i :: s) := by
  simp [Tr, all, no, val]

theorem eq_val (a b : Exp) (M : Store) (s : List ℕ) : (eq a b).val M s = if a.val M s = b.val M s then 1 else 0 := by
  simp only [eq, val]
  split
  · rw [if_neg (by omega)]
  · split
    · rw [if_neg (by omega)]
    · rw [if_pos (by omega)]

open scoped Classical in
theorem and_val : (and a b).val M s = if a.Tr M s ∧ b.Tr M s then 1 else 0 := by
  by_cases h : a.val M s = 0 <;> by_cases g : b.val M s = 0 <;> simp [and, val, Tr, h, g]

end Exp
open Exp

/-! ## A simple graph -/

def nEdges : Exp := half (sub (len 0) (num 2))
def tailAt (i : Exp) : Exp := get 0 (add (mul (num 2) i) (num 2))
def headAt (i : Exp) : Exp := get 0 (add (mul (num 2) i) (num 3))

def pairFree : Exp :=
  .and (no (.and (eq (tailAt (var 0)) (tailAt (var 1))) (eq (headAt (var 0)) (headAt (var 1)))))
    (no (.and (eq (tailAt (var 0)) (headAt (var 1))) (eq (headAt (var 0)) (tailAt (var 1)))))
def edgeGood : Exp :=
  .and (.and (lt (tailAt (var 0)) (get 0 (num 0))) (lt (headAt (var 0)) (get 0 (num 0))))
    (.and (no (eq (tailAt (var 0)) (headAt (var 0)))) (.all (var 0) pairFree))
/-- The first list codes a simple graph with a threshold. -/
def guard : Exp :=
  .and (.and (lt (num 1) (len 0)) (eq (mul (num 2) nEdges) (sub (len 0) (num 2)))) (.all nEdges edgeGood)

theorem flat_unflat : ∀ (l : List ℕ), l.length = 2*(l.length/2) → flat (unflat l) = l
  | [], _ => rfl
  | [_], h => by simp at h
  | a :: b :: l, h => by
    rw [unflat, flat_cons, flat_unflat l (by simp only [List.length_cons] at h; omega)]

theorem ends_at {N c : ℕ} {es : List (ℕ × ℕ)} {i : ℕ} (h : i < es.length) :
    (N :: c :: flat es).getD (2*i+2) 0 = es[i].1 ∧ (N :: c :: flat es).getD (2*i+3) 0 = es[i].2 := by
  have e := end_pair es i h
  exact ⟨by simpa [endAt] using e.1, by simpa [endAt] using e.2⟩

theorem edges_val {M : Store} {s : List ℕ} {N c : ℕ} {es : List (ℕ × ℕ)} (h : M 0 = N :: c :: flat es) :
    nEdges.val M s = es.length := by
  simp [nEdges, val, h, DenseOut.flat_length]

theorem plain_iff (N : ℕ) (es : List (ℕ × ℕ)) : Plain N es ↔ ∀ i, ∀ hi : i < es.length,
    (es[i].1 < N ∧ es[i].2 < N) ∧ es[i].1 ≠ es[i].2 ∧ ∀ j, ∀ hj : j < i,
      ¬((es[j]'(hj.trans hi)).1 = es[i].1 ∧ (es[j]'(hj.trans hi)).2 = es[i].2) ∧
      ¬((es[j]'(hj.trans hi)).1 = es[i].2 ∧ (es[j]'(hj.trans hi)).2 = es[i].1) := by
  constructor
  · rintro ⟨a, b, c, d⟩ i hi
    refine ⟨a _ (List.getElem_mem hi), b _ (List.getElem_mem hi), fun j hj => ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact hj.ne ((List.Nodup.getElem_inj_iff c).mp (Prod.ext h.1 h.2))
    · refine d _ (List.getElem_mem hi) ?_
      rw [show es[i].swap = es[j]'(hj.trans hi) from Prod.ext h.1.symm h.2.symm]
      exact List.getElem_mem _
  · intro h
    refine ⟨fun e he => ?_, fun e he => ?_, ?_, fun e he hs => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he; exact (h i hi).1
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he; exact (h i hi).2.1
    · rw [List.Nodup, List.pairwise_iff_getElem]
      intro j i hj hi lt e
      exact ((h i hi).2.2 j lt).1 ⟨by rw [e], by rw [e]⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      obtain ⟨j, hj, e⟩ := List.getElem_of_mem hs
      have e1 : es[j].1 = es[i].2 := by rw [e]; rfl
      have e2 : es[j].2 = es[i].1 := by rw [e]; rfl
      rcases lt_trichotomy i j with lt | rfl | lt
      · exact ((h j hj).2.2 i lt).2 ⟨e2.symm, e1.symm⟩
      · exact (h i hi).2.1 e1
      · exact ((h i hi).2.2 j lt).2 ⟨e1, e2⟩

theorem guard_spec {M : Store} {s : List ℕ} : guard.Tr M s ↔ ∃ N c es, M 0 = N :: c :: flat es ∧ Plain N es := by
  have key {N c : ℕ} {es : List (ℕ × ℕ)} (h : M 0 = N :: c :: flat es) :
      (Exp.all nEdges edgeGood).Tr M s ↔ Plain N es := by
    rw [tr_all, edges_val h, plain_iff]
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    obtain ⟨a, b⟩ := ends_at (N := N) (c := c) hi
    simp only [edgeGood, pairFree, tr_and, tr_lt, tr_no, tr_eq, tr_all, tailAt, headAt, val, h, List.getD_cons_zero, a, b,
      List.getD_cons_succ, ne_eq]
    refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => ?_
    obtain ⟨a', b'⟩ := ends_at (N := N) (c := c) (hj.trans hi)
    simp only [List.getD_cons_succ] at a b a' b'
    simp only [a', b']
  simp only [guard, tr_and, tr_lt, tr_eq, nEdges, val]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rcases e : M 0 with _ | ⟨N, _ | ⟨c, l⟩⟩
    · simp [e] at h1
    · simp [e] at h1
    · rw [e] at h2
      simp only [List.length_cons] at h2
      have f := flat_unflat l (by omega)
      have e' : M 0 = N :: c :: flat (unflat l) := by rw [e, f]
      exact ⟨N, c, unflat l, by rw [f], (key e').mp h3⟩
  · rintro ⟨N, c, es, h, p⟩
    exact ⟨⟨by simp [h], by simp [h, DenseOut.flat_length]⟩, (key h).mpr p⟩

theorem guard_fine : guard.fine = true := by decide

/-! ## Choosing between two lists -/

/-- List a if the test holds in the current store, and otherwise list b. -/
def choose (t : Exp) (a b : Slot) : Emit :=
  .app (.each (mul (.and t t) (len a)) (.one (get a (var 0)))) (.each (mul (no (.and t t)) (len b)) (.one (get b (var 0))))

theorem range_getD (l : List ℕ) : ((List.range l.length).flatMap fun i => [l.getD i 0]) = l := by
  rw [← List.map_eq_flatMap]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [List.getD_eq_getElem?_getD, h2]

open scoped Classical in
theorem choose_out {M : Store} {t : Exp} {a b : Slot} : (choose t a b).out M [] = if t.Tr M [] then M a else M b := by
  simp only [choose, Emit.out, val, and_val, and_self, List.getD_cons_zero, no]
  by_cases h : t.Tr M []
  · simpa [h] using range_getD _
  · simpa [h] using range_getD _

end MRCN.Num
