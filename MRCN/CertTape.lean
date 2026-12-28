import MRCN.NumberNP
import MRCN.CurveLanguage

/-! # The crossing thresholds are in NP on Turing machines

The checkers of `ConvexCert` and `PseudolinearCert` as tests in the numerical
language. `NumberNP` turns each into a polynomial-time multitape Turing
machine that reads the pair of input and certificate. -/
set_option autoImplicit false
namespace MRCN.Num
open Finset (range sum_congr)
open Charge Machines Machines.Prog Machines.Wire Incidence.Wiring Split.Encoded.Input
open Split hiding no
open DenseOut StarOut Split.Cert Costed
open Exp

/-! ## Boolean values -/

/-- The expression has value 1 or 0 as the Boolean says. -/
def Shows (e : Exp) (M : Store) (s : List ℕ) (b : Bool) : Prop := e.val M s = b.toNat

def either (a b : Exp) : Exp := no (.and (no a) (no b))

section
variable {M : Store} {s : List ℕ} {a b n : Exp} {p q : Bool}

theorem Shows.tr (h : Shows a M s p) : a.Tr M s ↔ p = true := by rw [Tr, h]; cases p <;> decide

theorem shows_lt {x y : ℕ} (h : a.val M s = x) (g : b.val M s = y) : Shows (lt a b) M s (decide (x < y)) := by
  simp only [Shows, lt, val, h, g]; by_cases l : x < y <;> simp [l]
theorem shows_eq {x y : ℕ} (h : a.val M s = x) (g : b.val M s = y) : Shows (eq a b) M s (decide (x = y)) := by
  rw [Shows, eq_val, h, g]; by_cases l : x = y <;> simp [l]
theorem Shows.no (h : Shows a M s p) : Shows (no a) M s (!p) := by
  simp only [Shows, Exp.no, val, show a.val M s = _ from h]; cases p <;> rfl
theorem Shows.and (h : Shows a M s p) (g : Shows b M s q) : Shows (.and a b) M s (p && q) := by
  simp only [Shows, Exp.and, val, show a.val M s = _ from h, show b.val M s = _ from g]; cases p <;> cases q <;> rfl
theorem Shows.or (h : Shows a M s p) (g : Shows b M s q) : Shows (either a b) M s (p || q) := by
  have := (h.no.and g.no).no
  rwa [← Bool.not_or, Bool.not_not] at this
theorem Shows.same (h : Shows a M s p) (g : Shows b M s q) : Shows (eq a b) M s (p == q) := by
  rw [Shows, eq_val, show a.val M s = _ from h, show b.val M s = _ from g]; cases p <;> cases q <;> rfl
theorem Shows.differ (h : Shows a M s p) (g : Shows b M s q) : Shows (Exp.no (eq a b)) M s (p != q) := (h.same g).no

theorem shows_bit {w : Bits} {i : ℕ} (h : M 1 = digits w) (g : a.val M s = i) : Shows (get 1 a) M s (w.getD i false) := by
  rw [Shows, val, g, h, digits_getD]
end

/-! ## Graph inputs with a certificate -/

/-- The number of edge ends. -/
def nEnds : Exp := .sub (len 0) (num 2)
def endN (i : Exp) : Exp := get 0 (.add i (num 2))

theorem nEnds_val {M : Store} {s : List ℕ} {N c : ℕ} {es : List (ℕ × ℕ)} (h : M 0 = N :: c :: flat es) :
    nEnds.val M s = 2*es.length := by simp [nEnds, val, h, DenseOut.flat_length]

theorem endN_val {M : Store} {s : List ℕ} {N c x : ℕ} {es : List (ℕ × ℕ)} {i : Exp} (h : M 0 = N :: c :: flat es)
    (g : i.val M s = x) : (endN i).val M s = endAt es x := by
  simp [endN, val, h, g, endAt]

/-- Test the graph, then t, then compare twice the threshold with the count. -/
def certTest (t n : Exp) : Exp := .and guard (.and t (no (lt n (mul (num 2) (get 0 (num 1))))))

theorem StackDecides.verify {t : Case → Bool} {s : Case → ℕ} (T : Flag Cert.All caseSize t) (S : Calc Cert.All caseSize s)
    (p : Plan) (tt n : Exp) (straight : p.straight = true) (f0 : p.fine = true) (f1 : tt.fine = true) (f2 : n.fine = true)
    (keep : ∀ M, p.run M 6 = M 6) (keep0 : ∀ M, p.run M 0 = M 0)
    (h : ∀ N c es w (M : Store), M 0 = N :: c :: flat es → M 1 = digits w →
      (tt.Tr (p.run M) [] ↔ t ((N, c, es), w) = true) ∧ n.val (p.run M) [] = s ((N, c, es), w)) :
    StackDecides fun y => ∃ x w, y = pair x w ∧ (Cert.verify T S x w).1 = true := by
  refine .check p (certTest tt n) straight f0 ?_ keep (fun xs w M h0 h1 => ?_) fun x w a => ?_
  · have g := guard_fine
    simp [certTest, Exp.fine, Exp.and, Exp.no, Exp.lt, g, f1, f2]
  · rw [verify_iff, certTest, tr_and, tr_and, tr_no, tr_lt, guard_spec, keep0, h0]
    constructor
    · rintro ⟨⟨N, c, es, rfl, pl⟩, a, b⟩
      obtain ⟨u, v⟩ := h N c es w M h0 h1
      refine ⟨N, c, es, rfl, pl, u.mp a, ?_⟩
      rw [v] at b
      simp only [val, keep0, h0, List.getD_cons_succ, List.getD_cons_zero] at b
      omega
    · rintro ⟨N, c, es, e, pl, a, b⟩
      obtain rfl := fields_injective e
      obtain ⟨u, v⟩ := h N c es w M h0 h1
      refine ⟨⟨N, c, es, rfl, pl⟩, u.mpr a, ?_⟩
      rw [v]
      simp only [val, keep0, h0, List.getD_cons_succ, List.getD_cons_zero]
      omega
  · obtain ⟨N, c, es, rfl, -⟩ := (verify_iff _ _ _ _).mp a
    exact ⟨_, rfl⟩

theorem PolyDecides.verify {t : Case → Bool} {s : Case → ℕ} (T : Flag Cert.All caseSize t) (S : Calc Cert.All caseSize s)
    (p : Plan) (tt n : Exp) (straight : p.straight = true) (f0 : p.fine = true) (f1 : tt.fine = true) (f2 : n.fine = true)
    (keep : ∀ M, p.run M 6 = M 6) (keep0 : ∀ M, p.run M 0 = M 0)
    (h : ∀ N c es w (M : Store), M 0 = N :: c :: flat es → M 1 = digits w →
      (tt.Tr (p.run M) [] ↔ t ((N, c, es), w) = true) ∧ n.val (p.run M) [] = s ((N, c, es), w)) :
    PolyDecides fun y => ∃ x w, y = pair x w ∧ (Cert.verify T S x w).1 = true := 
  (StackDecides.verify T S p tt n straight f0 f1 f2 keep keep0 h).poly

/-! ## Convex drawings -/

/-- List 2 holds the position of every end. -/
def posPlan : Plan := .set 2 (.each nEnds (.one (.sum nEnds (get 1 (.add (mul (var 1) nEnds) (var 0))))))
def fitsN : Exp := .all nEnds (.all nEnds (eq (eq (endN (var 1)) (endN (var 0))) (eq (get 2 (var 1)) (get 2 (var 0)))))
def ccwN (x y z : Exp) : Exp :=
  either (.and (lt x y) (lt y z)) (either (.and (lt y z) (lt z x)) (.and (lt z x) (lt x y)))
def crossN (x y z w : Exp) : Exp :=
  .and (either (.and (ccwN x y z) (ccwN y x w)) (.and (ccwN y x z) (ccwN x y w)))
    (either (.and (ccwN z w x) (ccwN w z y)) (.and (ccwN w z x) (ccwN z w y)))
def firstN (i : Exp) : Exp := mul (num 2) i
def secondN (i : Exp) : Exp := .add (mul (num 2) i) (num 1)
def tallyN : Exp := .sum nEdges (.sum nEdges
  (crossN (get 2 (firstN (var 1))) (get 2 (secondN (var 1))) (get 2 (firstN (var 0))) (get 2 (secondN (var 0)))))

section
variable {M : Store} {s : List ℕ} {a b c d : Exp} {x y z w : ℕ}
theorem shows_ccw (h1 : a.val M s = x) (h2 : b.val M s = y) (h3 : c.val M s = z) :
    Shows (ccwN a b c) M s (ccwRanks x y z) := by
  have e : ccwRanks x y z = ((decide (x < y) && decide (y < z)) || ((decide (y < z) && decide (z < x)) ||
      (decide (z < x) && decide (x < y)))) := by simp [ccwRanks]
  rw [e]
  exact ((shows_lt h1 h2).and (shows_lt h2 h3)).or (((shows_lt h2 h3).and (shows_lt h3 h1)).or ((shows_lt h3 h1).and (shows_lt h1 h2)))

theorem shows_cross (h1 : a.val M s = x) (h2 : b.val M s = y) (h3 : c.val M s = z) (h4 : d.val M s = w) :
    Shows (crossN a b c d) M s (crossRanks x y z w) :=
  (((shows_ccw h1 h2 h3).and (shows_ccw h2 h1 h4)).or ((shows_ccw h2 h1 h3).and (shows_ccw h1 h2 h4))).and
    (((shows_ccw h3 h4 h1).and (shows_ccw h4 h3 h2)).or ((shows_ccw h4 h3 h1).and (shows_ccw h3 h4 h2)))
end

theorem convex_stack : StackDecides fun y => ∃ x w, y = pair x w ∧ (Cert.verify fitsF tallyC x w).1 = true := by
  refine .verify fitsF tallyC posPlan fitsN tallyN rfl (by decide) (by decide) (by decide)
    (fun _ => Function.update_of_ne (by decide) _ _) (fun _ => Function.update_of_ne (by decide) _ _)
    fun N c es w M h0 h1 => ?_
  have k0 : posPlan.run M 0 = N :: c :: flat es := (Function.update_of_ne (by decide) _ _).trans h0
  have k2 : posPlan.run M 2 = (Emit.each nEnds (.one (.sum nEnds (get 1 (.add (mul (var 1) nEnds) (var 0)))))).out M [] := by
    change Function.update M (2 : Slot) _ 2 = _
    exact Function.update_self (2 : Slot) _ _
  have at2 (i : ℕ) (hi : i < 2*es.length) : (posPlan.run M 2).getD i 0 = place ((N, c, es), w) i := by
    rw [k2]
    simp only [Emit.out, nEnds_val h0]
    obtain ⟨-, b⟩ := list_out (2*es.length) fun i => (Exp.sum nEnds (get 1 (.add (mul (var 1) nEnds) (var 0)))).val M [i]
    refine (b i hi).trans ?_
    simp only [val, nEnds_val h0, h1, List.getD_cons_zero, List.getD_cons_succ, digits_getD]
    rfl
  generalize posPlan.run M = D at k0 at2 ⊢
  constructor
  · simp only [fitsN, tr_all, nEnds_val k0, fits, decide_eq_true_eq]
    refine forall₂_congr fun i hi => forall₂_congr fun j hj => ?_
    refine Shows.tr (((shows_eq (endN_val k0 rfl) (endN_val k0 rfl)).same (shows_eq ?_ ?_)))
    · exact at2 i hi
    · exact at2 j hj
  · simp only [tallyN, tallyRanks]
    rw [val, edges_val k0]
    refine sum_congr rfl fun i hi => ?_
    rw [val, edges_val k0]
    refine sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hi hj
    exact shows_cross (at2 _ (by simp only [firstN, val, List.getD_cons_zero, List.getD_cons_succ]; omega))
      (at2 _ (by simp only [secondN, val, List.getD_cons_zero, List.getD_cons_succ]; omega))
      (at2 _ (by simp only [firstN, val, List.getD_cons_zero]; omega))
      (at2 _ (by simp only [secondN, val, List.getD_cons_zero]; omega))

theorem convex_decides : PolyDecides fun y => ∃ x w, y = pair x w ∧ (Cert.verify fitsF tallyC x w).1 = true := convex_stack.poly

/-- The convex crossing threshold is in NP. -/
theorem convex_np : NPTime (crossLanguage .convex) := .of_verifier convexVerifier convex_decides

/-! ## Pseudolinear drawings -/

def tableN (x y z : Exp) : Exp := get 1 (.add (mul (.add (mul x nEnds) y) nEnds) z)
def sameN (x y : Exp) : Exp := eq (endN x) (endN y)
def oneN (p q a b : Exp) : Exp :=
  either (no (sameN p q)) (.and (eq (tableN p a b) (tableN q a b)) (.and (eq (tableN a p b) (tableN a q b))
    (eq (tableN a b p) (tableN a b q))))
def threeN (p q a : Exp) : Exp :=
  either (either (sameN p q) (either (sameN p a) (sameN q a)))
    (.and (eq (tableN q p a) (no (tableN p q a))) (eq (tableN q a p) (tableN p q a)))
def apartN (p q a b : Exp) : Exp :=
  either (sameN p q) (either (sameN p a) (either (sameN p b) (either (sameN q a) (either (sameN q b) (sameN a b)))))
def fourN (p q a b : Exp) : Exp :=
  either (apartN p q a b) (no (.and (eq (tableN p q a) (no (tableN p q b)))
    (.and (eq (tableN p q a) (tableN p a b)) (eq (tableN p q a) (no (tableN q a b))))))
def fiveN (p q a b c : Exp) : Exp :=
  either (either (sameN p q) (either (sameN p a) (either (sameN p b) (either (sameN p c) (either (sameN q a)
    (either (sameN q b) (either (sameN q c) (either (sameN a b) (either (sameN a c) (sameN b c))))))))))
    (no (.and (eq (eq (tableN p a b) (tableN p q c)) (eq (tableN p b c) (tableN p q a)))
      (eq (eq (tableN p b c) (tableN p q a)) (eq (tableN p c a) (tableN p q b)))))
def everyN (p q a b c : Exp) : Exp := .and (oneN p q a b) (.and (threeN p q a) (.and (fourN p q a b) (fiveN p q a b c)))
def clashN (a b c d : Exp) : Exp :=
  .and (no (apartN a b c d)) (.and (no (eq (tableN c d a) (tableN c d b))) (no (eq (tableN a b c) (tableN a b d))))
def orderN : Exp := .all nEnds (.all nEnds (.all nEnds (.all nEnds (.all nEnds
  (everyN (var 4) (var 3) (var 2) (var 1) (var 0))))))
def hitsN : Exp := .sum nEdges (.sum nEdges (clashN (firstN (var 1)) (secondN (var 1)) (firstN (var 0)) (secondN (var 0))))

section
variable {M : Store} {s : List ℕ} {N K : ℕ} {es : List (ℕ × ℕ)} {w : Bits} (h0 : M 0 = N :: K :: flat es) (h1 : M 1 = digits w)
variable {p q a b c : Exp} {p' q' a' b' c' : ℕ}
include h0

theorem shows_same (hp : p.val M s = p') (hq : q.val M s = q') :
    Shows (sameN p q) M s (same (ends ((N, K, es), w)) p' q') := shows_eq (endN_val h0 hp) (endN_val h0 hq)

theorem shows_apart (hp : p.val M s = p') (hq : q.val M s = q') (ha : a.val M s = a') (hb : b.val M s = b') :
    Shows (apartN p q a b) M s (let E := ends ((N, K, es), w)
      same E p' q' || (same E p' a' || (same E p' b' || (same E q' a' || (same E q' b' || same E a' b'))))) :=
  (shows_same h0 hp hq).or ((shows_same h0 hp ha).or ((shows_same h0 hp hb).or ((shows_same h0 hq ha).or
    ((shows_same h0 hq hb).or (shows_same h0 ha hb)))))

include h1

theorem shows_table (hp : p.val M s = p') (hq : q.val M s = q') (ha : a.val M s = a') :
    Shows (tableN p q a) M s (table3 ((N, K, es), w) p' q' a') :=
  shows_bit h1 (by simp only [val, hp, hq, ha, nEnds_val h0])

theorem shows_every (hp : p.val M s = p') (hq : q.val M s = q') (ha : a.val M s = a') (hb : b.val M s = b')
    (hc : c.val M s = c') :
    Shows (everyN p q a b c) M s (testAll (ends ((N, K, es), w)) (table3 ((N, K, es), w)) p' q' a' b' c') := by
  have T {x y z : Exp} {x' y' z' : ℕ} (hx : x.val M s = x') (hy : y.val M s = y') (hz : z.val M s = z') :=
    shows_table h0 h1 hx hy hz
  have E {x y : Exp} {x' y' : ℕ} (hx : x.val M s = x') (hy : y.val M s = y') := shows_same (w := w) h0 hx hy
  have one : Shows (oneN p q a b) M s (testOne (ends ((N, K, es), w)) (table3 ((N, K, es), w)) p' q' a' b') :=
    (E hp hq).no.or (((T hp ha hb).same (T hq ha hb)).and (((T ha hp hb).same (T ha hq hb)).and ((T ha hb hp).same (T ha hb hq))))
  have three : Shows (threeN p q a) M s (testThree (ends ((N, K, es), w)) (table3 ((N, K, es), w)) p' q' a') :=
    ((E hp hq).or ((E hp ha).or (E hq ha))).or (((T hq hp ha).same (T hp hq ha).no).and ((T hq ha hp).same (T hp hq ha)))
  have four : Shows (fourN p q a b) M s (testFour (ends ((N, K, es), w)) (table3 ((N, K, es), w)) p' q' a' b') :=
    (shows_apart h0 hp hq ha hb).or (((T hp hq ha).same (T hp hq hb).no).and (((T hp hq ha).same (T hp ha hb)).and
      ((T hp hq ha).same (T hq ha hb).no))).no
  have five : Shows (fiveN p q a b c) M s (testFive (ends ((N, K, es), w)) (table3 ((N, K, es), w)) p' q' a' b' c') :=
    ((E hp hq).or ((E hp ha).or ((E hp hb).or ((E hp hc).or ((E hq ha).or ((E hq hb).or ((E hq hc).or
      ((E ha hb).or ((E ha hc).or (E hb hc)))))))))).or
      ((((T hp ha hb).same (T hp hq hc)).same ((T hp hb hc).same (T hp hq ha))).and
        (((T hp hb hc).same (T hp hq ha)).same ((T hp hc ha).same (T hp hq hb)))).no
  exact one.and (three.and (four.and five))

theorem shows_clash (hp : p.val M s = p') (hq : q.val M s = q') (ha : a.val M s = a') (hb : b.val M s = b') :
    Shows (clashN p q a b) M s (hitEnds (ends ((N, K, es), w)) (table3 ((N, K, es), w)) p' q' a' b') := by
  have T {x y z : Exp} {x' y' z' : ℕ} (hx : x.val M s = x') (hy : y.val M s = y') (hz : z.val M s = z') :=
    shows_table h0 h1 hx hy hz
  exact (shows_apart h0 hp hq ha hb).no.and (((T ha hb hp).differ (T ha hb hq)).and ((T hp hq ha).differ (T hp hq hb)))
end

theorem pseudolinear_stack : StackDecides fun y => ∃ x w, y = pair x w ∧ (Cert.verify orderF hitsC x w).1 = true := by
  refine .verify orderF hitsC (.set 2 .nil) orderN hitsN rfl rfl (by decide) (by decide)
    (fun _ => Function.update_of_ne (by decide) _ _) (fun _ => Function.update_of_ne (by decide) _ _)
    fun N c es w M h0 h1 => ?_
  have k0 : (Plan.set 2 .nil).run M 0 = N :: c :: flat es := (Function.update_of_ne (by decide) _ _).trans h0
  have k1 : (Plan.set 2 .nil).run M 1 = digits w := (Function.update_of_ne (by decide) _ _).trans h1
  generalize (Plan.set 2 .nil).run M = D at k0 k1 ⊢
  constructor
  · rw [orderAll_iff]
    simp only [orderN, tr_all, nEnds_val k0]
    exact forall₂_congr fun p _ => forall₂_congr fun q _ => forall₂_congr fun a _ => forall₂_congr fun b _ =>
      forall₂_congr fun c _ => (shows_every k0 k1 rfl rfl rfl rfl rfl).tr
  · simp only [hitsN, hits]
    rw [val, edges_val k0]
    refine sum_congr rfl fun i _ => ?_
    rw [val, edges_val k0]
    exact sum_congr rfl fun j _ => shows_clash k0 k1 rfl rfl rfl rfl

theorem pseudolinear_decides : PolyDecides fun y => ∃ x w, y = pair x w ∧ (Cert.verify orderF hitsC x w).1 = true := pseudolinear_stack.poly

/-- The pseudolinear crossing threshold is in NP. -/
theorem pseudolinear_np : NPTime (crossLanguage .pseudolinear) := .of_verifier pseudolinearVerifier pseudolinear_decides

/-- The same for drawings with arbitrary pseudolinear curves. -/
theorem curve_np : NPTime curveLanguage := by rw [curve_language]; exact pseudolinear_np
end MRCN.Num
