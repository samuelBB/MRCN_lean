import MRCN.SerialThreshold
import MRCN.StraightCuts
import MRCN.Membership

/-!
# Existential theory of the reals: syntax and the MRCN membership formula (2.1)

Mathlib has no `∃ℝ` class, so we fix a small explicit syntax. `Poly` is a
polynomial expression tree over variables `x₀, x₁, …` and integer constants.
`Form` holds atoms `p = 0`, `p < 0`, `p ≤ 0` combined with `∧` and `∨`. A
formula is read with all variables existentially quantified (`Holds`). Sizes
count nodes, with variables and constants charged their bit length.

`formula g K` follows the paper's membership lemma for an encoded graph
input `g` (`Split.Encoded.Input`). It uses coordinates `x_{3a}, x_{3a+1}` for
vertex label `a`, and a selector `x_{3·pair(i,j)+2}` for each ordered pair of
edge positions. `member`: for a well-formed input, `K ≤ maxrcr` holds exactly
when `formula g K` is satisfiable. Here `maxrcr` is
`Split.opt Split.straight (Serial.graph g h)`.
-/

set_option autoImplicit false
noncomputable section
namespace MRCN.ETR
open Finset

inductive Poly where
  | var (n : ℕ)
  | const (c : ℤ)
  | add (p q : Poly)
  | sub (p q : Poly)
  | mul (p q : Poly)

namespace Poly

def eval (x : ℕ → ℝ) : Poly → ℝ
  | var n => x n
  | const c => c
  | add p q => p.eval x + q.eval x
  | sub p q => p.eval x - q.eval x
  | mul p q => p.eval x * q.eval x

def size : Poly → ℕ
  | var n => Nat.log 2 n + 1
  | const c => Nat.log 2 c.natAbs + 1
  | add p q => p.size + q.size + 1
  | sub p q => p.size + q.size + 1
  | mul p q => p.size + q.size + 1

def sum : List Poly → Poly
  | [] => const 0
  | p :: ps => add p (sum ps)

theorem eval_sum (x : ℕ → ℝ) (ps : List Poly) : (sum ps).eval x = (ps.map (eval x)).sum := by
  induction ps with
  | nil => simp [sum, eval]
  | cons p ps ih => simp [sum, eval, ih]

end Poly

inductive Form where
  | eq (p : Poly)
  | lt (p : Poly)
  | le (p : Poly)
  | and (φ ψ : Form)
  | or (φ ψ : Form)
  | top

namespace Form

def eval (x : ℕ → ℝ) : Form → Prop
  | eq p => p.eval x = 0
  | lt p => p.eval x < 0
  | le p => p.eval x ≤ 0
  | and φ ψ => φ.eval x ∧ ψ.eval x
  | or φ ψ => φ.eval x ∨ ψ.eval x
  | top => True

def size : Form → ℕ
  | eq p => p.size + 1
  | lt p => p.size + 1
  | le p => p.size + 1
  | and φ ψ => φ.size + ψ.size + 1
  | or φ ψ => φ.size + ψ.size + 1
  | top => 1

def all : List Form → Form
  | [] => top
  | φ :: φs => and φ (all φs)

theorem eval_all (x : ℕ → ℝ) (φs : List Form) : (all φs).eval x ↔ ∀ φ ∈ φs, φ.eval x := by
  induction φs with
  | nil => simp [all, eval]
  | cons φ φs ih => simp [all, eval, ih]

end Form

/-- An existential sentence: some real assignment satisfies the formula. -/
def Holds (φ : Form) : Prop := ∃ x : ℕ → ℝ, φ.eval x

/-! ## The membership formula -/

def xv (a : ℕ) : Poly := .var (3 * a)
def yv (a : ℕ) : Poly := .var (3 * a + 1)
def zv (i j : ℕ) : Poly := .var (3 * Nat.pair i j + 2)

/-- `MRCN.det` of three vertex labels. -/
def detP (a b c : ℕ) : Poly :=
  .add (.add (.mul (.sub (yv a) (yv b)) (xv c)) (.mul (.sub (xv b) (xv a)) (yv c)))
    (.sub (.mul (xv a) (yv b)) (.mul (yv a) (xv b)))

def sideP (e f : ℕ × ℕ) : Poly := .mul (detP e.1 e.2 f.1) (detP e.1 e.2 f.2)

/-- Selector `z` is `0` or `1`, and `z = 1` certifies a proper crossing. -/
def clause (es : List (ℕ × ℕ)) (i j : ℕ) : Form :=
  .and (.eq (.mul (zv i j) (.sub (zv i j) (.const 1))))
    (.or (.eq (zv i j)) (.and (.lt (sideP (es.getD i (0, 0)) (es.getD j (0, 0))))
      (.lt (sideP (es.getD j (0, 0)) (es.getD i (0, 0))))))

def pairs (M : ℕ) : List (ℕ × ℕ) :=
  (List.range M).flatMap fun i => (List.range M).map fun j => (i, j)

/-- Both orientations of each edge pair are indexed, so the bound is `2K`. -/
def formula (g : Split.Encoded.Input) (K : ℕ) : Form :=
  .and (Form.all ((pairs g.edges.length).map fun u => clause g.edges u.1 u.2))
    (.le (.sub (.const (2 * K)) (Poly.sum ((pairs g.edges.length).map fun u => zv u.1 u.2))))

/-! ## Semantics -/

theorem mem_pairs {M : ℕ} {u : ℕ × ℕ} : u ∈ pairs M ↔ u.1 < M ∧ u.2 < M := by
  rcases u with ⟨i, j⟩
  simp [pairs, List.mem_flatMap]

theorem sum_range_list (M : ℕ) (f : ℕ → ℝ) :
    ((List.range M).map f).sum = ∑ j ∈ range M, f j := by
  induction M with
  | zero => simp
  | succ M ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem sum_pairs (M : ℕ) (f : ℕ → ℕ → ℝ) :
    ((pairs M).map fun u => f u.1 u.2).sum = ∑ i ∈ range M, ∑ j ∈ range M, f i j := by
  have gen : ∀ n, (((List.range n).flatMap fun i => (List.range M).map fun j => (i, j)).map
      fun u => f u.1 u.2).sum = ∑ i ∈ range n, ∑ j ∈ range M, f i j := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih,
        sum_range_succ]
      simp [List.map_map, Function.comp_def, sum_range_list]
  exact gen M

theorem detP_eval (x : ℕ → ℝ) (a b c : ℕ) :
    (detP a b c).eval x = det (x (3 * a), x (3 * a + 1)) (x (3 * b), x (3 * b + 1))
      (x (3 * c), x (3 * c + 1)) := by
  simp only [detP, Poly.eval, xv, yv, det, join, Form.val]

theorem getD_of_lt {α : Type} (l : List α) {i : ℕ} (hi : i < l.length) (a : α) :
    l.getD i a = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- The vertex type of an encoded input. -/
abbrev Vx (g : Split.Encoded.Input) := {a // a ∈ g.vertices.toFinset}

variable (g : Split.Encoded.Input) (h : Arrangement.Serial.Wf g)

/-- Vertex coordinates read from an assignment. -/
def dOf (x : ℕ → ℝ) : Vx g → Pt := fun v => (x (3 * v.1), x (3 * v.1 + 1))

/-- Selectors read from an assignment. -/
def zOf (x : ℕ → ℝ) : Fin g.edges.length × Fin g.edges.length → ℝ := fun u => x (3 * Nat.pair u.1 u.2 + 2)

/-- An assignment encoding coordinates and selectors. -/
def enc (d : Vx g → Pt) (z : Fin g.edges.length × Fin g.edges.length → ℝ) (n : ℕ) : ℝ :=
  if n % 3 = 2 then
    if hz : (Nat.unpair (n / 3)).1 < g.edges.length ∧ (Nat.unpair (n / 3)).2 < g.edges.length then
      z (⟨_, hz.1⟩, ⟨_, hz.2⟩) else 0
  else if hv : n / 3 ∈ g.vertices.toFinset then
    if n % 3 = 0 then (d ⟨n / 3, hv⟩).1 else (d ⟨n / 3, hv⟩).2
  else 0

theorem dOf_enc (d : Vx g → Pt) (z : Fin g.edges.length × Fin g.edges.length → ℝ) : dOf g (enc g d z) = d := by
  funext v
  have a : (3 * v.1) % 3 = 0 := by omega
  have b : (3 * v.1) / 3 = v.1 := by omega
  have c : (3 * v.1 + 1) % 3 = 1 := by omega
  have e : (3 * v.1 + 1) / 3 = v.1 := by omega
  simp only [dOf, enc, a, b, c, e, v.2]
  simp

theorem zOf_enc (d : Vx g → Pt) (z : Fin g.edges.length × Fin g.edges.length → ℝ) : zOf g (enc g d z) = z := by
  funext u
  have a : (3 * Nat.pair u.1 u.2 + 2) % 3 = 2 := by omega
  have b : (3 * Nat.pair u.1 u.2 + 2) / 3 = Nat.pair u.1 u.2 := by omega
  simp only [zOf, enc, a, b, Nat.unpair_pair, if_true, Fin.is_lt, and_self, dif_pos]

theorem sideP_eval (x : ℕ → ℝ) (i j : Fin g.edges.length) :
    (sideP (g.edges.getD i (0, 0)) (g.edges.getD j (0, 0))).eval x =
      Graph.sideProduct (Arrangement.Serial.graph g h) (dOf g x) i j := by
  simp only [sideP, Poly.eval, detP_eval, Graph.sideProduct, Arrangement.Serial.graph, dOf,
    getD_of_lt _ i.2, getD_of_lt _ j.2]

/-- The formula says exactly what `Graph.exists_real` asks of `dOf x`, `zOf x`. -/
theorem eval_formula (K : ℕ) (x : ℕ → ℝ) :
    (formula g K).eval x ↔
      (∀ u : Fin g.edges.length × Fin g.edges.length, zOf g x u * (zOf g x u - 1) = 0 ∧ (zOf g x u = 1 →
        Graph.sideProduct (Arrangement.Serial.graph g h) (dOf g x) u.1 u.2 < 0 ∧
        Graph.sideProduct (Arrangement.Serial.graph g h) (dOf g x) u.2 u.1 < 0)) ∧
        2 * (K : ℝ) ≤ ∑ u, zOf g x u := by
  simp only [formula, Form.eval, Form.eval_all, List.mem_map, Poly.eval, Poly.eval_sum,
    List.map_map]
  simp only [zOf]
  apply and_congr
  · constructor
    · intro H u
      have c := H _ ⟨(u.1.1, u.2.1), mem_pairs.2 ⟨u.1.2, u.2.2⟩, rfl⟩
      simp only [clause, Form.eval, Poly.eval, zv, Int.cast_one, sideP_eval g h x u.1 u.2,
        sideP_eval g h x u.2 u.1] at c
      refine ⟨c.1, fun one => ?_⟩
      rcases c.2 with z | s
      · linarith
      · exact s
    · rintro H _ ⟨⟨i, j⟩, hu, rfl⟩
      obtain ⟨hi, hj⟩ := mem_pairs.1 hu
      have c := H (⟨i, hi⟩, ⟨j, hj⟩)
      have si := sideP_eval g h x ⟨i, hi⟩ ⟨j, hj⟩
      have sj := sideP_eval g h x ⟨j, hj⟩ ⟨i, hi⟩
      simp only at si sj
      simp only [clause, Form.eval, Poly.eval, zv, Int.cast_one, si, sj]
      refine ⟨c.1, ?_⟩
      rcases mul_eq_zero.1 c.1 with z | z
      · exact Or.inl z
      · exact Or.inr (c.2 (by linarith))
  · have s := sum_pairs g.edges.length (fun i j => x (3 * Nat.pair i j + 2))
    simp only [Function.comp_def, zv, Poly.eval]
    rw [s, Fintype.sum_prod_type]
    have hF : (∑ a : Fin g.edges.length, ∑ b : Fin g.edges.length, x (3 * Nat.pair a b + 2)) =
        ∑ i ∈ range g.edges.length, ∑ j ∈ range g.edges.length, x (3 * Nat.pair i j + 2) := by
      rw [← Fin.sum_univ_eq_sum_range
        (fun i => ∑ j ∈ range g.edges.length, x (3 * Nat.pair i j + 2))]
      exact Finset.sum_congr rfl fun i _ =>
        Fin.sum_univ_eq_sum_range (fun j => x (3 * Nat.pair i j + 2)) _
    push_cast
    constructor <;> intro l <;> linarith

/-- Maximum rectilinear crossing number as a drawing in general position. -/
theorem opt_iff {V E : Type} [Fintype V] [Fintype E] (G : E → V × V) (K : ℝ) :
    K ≤ Split.opt Split.straight G ↔ ∃ d, Graph.gp d ∧ K ≤ Graph.actual G d := by
  obtain ⟨d, _, eq, best⟩ := Split.straight_opt G
  have same (y : V → Pt) : Precision.crossings G y = Graph.actual G y := rfl
  constructor
  · intro hk
    obtain ⟨d', gd, more⟩ := Graph.general G d
    rw [← Graph.actual_eq, ← Graph.actual_eq, ← same, eq] at more
    exact ⟨d', gd, hk.trans more⟩
  · rintro ⟨y, _, hy⟩
    rw [← same] at hy
    exact (hy.trans (best y)).trans eq.le

/-- Existential-real membership of the threshold problem, through explicit syntax. -/
theorem member (K : ℕ) :
    (K : ℝ) ≤ Split.opt Split.straight (Arrangement.Serial.graph g h) ↔ Holds (formula g K) := by
  rw [opt_iff, Graph.exists_real]
  constructor
  · rintro ⟨d, z, H⟩
    refine ⟨enc g d z, (eval_formula g h K _).2 ?_⟩
    rw [dOf_enc, zOf_enc]
    exact H
  · rintro ⟨x, hx⟩
    exact ⟨dOf g x, zOf g x, (eval_formula g h K x).1 hx⟩

end MRCN.ETR
