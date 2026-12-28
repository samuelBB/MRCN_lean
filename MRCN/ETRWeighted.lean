import MRCN.ETRSize

/-!
# Weighted membership (Corollary 5.4, membership half)

For positive-integer edge weights `w`, the weighted straight crossing count
is `∑_{pairs} w(e)w(f)·[proper crossing]`. `wformula g w K` replaces the
selector count of `formula` by `∑ w_i w_j z_ij ≥ 2K`, where weights are read
from the list `w` by edge position. `wmember`: some straight drawing has
weighted count at least `K` iff `wformula g w K` is satisfiable.
`wformula_size`: with weights below `2^r`, the size grows by at most
`M²·(2r+2)` over the unweighted bound.
-/

set_option autoImplicit false
noncomputable section
namespace MRCN.ETR
open Finset

/-- Weighted proper crossings of a straight drawing; ordered pairs, halved. -/
def wactual {V E : Type} [Fintype E] (G : E → V × V) (w : E → ℝ) (d : V → Pt) : ℝ :=
  (∑ i, ∑ j, w i * w j * mark (Graph.Proper (d (G i).1) (d (G i).2) (d (G j).1) (d (G j).2))) / 2

def wformula (g : Split.Encoded.Input) (w : List ℕ) (K : ℕ) : Form :=
  .and (Form.all ((pairs g.edges.length).map fun u => clause g.edges u.1 u.2))
    (.le (.sub (.const (2 * K)) (Poly.sum ((pairs g.edges.length).map fun u =>
      .mul (.const (w.getD u.1 0 * w.getD u.2 0)) (zv u.1 u.2)))))

variable (g : Split.Encoded.Input) (h : Arrangement.Serial.Wf g)

/-- Weight of an ordered edge pair. -/
def W (w : List ℕ) (u : Fin g.edges.length × Fin g.edges.length) : ℝ :=
  (w.getD u.1 0 : ℝ) * (w.getD u.2 0 : ℝ)

theorem eval_clauses (x : ℕ → ℝ) :
    (Form.all ((pairs g.edges.length).map fun u => clause g.edges u.1 u.2)).eval x ↔
      ∀ u : Fin g.edges.length × Fin g.edges.length, zOf g x u * (zOf g x u - 1) = 0 ∧
        (zOf g x u = 1 →
          Graph.sideProduct (Arrangement.Serial.graph g h) (dOf g x) u.1 u.2 < 0 ∧
          Graph.sideProduct (Arrangement.Serial.graph g h) (dOf g x) u.2 u.1 < 0) := by
  simp only [Form.eval_all, List.mem_map, zOf]
  constructor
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

theorem eval_wsum (w : List ℕ) (x : ℕ → ℝ) :
    (Poly.sum ((pairs g.edges.length).map fun u =>
      .mul (.const (w.getD u.1 0 * w.getD u.2 0)) (zv u.1 u.2))).eval x =
        ∑ u, W g w u * zOf g x u := by
  rw [Poly.eval_sum, List.map_map]
  have s := sum_pairs g.edges.length
    (fun i j => ((w.getD i 0 : ℝ) * (w.getD j 0 : ℝ)) * x (3 * Nat.pair i j + 2))
  simp only [Function.comp_def, Poly.eval, zv]
  push_cast
  rw [s, Fintype.sum_prod_type]
  simp only [W, zOf]
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range g.edges.length,
    ((w.getD i 0 : ℝ) * (w.getD j 0 : ℝ)) * x (3 * Nat.pair i j + 2))]
  exact Finset.sum_congr rfl fun i _ =>
    (Fin.sum_univ_eq_sum_range (fun j => ((w.getD i 0 : ℝ) * (w.getD j 0 : ℝ)) *
      x (3 * Nat.pair i j + 2)) _).symm

/-- Weighted existential-real membership through explicit syntax. -/
theorem wmember (w : List ℕ) (K : ℕ) :
    (∃ d : Vx g → Pt,
      (K : ℝ) ≤ wactual (Arrangement.Serial.graph g h) (fun i => (w.getD i 0 : ℝ)) d) ↔
      Holds (wformula g w K) := by
  let G := Arrangement.Serial.graph g h
  have step (d : Vx g → Pt) : (K : ℝ) ≤ wactual G (fun i => (w.getD i 0 : ℝ)) d ↔
      ∃ z : Fin g.edges.length × Fin g.edges.length → ℝ,
        (∀ u ∈ (univ : Finset _), z u * (z u - 1) = 0 ∧ (z u = 1 →
          Graph.sideProduct G d u.1 u.2 < 0 ∧ Graph.sideProduct G d u.2 u.1 < 0)) ∧
        2 * (K : ℝ) ≤ ∑ u ∈ univ, W g w u * z u := by
    rw [← selectors univ (fun u => Graph.sideProduct G d u.1 u.2)
      (fun u => Graph.sideProduct G d u.2 u.1) (W g w) (2 * K)
      (fun u _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    simp only [wactual, W, Fintype.sum_prod_type]
    simp only [Graph.proper_iff, Cross, Graph.sideProduct]
    constructor <;> intro l <;> linarith
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨z, hz, hK⟩ := (step d).1 hd
    refine ⟨enc g d z, ?_⟩
    simp only [wformula, Form.eval, Poly.eval, eval_clauses g h, eval_wsum, dOf_enc, zOf_enc]
    refine ⟨fun u => hz u (mem_univ u), ?_⟩
    push_cast
    linarith
  · rintro ⟨x, hx⟩
    simp only [wformula, Form.eval, Poly.eval, eval_clauses g h, eval_wsum] at hx
    refine ⟨dOf g x, (step _).2 ⟨zOf g x, fun u _ => hx.1 u, ?_⟩⟩
    push_cast at hx
    linarith [hx.2]

/-- The weighted formula has polynomial size. -/
theorem wformula_size (w : List ℕ) (K k m r : ℕ) (hk : ∀ e ∈ g.edges, e.1 < 2 ^ k ∧ e.2 < 2 ^ k)
    (hm : g.edges.length ≤ 2 ^ m) (hr : ∀ i, w.getD i 0 < 2 ^ r) :
    (wformula g w K).size ≤ g.edges.length * g.edges.length * (52 * (k + 2 * m + 2) + 2 * r + 52) +
      Nat.log 2 (2 * K) + 6 := by
  have A := size_all_le ((pairs g.edges.length).map fun u => clause g.edges u.1 u.2)
    (51 * (k + 2 * m + 2) + 48) (by
      simp only [List.mem_map]
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨hi, hj⟩ := mem_pairs.1 hu
      exact clause_size g k m hk hm hi hj)
  have B := size_sum_le ((pairs g.edges.length).map fun u =>
      Poly.mul (.const (w.getD u.1 0 * w.getD u.2 0)) (zv u.1 u.2)) (2 * m + 2 * r + 4) (by
      simp only [List.mem_map]
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨hi, hj⟩ := mem_pairs.1 hu
      have z := zv_size g m hm hi hj
      have p : w.getD u.1 0 * w.getD u.2 0 < 2 ^ (2 * r) := by
        rw [two_mul, pow_add]
        exact Nat.mul_lt_mul'' (hr _) (hr _)
      have l := log_lt_of_lt (t := 2 * r + 1) (p.trans (Nat.pow_lt_pow_right (by norm_num)
        (by omega))) (by omega)
      have c : ((w.getD u.1 0 : ℤ) * (w.getD u.2 0 : ℤ)).natAbs = w.getD u.1 0 * w.getD u.2 0 := by
        rw [Int.natAbs_mul]
        simp
      simp only [Poly.size, c]
      omega)
  simp only [List.length_map, length_pairs] at A B
  have c : (2 * (K : ℤ)).natAbs = 2 * K := by omega
  simp only [wformula, Form.size, Poly.size, c]
  nlinarith

end MRCN.ETR
