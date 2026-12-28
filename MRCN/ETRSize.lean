import MRCN.ETRMembership
import MRCN.SerialSize

/-!
# Size of the membership formula (2.1)

`formula_size`: if every edge label is below `2^k` and there are at most
`2^m` edges, the membership formula has size at most
`M²·(52·(k + 2m + 2) + 50) + log₂(2K) + 6`, where `M` is the number of edges.
Variables and constants are charged their bit length. This is polynomial in
the edge count, the label bit length and the bit length of `K`. The
matching lower bound, that the input bits grow at least as fast as these
quantities, is not formalized here; `Serial.size_le` is the upper bound.
-/

set_option autoImplicit false
noncomputable section
namespace MRCN.ETR

theorem log_lt_of_lt {n t : ℕ} (h : n < 2 ^ t) (ht : 0 < t) : Nat.log 2 n < t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using ht
  · exact Nat.log_lt_of_lt_pow hn.ne' h

theorem size_all_le (φs : List Form) (c : ℕ) (h : ∀ φ ∈ φs, φ.size ≤ c) :
    (Form.all φs).size ≤ φs.length * (c + 1) + 1 := by
  induction φs with
  | nil => simp [Form.all, Form.size]
  | cons φ φs ih =>
    simp only [Form.all, Form.size, List.length_cons]
    have a := h φ (by simp)
    have b := ih fun ψ hψ => h ψ (by simp [hψ])
    nlinarith

theorem size_sum_le (ps : List Poly) (c : ℕ) (h : ∀ p ∈ ps, p.size ≤ c) :
    (Poly.sum ps).size ≤ ps.length * (c + 1) + 1 := by
  induction ps with
  | nil => simp [Poly.sum, Poly.size]
  | cons p ps ih =>
    simp only [Poly.sum, Poly.size, List.length_cons]
    have a := h p (by simp)
    have b := ih fun q hq => h q (by simp [hq])
    nlinarith

theorem length_pairs (M : ℕ) : (pairs M).length = M * M := by
  have gen : ∀ n, ((List.range n).flatMap fun i => (List.range M).map fun j => (i, j)).length =
      n * M := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih]
      simp [Nat.succ_mul]
  exact gen M

variable (g : Split.Encoded.Input) (k m : ℕ)

section
variable (hk : ∀ e ∈ g.edges, e.1 < 2 ^ k ∧ e.2 < 2 ^ k) (hm : g.edges.length ≤ 2 ^ m)
include hk

theorem vertex_var {i : ℕ} (hi : i < g.edges.length) :
    (xv (g.edges.getD i (0, 0)).1).size ≤ k + 2 ∧ (yv (g.edges.getD i (0, 0)).1).size ≤ k + 2 ∧
      (xv (g.edges.getD i (0, 0)).2).size ≤ k + 2 ∧ (yv (g.edges.getD i (0, 0)).2).size ≤ k + 2 := by
  rw [getD_of_lt _ hi]
  obtain ⟨a, b⟩ := hk _ (List.getElem_mem hi)
  have p : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [pow_add]; ring
  have l1 := log_lt_of_lt (n := 3 * (g.edges[i]).1) (t := k + 2) (by omega) (by omega)
  have l2 := log_lt_of_lt (n := 3 * (g.edges[i]).1 + 1) (t := k + 2) (by omega) (by omega)
  have l3 := log_lt_of_lt (n := 3 * (g.edges[i]).2) (t := k + 2) (by omega) (by omega)
  have l4 := log_lt_of_lt (n := 3 * (g.edges[i]).2 + 1) (t := k + 2) (by omega) (by omega)
  simp only [xv, yv, Poly.size]
  omega

theorem detP_size {i j : ℕ} (hi : i < g.edges.length) (hj : j < g.edges.length) :
    (sideP (g.edges.getD i (0, 0)) (g.edges.getD j (0, 0))).size ≤ 24 * (k + 2) + 19 := by
  have a := vertex_var g k hk hi
  have b := vertex_var g k hk hj
  simp only [xv, yv] at a b
  simp only [sideP, detP, xv, yv, Poly.size] at *
  omega

end

theorem zv_size (hm : g.edges.length ≤ 2 ^ m) {i j : ℕ} (hi : i < g.edges.length)
    (hj : j < g.edges.length) : (zv i j).size ≤ 2 * m + 2 := by
  have p := Nat.pair_lt_max_add_one_sq i j
  have q : (max i j + 1) ^ 2 ≤ 2 ^ m * 2 ^ m := by
    rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have r : 2 ^ (2 * m + 2) = 4 * (2 ^ m * 2 ^ m) := by rw [pow_add, two_mul, pow_add]; ring
  have l := log_lt_of_lt (n := 3 * Nat.pair i j + 2) (t := 2 * m + 2) (by omega) (by omega)
  simp only [zv, Poly.size]
  omega

theorem clause_size (hk : ∀ e ∈ g.edges, e.1 < 2 ^ k ∧ e.2 < 2 ^ k)
    (hm : g.edges.length ≤ 2 ^ m) {i j : ℕ} (hi : i < g.edges.length) (hj : j < g.edges.length) :
    (clause g.edges i j).size ≤ 51 * (k + 2 * m + 2) + 48 := by
  have z := zv_size g m hm hi hj
  have a := detP_size g k hk hi hj
  have b := detP_size g k hk hj hi
  simp only [clause, Form.size, Poly.size, Int.natAbs_one, Nat.log_one_right] at *
  omega

/-- The membership formula has polynomial size. -/
theorem formula_size (K : ℕ) (hk : ∀ e ∈ g.edges, e.1 < 2 ^ k ∧ e.2 < 2 ^ k)
    (hm : g.edges.length ≤ 2 ^ m) :
    (formula g K).size ≤
      g.edges.length * g.edges.length * (52 * (k + 2 * m + 2) + 50) + Nat.log 2 (2 * K) + 6 := by
  have A := size_all_le ((pairs g.edges.length).map fun u => clause g.edges u.1 u.2)
    (51 * (k + 2 * m + 2) + 48) (by
      simp only [List.mem_map]
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨hi, hj⟩ := mem_pairs.1 hu
      exact clause_size g k m hk hm hi hj)
  have B := size_sum_le ((pairs g.edges.length).map fun u => zv u.1 u.2) (2 * m + 2) (by
      simp only [List.mem_map]
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨hi, hj⟩ := mem_pairs.1 hu
      exact zv_size g m hm hi hj)
  simp only [List.length_map, length_pairs] at A B
  have c : (2 * (K : ℤ)).natAbs = 2 * K := by omega
  simp only [formula, Form.size, Poly.size, c]
  nlinarith

end MRCN.ETR
