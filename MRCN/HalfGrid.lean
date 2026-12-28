import MRCN.CurveOptimum
import MRCN.GridScores

/-! # Half the pseudolinear optimum on a polynomial grid

Appendix B notes that the convex drawing of the folding argument fits on a
grid of polynomial size. For a graph on N ≤ 2^L vertices, `half_grid` gives one
straight-line drawing with integer coordinates of at most 6 + 9L bits that has
at least half the weighted pseudolinear optimum. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk
open Finset Graph
variable {X I : Type} [Fintype X] [Fintype I]

/-- Positions 0, …, N-1 in the order of q. -/
def place (q : X → ℕ) (a : X) : ℕ := (univ.filter fun b => q b < q a).card

omit [Fintype I] in
theorem place_lt (q : X → ℕ) {a b : X} (h : q a < q b) : place q a < place q b := by
  refine card_lt_card ⟨fun c hc => ?_, fun s => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hc ⊢; exact hc.trans h
  · have := s (mem_filter.mpr ⟨mem_univ a, h⟩)
    exact absurd (mem_filter.mp this).2 (lt_irrefl _)

omit [Fintype I] in
theorem place_iff (q : X → ℕ) {a b : X} : place q a < place q b ↔ q a < q b := by
  refine ⟨fun h => ?_, place_lt q⟩
  by_contra n
  rcases (not_lt.mp n).lt_or_eq with l | e
  · exact absurd (h.trans (place_lt q l)) (lt_irrefl _)
  · unfold place at h; rw [e] at h; exact absurd h (lt_irrefl _)

omit [Fintype I] in
theorem place_inj {q : X → ℕ} (inj : Function.Injective q) : Function.Injective (place q) := by
  intro a b e
  by_contra n
  rcases lt_or_gt_of_ne (fun h => n (inj h) : q a ≠ q b) with h | h
  · exact absurd e (place_lt q h).ne
  · exact absurd e (place_lt q h).ne'

omit [Fintype I] in
theorem place_small (q : X → ℕ) (a : X) : place q a < Fintype.card X := by
  refine (card_lt_card ⟨filter_subset _ _, fun s => ?_⟩).trans_eq card_univ
  exact absurd (mem_filter.mp (s (mem_univ a))).2 (lt_irrefl _)

omit [Fintype X] in
/-- Convex drawings with the same boundary order have the same score. -/
theorem same_score (G : I → Pair X) (w : I → ℕ) {q r : X → ℕ} (ir : Function.Injective r)
    (same : ∀ a b, q a < q b ↔ r a < r b) {d y : X → Pt} (cd : Split.curve q d) (cy : Split.curve r y) :
    Weighted.score G w d = Weighted.score G w y := by
  have cd' : Split.curve r d := fun a b c u v => cd a b c ((same a b).mpr u) ((same b c).mpr v)
  rw [← Fold.total_weight, ← Fold.total_weight]
  unfold Fold.total
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have e : geom d (G i) (G j) ↔ geom y (G i) (G j) :=
    (crossRanks_iff cd' ir (G i).1 (G i).2 (G j).1 (G j).2).symm.trans (crossRanks_iff cy ir (G i).1 (G i).2 (G j).1 (G j).2)
  simp only [e]

/-- One drawing on a polynomial grid has at least half of every pseudolinear
crossing score, for any fixed graph and nonnegative integer weights. -/
theorem half_grid (G : I → Pair X) (w : I → ℕ) (L : ℕ) (pos : 1 ≤ Fintype.card X) (small : Fintype.card X ≤ 2^L) :
    ∃ y : X → Pt, Lattice.Generic y ∧ (∀ i, Lattice.Integral (y i)) ∧ Record.Grid y (6 + 9*L) ∧
      ∀ v ∈ curveScores G (fun i => (w i : ℝ)), v ≤ 2 * Weighted.score G w y := by
  let N := Fintype.card X
  have draw (r : X → ℕ) (lt : ∀ a, r a < N) : ∃ y : X → Pt, Lattice.Generic y ∧ (∀ i, Lattice.Integral (y i)) ∧
      Record.Grid y (6 + 9*L) ∧ Weighted.score G w (parabola r) ≤ Weighted.score G w y := by
    have hn : 1 ≤ N^2 := Nat.one_le_pow _ _ pos
    have hb : N^2 ≤ 2^(2*L) := by rw [Nat.mul_comm, pow_mul]; exact Nat.pow_le_pow_left small 2
    obtain ⟨y, g, int, grid, keep⟩ := Lattice.grid_scores (parabola r) (N^2) (2*L) L hn hb pos small
      (fun i => ⟨r i, (r i)^2, by simp [parabola]⟩) fun i => by
        have a : r i ≤ N^2 := (lt i).le.trans (Nat.le_self_pow (by decide) N)
        have b : (r i)^2 ≤ N^2 := Nat.pow_le_pow_left (lt i).le 2
        constructor
        · show |(r i : ℝ)| ≤ _
          rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast a
        · show |(r i : ℝ)^2| ≤ _
          rw [abs_of_nonneg (by positivity)]; exact_mod_cast b
    refine ⟨y, g, int, ?_, (keep I G w).2⟩
    rwa [show 6 + 9*L = 6 + 2*(2*L) + 5*L by ring]
  by_cases some : (curveScores G fun i => (w i : ℝ)).Nonempty
  · obtain ⟨v, ⟨a, ⟨D⟩, e⟩, best⟩ := curve_attained some
    obtain ⟨d, -, ⟨q, inj, c⟩, h⟩ := D.folding (fun i => (w i : ℝ)) fun i => Nat.cast_nonneg _
    obtain ⟨y, g, int, grid, keep⟩ := draw (place q) (place_small q)
    refine ⟨y, g, int, grid, fun u hu => (best hu).trans ?_⟩
    rw [Fold.total_weight, same_score G w (place_inj inj) (fun a b => (place_iff q).symm) c (parabolic _)] at h
    rw [← e]
    exact h.trans (mul_le_mul_of_nonneg_left keep (by norm_num))
  · obtain ⟨y, g, int, grid, -⟩ := draw (fun a => rank a) (fun a => rank_lt a)
    exact ⟨y, g, int, grid, fun v hv => absurd ⟨v, hv⟩ some⟩

end MRCN.Split.Pseudolinear.Disk
