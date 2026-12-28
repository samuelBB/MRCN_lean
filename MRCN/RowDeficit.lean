import MRCN.Compact

/-! # Proposition C.1 with its stated residual

The noncore edges have total weight T = 4γ + 3n, so their mutual crossings
weigh at most T(T-1)/2. `row_deficit` is the statement of the paper: from any
drawing one reads rows on actual edge supports, and each row that fails costs
its full core weight. `compact_sharp` decides realizability with core weights
T(T-1)/2 + 1. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Weighted
open Finset
open scoped Classical

private theorem two_choose (n : ℕ) : 2 * n.choose 2 + n = n^2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right]; linarith [show (n+1)^2 = n^2 + 2*n + 1 by ring]

/-- Mutual crossings weigh at most the number of pairs of weight units. -/
theorem pairs_le {E : Type} [Fintype E] (w : E → ℕ) (e : E → Edge) :
    sumScore w e ≤ ((∑ i, w i).choose 2 : ℕ) := by
  have self (i : E) : hit (e i) (e i) = 0 := by simp [hit, cr, mark, Cross]
  have term (i j : E) : (w i : ℝ)*w j*hit (e i) (e j) ≤ w i*w j - if i = j then (w i : ℝ) else 0 := by
    by_cases h : i = j
    · subst h
      have sq : (w i : ℝ) ≤ w i*w i := by exact_mod_cast Nat.le_mul_self (w i)
      rw [self, if_pos rfl, mul_zero]; linarith
    · rw [if_neg h, sub_zero]
      exact mul_le_of_le_one_right (by positivity) (mark_le _)
  have s := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => term i j
  have total : ∑ i, ∑ j, ((w i : ℝ)*w j - if i = j then (w i : ℝ) else 0) = (∑ i, (w i : ℝ))^2 - ∑ i, (w i : ℝ) := by
    simp only [sum_sub_distrib, sum_ite_eq, mem_univ, if_true, pow_two, sum_mul, mul_sum]
    rw [sum_comm]
  rw [total] at s
  have c : (2:ℝ) * ((∑ i, w i).choose 2 : ℕ) + ∑ i, (w i : ℝ) = (∑ i, (w i : ℝ))^2 := by
    exact_mod_cast two_choose (∑ i, w i)
  unfold sumScore
  linarith

variable {I V : Type} [Fintype I] (W : I → Row V) (w : I → ℕ) (d : Node I V → Pt)

/-- The number of prescribed signs. -/
abbrev signs : ℕ := ∑ i, (W i).R.card
/-- The residual B = (4γ + 3n choose 2). -/
def residual : ℕ := (4*signs W + 3*Fintype.card I).choose 2

theorem light_total : ∑ e, rate W e = 4*signs W + 3*Fintype.card I := by
  have h := light_mass W
  unfold mass readers at h
  exact_mod_cast h

theorem deficit_sharp :
    score (graph W) (weights W w) d + (∑ i, charge W w d i) ≤ reference W w + residual W := by
  have u := sum_le_sum (s := univ) fun i _ => row_budget W w d i
  rw [sum_add_distrib] at u
  have p := pairs_le (rate W) (Graph.draw (aux W) d)
  rw [light_total] at p
  rw [accounts, reference]
  unfold residual
  linarith only [u, cores_le w (Graph.draw hubs d), p]

/-- Proposition C.1. The graph has p + 4n vertices and 4n + 2γ edges. A
realizable specification has a drawing of score at least U. From any drawing
one reads rows on the supports of core edges, with the original witness
vertices. All signs hold outside a set F of rows, and the score is at most
U + B minus the core weights of F. -/
theorem row_deficit [Fintype V] (hw : ∀ i, 0 < w i) :
    Graph.Simple (graph W) ∧ (∀ e, 0 < weights W w e) ∧
    Fintype.card (Node I V) = Fintype.card V + 4*Fintype.card I ∧
    Fintype.card (Label W) = 4*Fintype.card I + 2*signs W ∧
    (Feasible W → ∃ d, Graph.gp d ∧ reference W w ≤ score (graph W) (weights W w) d) ∧
    ∀ d, ∃ F : Finset I, (∀ i, i ∉ F → Source.Genuine (support d i) ∧ Realized (W i) (z d) (support d i)) ∧
      score (graph W) (weights W w) d ≤ reference W w + residual W - ∑ i ∈ F, (w i : ℝ) := by
  refine ⟨simple W, positive W w hw, by rw [vertices, Nat.mul_comm], edges W, completeness W w, fun d => ?_⟩
  refine ⟨univ.filter fun i => ¬seen W d i, fun i h => exact_read W d ?_, ?_⟩
  · by_contra n; exact h (mem_filter.mpr ⟨mem_univ _, n⟩)
  · have s := deficit_sharp W w d
    have e : ∑ i, charge W w d i = ∑ i ∈ univ.filter (fun i => ¬seen W d i), (w i : ℝ) := by
      rw [sum_filter]
      exact sum_congr rfl fun i _ => by unfold charge; by_cases h : seen W d i <;> simp [h]
    linarith

/-- With all core weights B + 1, or larger, the score U decides realizability. -/
theorem compact_sharp [Fintype V] (big : ∀ i, residual W < w i) :
    Feasible W ↔ ∃ d, Graph.gp d ∧ reference W w ≤ score (graph W) (weights W w) d := by
  refine ⟨completeness W w, fun ⟨d, _, s⟩ => ⟨z d, support d, fun i => exact_read W d ?_⟩⟩
  by_contra e
  have q := summand _ (charge_nn W w d) (mem_univ i)
  have f : charge W w d i = (w i : ℝ) := if_neg e
  have b : (residual W : ℝ) < w i := by exact_mod_cast big i
  linarith only [q, s, f, b, deficit_sharp W w d]

end MRCN.Weighted
