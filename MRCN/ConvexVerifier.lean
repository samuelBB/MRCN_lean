import MRCN.SmallOrders
import MRCN.NPPackage

/-! # Certificates for the convex threshold

A certificate lists for each vertex a row of 2n bits, whose number of ones is
the position of that vertex in the cyclic order. The verifier counts the rows,
checks that the positions differ and counts the alternating edge pairs. Cost
is the number of tuple visits, as in `OrderVerifier.scan`. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Split.ConvexVerifier
open Finset OrderVerifier
variable {n m : ℕ}

/-- The counted row of vertex x. -/
def row (n : ℕ) (w : List Bool) (x : Fin n) : ℕ × ℕ := scan fun j : Fin (2*n) => w.getD (x.val*(2*n) + j.val) false

def pos (n : ℕ) (w : List Bool) (x : Fin n) : ℕ := (row n w x).1

def run (G : Fin m → Pair (Fin n)) (k : ℕ) (w : List Bool) : Bool × ℕ :=
  let r := pos n w
  let y := scan fun p : Fin n × Fin n => decide (p.1 ≠ p.2 ∧ r p.1 = r p.2)
  let z := scan fun p : Fin m × Fin m => crossRanks (r (G p.1).1) (r (G p.1).2) (r (G p.2).1) (r (G p.2).2)
  (decide (y.1 = 0 ∧ 2*k ≤ z.1), (∑ x, (row n w x).2) + y.2 + z.2)

theorem run_cost (G : Fin m → Pair (Fin n)) (k : ℕ) (w : List Bool) :
    (run G k w).2 = 3*n^2 + m^2 := by
  simp only [run, row, scan_spec, Fintype.card_prod, Fintype.card_fin, sum_const, card_univ, smul_eq_mul]
  ring

/-- Certificate of a position function. -/
def certificate (r : Fin n → ℕ) : List Bool :=
  List.ofFn fun p : Fin (n*(2*n)) => decide (p.val % (2*n) < if h : p.val / (2*n) < n then r ⟨_, h⟩ else 0)

theorem pos_certificate (r : Fin n → ℕ) (small : ∀ x, r x ≤ 2*n) : pos n (certificate r) = r := by
  funext x
  have get (j : Fin (2*n)) : (certificate r).getD (x.val*(2*n) + j.val) false = decide (j.val < r x) := by
    have lt : x.val*(2*n) + j.val < n*(2*n) := by
      calc _ < x.val*(2*n) + 2*n := by omega
        _ = (x.val+1)*(2*n) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ x.isLt
    have d : (x.val*(2*n) + j.val) / (2*n) = x.val := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have e : (x.val*(2*n) + j.val) % (2*n) = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    rw [certificate, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos lt]
    simp [d, e]
  unfold pos row
  rw [scan_spec]
  simp only [get, decide_eq_true_eq]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < r x then 1 else 0) (2*n), ← card_filter]
  have e : (range (2*n)).filter (fun j => j < r x) = range (r x) := by
    ext j
    simp only [mem_filter, mem_range]
    have := small x
    omega
  rw [e, card_range]

/-- The score of a convex drawing read from its order. -/
theorem score_ranks (G : Fin m → Pair (Fin n)) {r : Fin n → ℕ} {d : Fin n → Pt} (c : curve r d)
    (inj : Function.Injective r) :
    (scan fun p : Fin m × Fin m => crossRanks (r (G p.1).1) (r (G p.1).2) (r (G p.2).1) (r (G p.2).2)).1 =
      2 * score G (geom d) := by
  have law := geom_law d
  rw [score, twice _ (fun i j => law.symm _ _) (fun i h => (law.disjoint _ _ h).1 rfl), scan_spec, tally,
    ← sum_product']
  refine sum_congr rfl fun p _ => ?_
  have h := crossRanks_iff c inj (G p.1).1 (G p.1).2 (G p.2).1 (G p.2).2
  unfold tick
  by_cases q : geom d (G p.1) (G p.2)
  · rw [if_pos (h.mpr q), if_pos q]
  · rw [if_neg (fun a => q (h.mp a)), if_neg q]

/-- Any accepted certificate, of any length, gives a convex drawing. -/
theorem sound (G : Fin m → Pair (Fin n)) (k : ℕ) (w : List Bool) (ok : (run G k w).1 = true) :
    k ≤ opt convex G := by
  simp only [run, decide_eq_true_eq] at ok
  obtain ⟨a, b⟩ := ok
  have inj : Function.Injective (pos n w) := by
    intro x y e
    by_contra ne
    have := (none_iff _).mp a (x, y)
    simp [ne, e] at this
  obtain ⟨d, gen, c⟩ := Fold.realize_order (pos n w)
  rw [score_ranks G c inj] at b
  exact (Nat.le_of_mul_le_mul_left b (by decide)).trans (le_opt convex G ⟨d, ⟨gen, _, inj, c⟩, rfl⟩)

theorem correct (G : Fin m → Pair (Fin n)) (k : ℕ) :
    (∃ w : List Bool, w.length ≤ 2*n^2 ∧ (run G k w).1 = true) ↔ k ≤ opt convex G := by
  constructor
  · exact fun ⟨w, _, ok⟩ => sound G k w ok
  · intro le
    obtain ⟨R, adm, e⟩ := attained convex G
    obtain ⟨σ, s⟩ := orderScore_attains G R adm
    let r := extendOrder G σ
    have inj : Function.Injective r := extendOrder_inj G σ
    have small (x : Fin n) : r x ≤ 2*n := by
      have c : (endpoints G).card ≤ n := by simpa using card_le_univ (endpoints G)
      show extendOrder G σ x ≤ _
      unfold extendOrder
      split
      · have h := rank_lt (σ ⟨x, ‹_›⟩)
        rw [Fintype.card_coe] at h
        omega
      · have h := rank_lt x
        rw [Fintype.card_fin] at h
        omega
    refine ⟨certificate r, by simp [certificate]; exact le_of_eq (by ring), ?_⟩
    simp only [run, pos_certificate r small, decide_eq_true_eq]
    refine ⟨(none_iff _).mpr fun p => ?_, ?_⟩
    · simp only [decide_eq_false_iff_not, not_and]
      exact fun ne eq => ne (inj eq)
    · rw [score_ranks G (parabolic r) inj, score_extendOrder G σ, s, e]
      exact Nat.mul_le_mul_left 2 le

end MRCN.Split.ConvexVerifier

namespace MRCN.ETR
open Split

/-- The convex threshold. -/
def CMRCN (a : Inst) : Prop := a.2.2.2 ≤ opt convex a.2.2.1

/-- Convex threshold decision has polynomial certificates and a verifier with
polynomially many tuple visits. -/
theorem cmrcn_np : NPMember CMRCN asize := by
  refine ⟨fun a w => ConvexVerifier.run a.2.2.1 a.2.2.2 w, 4, 2, fun a => ?_, fun a w => ?_⟩
  · obtain ⟨n, m, G, k⟩ := a
    have hn : n^2 ≤ (asize ⟨n, m, G, k⟩ + 1)^2 := Nat.pow_le_pow_left (by simp [asize]; omega) 2
    constructor
    · intro h
      obtain ⟨w, l, ok⟩ := (ConvexVerifier.correct G k).mpr h
      exact ⟨w, by omega, ok⟩
    · exact fun ⟨w, _, ok⟩ => ConvexVerifier.sound G k w ok
  · obtain ⟨n, m, G, k⟩ := a
    dsimp only
    rw [ConvexVerifier.run_cost]
    have hn : n^2 ≤ (asize ⟨n, m, G, k⟩ + 1)^2 := Nat.pow_le_pow_left (by simp [asize]; omega) 2
    have hm : m^2 ≤ (asize ⟨n, m, G, k⟩ + 1)^2 := Nat.pow_le_pow_left (by simp [asize]; omega) 2
    omega
end MRCN.ETR
