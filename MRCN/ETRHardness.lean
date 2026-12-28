import MRCN.ETRPackage
import MRCN.SerialCost

/-!
# ∃ℝ-hardness packaging (Theorem 1.1, Corollary 5.4)

The source problem is stretchability of a raw wiring diagram, up to far
commutations (`Stretchable`). Its ∃ℝ-hardness (Simple Stretchability) is cited,
not proved. The reduction `red D top` sends a diagram to the encoded graph
`Serial.input D` with threshold `min ⌈target⌉ (C + 1)`, where `C` bounds every
crossing count. Capping keeps the threshold's bit length small without
changing the answer.

* `red_correct`: under the recovery hypothesis `Recovers D top`, which
  `Raw.recovers` proves for every diagram, `Stretchable D ↔ MRCN (red D top)`.
  `RecoversHardness` has the versions without the hypothesis.
* `red_size`: the instance size is at most an explicit polynomial `hardSize n`
  in `n` and `count n ≤ (n+1)^2` (`count_le`). The declared unit-step cost of
  building the graph is `Serial.inputSteps_le`. The cost of evaluating the
  threshold is not modeled.
* `mrcn_complete`: ∃ℝ membership (`mrcn_member`) with this conditional
  hardness map.
* Weighted (5.4): `unit_weights` shows that unit weights give back the
  unweighted problem, so `red` also reduces to the weighted problem
  (`wred_correct`).
-/

set_option autoImplicit false
noncomputable section
namespace MRCN.ETR
open Arrangement Arrangement.Sweep Arrangement.Sweep.Raw Arrangement.Serial Split.Encoded

variable {n : ℕ}

/-- Stretchable up to far commutations, the source predicate of Theorem 1.1. -/
def Stretchable (D : Diagram n) : Prop :=
  ∃ D' : Diagram n, D.initial = D'.initial ∧
    Relation.ReflTransGen FarSwap D.word D'.word ∧ Nonempty (Stretch D')

/-- A bound on every crossing count of the encoded graph. -/
def cap (D : Diagram n) : ℕ := Split.choose2 (input D).edges.length

/-- The capped threshold. -/
def redK (D : Diagram n) (top : Fin n → Bool) : ℕ :=
  min ⌈target (bip D top)⌉₊ (cap D + 1)

def red (D : Diagram n) (top : Fin n → Bool) : Input × ℕ := (input D, redK D top)

open scoped Classical in
theorem opt_le_choose {X I : Type} [Fintype I] (M : Split.Model X) (G : I → Split.Pair X) :
    Split.opt M G ≤ Split.choose2 (Fintype.card I) :=
  Nat.findGreatest_le _

theorem opt_le_cap (D : Diagram n) (h : Wf (input D)) :
    Split.opt Split.straight (graph (input D) h) ≤ cap D := by
  have := opt_le_choose Split.straight (graph (input D) h)
  rwa [Fintype.card_fin] at this

theorem red_correct [NeZero n] (D : Diagram n) (top : Fin n → Bool) (rec : Recovers D top) :
    Stretchable D ↔ MRCN (red D top) := by
  rw [Stretchable, reduction_input D top rec]
  have o := opt_le_cap D (wf_input D)
  constructor
  · intro t
    refine ⟨wf_input D, ?_⟩
    have : ⌈target (bip D top)⌉₊ ≤ Split.opt Split.straight (graph (input D) (wf_input D)) :=
      Nat.ceil_le.2 t
    exact_mod_cast (min_le_left _ _).trans this
  · rintro ⟨h, hk⟩
    have hk : redK D top ≤ Split.opt Split.straight (graph (input D) (wf_input D)) := by
      exact_mod_cast hk
    rcases min_le_iff.1 (show min ⌈target (bip D top)⌉₊ (cap D + 1) ≤ _ from hk) with a | b
    · exact Nat.ceil_le.1 a
    · omega

theorem count_le (n : ℕ) : count n ≤ (n + 1) ^ 2 := by
  unfold count
  have := Nat.choose_two_right n
  have : n * (n - 1) / 2 ≤ n * n := (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (by omega))
  nlinarith

theorem log_le_self' (x : ℕ) : Nat.log 2 x ≤ x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · exact (log_lt_of_lt Nat.lt_two_pow_self hx).le

/-- Vertex and edge counts of the encoded graph, as functions of `n`. -/
def vcount (n : ℕ) : ℕ := count n + 2 + n * 2 * (2 * (n * (count n + 2)) + 3)
def ecount (n : ℕ) : ℕ := n * (2 * (n * (count n + 2)) + 3) ^ 2 + (n * ((count n + 2) * 2) + 1)

/-- An explicit polynomial in `n` and `count n ≤ (n+1)^2`. -/
def hardSize (n : ℕ) : ℕ :=
  vcount n * (2 * vcount n + 2) + ecount n * (4 * vcount n + 3) + 2 + ecount n * ecount n + 1

theorem red_size (D : Diagram n) (top : Fin n → Bool) : isize (red D top) ≤ hardSize n := by
  have s := input_size D (vcount n) (Nat.lt_two_pow_self).le
  obtain ⟨-, he⟩ := input_counts D
  have k : redK D top ≤ cap D + 1 := min_le_right _ _
  have c : cap D ≤ ecount n * ecount n := by
    unfold cap Split.choose2
    rw [he]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have l := log_le_self' (redK D top)
  unfold isize red hardSize
  simp only [vcount, ecount] at s c ⊢
  omega

/-- Theorem 1.1, packaged: ∃ℝ membership, and a hardness map that is
correct under the recovery hypothesis, with polynomial size and declared
unit-step cost. -/
theorem mrcn_complete :
    ETRMember MRCN isize ∧
      ∀ (n : ℕ) [NeZero n] (D : Diagram n) (top : Fin n → Bool), Recovers D top →
        (Stretchable D ↔ MRCN (red D top)) ∧ isize (red D top) ≤ hardSize n ∧
          inputSteps D ≤ 2 * n * count n + vcount n + (n * (2 * (n * (count n + 2)) + 3) ^ 2 + 1) +
            n * (count n + 2) * (count n + n + 5) :=
  ⟨mrcn_member, fun _ _ D top rec =>
    ⟨red_correct D top rec, red_size D top, inputSteps_le D⟩⟩

/-! ## Weighted problem (Corollary 5.4) -/

/-- The weighted threshold problem: weights by edge position. -/
def WMRCN (a : Input × List ℕ × ℕ) : Prop :=
  ∃ h : Wf a.1, ∃ d : Vx a.1 → Pt,
    (a.2.2 : ℝ) ≤ wactual (graph a.1 h) (fun i => (a.2.1.getD i 0 : ℝ)) d

theorem unit_weights (g : Input) (K : ℕ) :
    WMRCN (g, List.replicate g.edges.length 1, K) ↔ MRCN (g, K) := by
  have w (h : Wf g) (d : Vx g → Pt) :
      wactual (graph g h) (fun i => (((List.replicate g.edges.length 1).getD i 0 : ℕ) : ℝ)) d =
        Graph.actual (graph g h) d := by
    unfold wactual Graph.actual
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [List.getD_eq_getElem?_getD, i.2, j.2]
  constructor
  · rintro ⟨h, d, hd⟩
    dsimp only at h d hd
    refine ⟨h, (opt_iff (graph g h) K).2 ?_⟩
    obtain ⟨d', gd, more⟩ := Graph.general (graph g h) d
    rw [← Graph.actual_eq, ← Graph.actual_eq] at more
    rw [w] at hd
    exact ⟨d', gd, hd.trans more⟩
  · rintro ⟨h, hk⟩
    dsimp only at h hk
    obtain ⟨d, _, hd⟩ := (opt_iff (graph g h) K).1 hk
    exact ⟨h, d, by dsimp only; rw [w]; exact hd⟩

/-- The same map, with unit weights, reduces to the weighted problem. -/
theorem wred_correct [NeZero n] (D : Diagram n) (top : Fin n → Bool) (rec : Recovers D top) :
    Stretchable D ↔
      WMRCN ((input D), List.replicate (input D).edges.length 1, redK D top) := by
  rw [unit_weights]
  exact red_correct D top rec

end MRCN.ETR
