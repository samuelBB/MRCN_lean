import MRCN.RecoversHardness
import MRCN.Upper

/-!
# Corollary 5.4 on the actual reduction

`uniform_gap` bounds the score of a single placement with a bad row. Here it is carried
to every drawing of the constructed graph (`Graph.count_gap`), to its straight optimum
(`Graph.opt_gap`), and to the instance `ETR.red D top` emitted for every raw wiring
diagram (`ETR.promise_gap`). With `R = n (count n + 2)` readers the gap is
`g = 2R² + 3R + 1`, as in the paper.

The threshold `U` is the explicit natural number `ETR.level n`, and the cap in `ETR.redK`
is never active (`ETR.redK_eq`). Thus the promise refers to the emitted threshold itself.

No recovery hypothesis is used (`Raw.recovers`). The ∃ℝ-hardness of the source problem
remains external, and the bit cost of the reduction is not modeled here.
-/

set_option autoImplicit false
noncomputable section
open Finset

namespace MRCN.Graph
variable {I V : Type} [Fintype I] [Fintype V] (W : I → Row V) (p m : V)

omit [Fintype V] in
/-- Every drawing, in general position or not, misses the target by the uniform gap
when the rows have no simultaneous realization. -/
theorem count_gap (valid : ∀ i, Valid (W i) p m)
    (hq : ∀ i, ((W i).k : ℝ) = 2 * readers W + 1) (hn : ¬∃ z, Realizes W z)
    (d : Vertex W → Pt) :
    count W p m d ≤ target W - (2 * readers W ^ 2 + 3 * readers W + 1) := by
  rw [unpack]
  exact uniform_gap _ _ p m valid hq fun h => hn ⟨_, h⟩

/-- The straight optimum of the constructed graph misses the target by the same gap. -/
theorem opt_gap (valid : ∀ i, Valid (W i) p m)
    (hq : ∀ i, ((W i).k : ℝ) = 2 * readers W + 1) (hn : ¬∃ z, Realizes W z) :
    (Split.opt Split.straight (ends W p m) : ℝ) ≤
      target W - (2 * readers W ^ 2 + 3 * readers W + 1) := by
  obtain ⟨y, -, eq, -⟩ := Split.straight_opt (ends W p m)
  rw [← eq]
  change properCount W p m y ≤ _
  rw [counted]
  exact count_gap W p m valid hq hn y

end MRCN.Graph

namespace MRCN.Arrangement.Sweep.Raw
open Relation

variable {n : ℕ}

theorem bip_valid (D : Diagram n) (top : Fin n → Bool) (i : Fin n) :
    Valid (rows (table (D.wiring top)) (upper n) i) (.inr true) (.inr false) := by
  simp [Valid, rows]

theorem bip_readers (D : Diagram n) (top : Fin n → Bool) :
    readers (rows (table (D.wiring top)) (upper n)) = (n : ℝ) * (count n + 2) := by
  simp [readers, rows, count]
  ring

theorem bip_width (D : Diagram n) (top : Fin n → Bool) (i : Fin n) :
    ((rows (table (D.wiring top)) (upper n) i).k : ℝ) =
      2 * readers (rows (table (D.wiring top)) (upper n)) + 1 := by
  simp [rows, width, readers, mul_add]

/-- If no far-commutation equivalent diagram is stretchable, the rows of the
bipolarized graph have no simultaneous realization. -/
theorem not_realizes [NeZero n] (D : Diagram n) (top : Fin n → Bool)
    (hn : ¬∃ D' : Diagram n, D.initial = D'.initial ∧
      ReflTransGen FarSwap D.word D'.word ∧ Nonempty (Stretch D')) :
    ¬∃ z, Realizes (rows (table (D.wiring top)) (upper n)) z := by
  intro h
  obtain ⟨F, hF⟩ := (poles (opposite (D.wiring top))).1 h
  exact hn (recovers D top ⟨F, ((complete (D.wiring top)).projective F).1 hF⟩)

/-- Corollary 5.4 for the bipolarized graph of a raw diagram, in both directions. -/
theorem promise_gap [NeZero n] (D : Diagram n) (top : Fin n → Bool) :
    let W := rows (table (D.wiring top)) (upper n)
    let G := Graph.ends W (.inr true) (.inr false)
    let R : ℝ := n * (count n + 2)
    ((∃ D' : Diagram n, D.initial = D'.initial ∧
        ReflTransGen FarSwap D.word D'.word ∧ Nonempty (Stretch D')) →
      target W ≤ (Split.opt Split.straight G : ℝ)) ∧
    ((¬∃ D' : Diagram n, D.initial = D'.initial ∧
        ReflTransGen FarSwap D.word D'.word ∧ Nonempty (Stretch D')) →
      (Split.opt Split.straight G : ℝ) ≤ target W - (2 * R ^ 2 + 3 * R + 1)) := by
  refine ⟨(reduction_iff' D top).1, fun hn => ?_⟩
  have := Graph.opt_gap _ _ _ (bip_valid D top) (bip_width D top) (not_realizes D top hn)
  rwa [bip_readers] at this

end MRCN.Arrangement.Sweep.Raw

namespace MRCN.ETR
open Arrangement Arrangement.Sweep Arrangement.Sweep.Raw Arrangement.Serial

variable {n : ℕ}

/-- The paper's gap g = 2R² + 3R + 1 with R = n (count n + 2) readers. -/
def gapSize (n : ℕ) : ℕ := 2 * (n * (count n + 2)) ^ 2 + 3 * (n * (count n + 2)) + 1

/-- The dense target for `n` rows, `R` readers and `q = 2R + 3`. -/
def levelOf (n R : ℕ) : ℕ :=
  n * (((2 * R + 3) * (R + 1)) ^ 2 + (2 * R + 3) ^ 2) + 2 * R * (2 * R + 3) * (2 * R + 2) +
    n.choose 2 * (2 * R + 3) ^ 4 + (n - 1) * R * (2 * R + 3) ^ 2

/-- The threshold of the reduction, a function of the number of wires only. -/
def level (n : ℕ) : ℕ := levelOf n (n * (count n + 2))

theorem target_level [NeZero n] (D : Diagram n) (top : Fin n → Bool) :
    target (bip D top) = level n := by
  have hk (i : Fin n) : q (bip D top i).k = 2 * ((n : ℝ) * (count n + 2)) + 3 := by
    have h := bip_width D top i
    rw [bip_readers] at h
    unfold q
    rw [h]
    ring
  rw [target_uniform _ _ hk, bip_readers]
  have hn : ((n - 1 : ℕ) : ℝ) = n - 1 := by
    rw [Nat.cast_sub (NeZero.one_le), Nat.cast_one]
  have hc : (n.choose 2 : ℝ) = n * (n - 1) / 2 := by
    have c : n.choose 2 * 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
    have c' : (n.choose 2 : ℝ) * 2 = n * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast c
    rw [hn] at c'
    linarith
  simp only [level, levelOf, Fintype.card_fin]
  push_cast [hn, hc]
  ring

/-- The target never exceeds the number of pairs of edges. -/
theorem levelOf_le (n R : ℕ) (hn : n ≠ 0) :
    levelOf n R ≤ Split.choose2 (n * (2 * R + 3) ^ 2 + (2 * R + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have c : (m + 1).choose 2 * 2 = (m + 1) * m := by
    rw [Nat.choose_two_right]
    exact Nat.div_mul_cancel (Nat.even_mul_pred_self (m + 1)).two_dvd
  have c4 : (m + 1).choose 2 * (2 * R + 3) ^ 4 * 2 = (m + 1) * m * (2 * R + 3) ^ 4 := by
    rw [mul_right_comm, c]
  unfold Split.choose2
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have e : ((m + 1) * (2 * R + 3) ^ 2 + (2 * R + 1)) * ((m + 1) * (2 * R + 3) ^ 2 + 2 * R) =
      levelOf (m + 1) R * 2 + (m * (2 * R + 3) ^ 2 * (2 * R ^ 2 + 10 * R + 6) +
        (2 * R + 3) * (4 * R ^ 3 + 18 * R ^ 2 + 34 * R + 18) + 2 * R * (2 * R + 3) ^ 2 +
        2 * R * (2 * R + 1)) := by
    simp only [levelOf, Nat.add_sub_cancel]
    linarith
  change _ ≤ ((m + 1) * (2 * R + 3) ^ 2 + (2 * R + 1)) * ((m + 1) * (2 * R + 3) ^ 2 + 2 * R)
  rw [e]
  exact Nat.le_add_right _ _

/-- The capped threshold in `red` is exactly the target. -/
theorem redK_eq [NeZero n] (D : Diagram n) (top : Fin n → Bool) : redK D top = level n := by
  have h := levelOf_le n (n * (count n + 2)) (NeZero.ne n)
  have e : n * (2 * (n * (count n + 2)) + 3) ^ 2 + (2 * (n * (count n + 2)) + 1) =
      (input D).edges.length := by
    rw [(input_counts D).2]
    ring
  rw [e] at h
  rw [redK, target_level, Nat.ceil_natCast]
  exact min_eq_left (h.trans (Nat.le_succ _))

/-- Corollary 5.4 on the emitted instance. A stretchable diagram reaches the threshold,
and otherwise every straight drawing misses it by at least `gapSize n`. -/
theorem promise_gap [NeZero n] (D : Diagram n) (top : Fin n → Bool) :
    (Stretchable D →
      (red D top).2 ≤ Split.opt Split.straight (graph (input D) (wf_input D))) ∧
    (¬Stretchable D →
      Split.opt Split.straight (graph (input D) (wf_input D)) + gapSize n ≤
        (red D top).2) := by
  obtain ⟨yes, no⟩ := Raw.promise_gap D top
  change (_ → redK D top ≤ _) ∧ (_ → _ ≤ redK D top)
  rw [opt_input D top, redK_eq]
  change (_ → target (bip D top) ≤ _) at yes
  change (_ → _ ≤ target (bip D top) - _) at no
  rw [target_level] at yes no
  refine ⟨fun h => by exact_mod_cast yes h, fun h => ?_⟩
  have g := no h
  have : ((Split.opt Split.straight (Graph.ends (bip D top) (.inr true) (.inr false)) +
      gapSize n : ℕ) : ℝ) ≤ level n := by
    push_cast [gapSize]
    linarith
  exact_mod_cast this

end MRCN.ETR
