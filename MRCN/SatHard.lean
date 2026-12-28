import MRCN.SatProgram

/-! # Theorem 1.3 from 3SAT

`exactMap` reduces 3SAT to the crossing threshold on connected cubic graphs
(d = 1) or on connected 2-degenerate graphs with two vertices of degree two
(d = 0), on every bit list, in each of the three models. `gapMap` is the
reduction for the approximation half. `scheme_decides_sat` states its use: an
approximate value of any of the three optima, with a fixed accuracy, tells
satisfiable formulas from formulas with a satisfiability gap. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace MRCN.Split.Sat
open Finset Costed Charge Charge.Bound StarOut DenseOut
open Chain Chain.Lists Band
open Chain.Lists (cutYes cutNo cubicCross GapReduction)

/-- Follow a map between promise problems by a gap reduction. -/
def PairReduction.andThen {Yes No Yes' No' Q : Bits → Prop} {f g : Charge.Map} (a : PairReduction Yes No Yes' No' f)
    (b : GapReduction Yes' No' Q g) : GapReduction Yes No Q (chain f g) where
  size := b.size.after a.size
  cost := a.cost + b.cost.after a.size
  yes x h := b.yes _ (a.yes x h)
  no x h := b.no _ (a.no x h)
  length_le x := (b.length_le _).trans (b.size.mono (a.length_le x))
  cost_le x := Nat.add_le_add (a.cost_le x) ((b.cost_le _).trans (b.cost.mono (a.length_le x)))

/-- `toCut` as a map between promise problems. -/
def toCutPair : PairReduction satYes (fun x => ¬satYes x) cutYes (fun x => ¬cutYes x) program where
  size := toCut.size
  cost := toCut.cost
  yes x h := (correct x).mp h
  no x h t := h ((correct x).mpr t)
  length_le := toCut.length_le
  cost_le := toCut.cost_le

/-- The NP-hardness half. The source is 3SAT. -/
def exactMap {d : ℕ} (hd : d ≤ 1) (κ : Kind) :
    GapReduction satYes (fun x => ¬satYes x) (cubicCross κ d) (chain program (Exact.program d)) :=
  toCutPair.andThen (Exact.reduction hd κ)

/-- The equivalence behind `exactMap`. -/
theorem exact_iff {d : ℕ} (hd : d ≤ 1) (κ : Kind) (x : Bits) :
    satYes x ↔ cubicCross κ d (chain program (Exact.program d) x).1 :=
  ⟨(exactMap hd κ).yes x, fun t => by_contra fun h => (exactMap hd κ).no x h t⟩

/-- The gap parameter for occurrence bound b and violated fraction 1/q. -/
abbrev gapScale (b q : ℕ) : ℕ := 288*b*q

theorem scale_pos {b q : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q) : 1 ≤ gapScale b q :=
  Nat.mul_pos (Nat.mul_pos (by decide) hb) hq

/-- The approximation half. The source is a 3SAT gap with bounded occurrences. -/
def gapMap {b q : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q) {d : ℕ} (hd : d ≤ 1) (κ : Kind) :
    GapReduction satYes (satNo b q) (cubicCross κ d) (chain program (Lists.program (gapScale b q) d)) :=
  (toCutGap b q).andThen (cubicMap (scale_pos hb hq) hd κ)

/-! ## Approximate values -/

section
variable {k n : ℕ} {es : List (ℕ × ℕ)}

/-- The abstract reduction separates approximate values. -/
theorem state_ratio (g : Plain n es) (cub : ∀ v, degree (table n es g.1) v = 3) (pos : 0 < es.length)
    (hk : 1 ≤ k) (hm : 40*k ≤ wide k es) {u v : ℕ} (gap : k*v + es.length ≤ k*u) {d : ℕ} (hd : d ≤ 1) (κ : Kind) (z : ℝ) :
    let A := state g.1 pos hk
    let B := threshold k (wide k es) A.size (40*k*v)
    ratio k * κ.best (A.target hk hm d) ≤ z → z ≤ κ.best (A.target hk hm d) →
      (u ≤ mc (table n es g.1) → (B:ℝ) < z) ∧ (mc (table n es g.1) ≤ v → z ≤ B) := by
  have cardI : Fintype.card (Fin (40*k) × Fin es.length) = wide k es := by simp [wide]
  have gap' := padded_gap (I := Fin es.length) (40*k) (by simpa using gap)
  generalize wide k es = m at cardI hm ⊢
  subst cardI
  obtain ⟨-, -, r⟩ := reductionOn (Lists.src (k := k) g.1) (fst0 pos hk) (ord k es)
    (order_mem fun _ => List.mem_finRange _) (by rw [order_length]; simp) (copies_simple _ _ (table_simple g))
    (fun a => (copies_degree _ _ a).trans (cub a.2)) hk hm gap'
  intro A B lo hi
  obtain ⟨-, -, rep⟩ := (r d hd).2 (κ.model _)
  obtain ⟨yes, no⟩ := rep z lo hi
  rw [copies_mc] at yes no
  exact ⟨fun h => yes (Nat.mul_le_mul_left _ h), fun h => no (Nat.mul_le_mul_left _ h)⟩

/-- The threshold of the list construction separates approximate values too. -/
theorem list_ratio (g : Plain n es) (cub : ∀ v, degree (table n es g.1) v = 3) (pos : 0 < es.length)
    (hk : 1 ≤ k) (c : ℕ) {d : ℕ} (hd : d ≤ 1) (h : Plain (Lists.outN k n es) (outEdges k n es d)) (κ : Kind) (z : ℝ)
    (lo : ratio k * κ.best (table _ _ h.1) ≤ z) (hi : z ≤ κ.best (table _ _ h.1)) :
    (c ≤ mc (table n es g.1) → (outCut k n es c : ℝ) - 1 < z) ∧
    (k * mc (table n es g.1) + es.length ≤ k*c → z ≤ (outCut k n es c : ℝ) - 1) := by
  have hm : 40*k ≤ wide k es := Nat.le_mul_of_pos_right _ pos
  obtain ⟨lt, ⟨M⟩⟩ := out_numbering g.1 pos hk d hm
  obtain ⟨T⟩ := state_tracks g.1 pos hk
  have sz : (state g.1 pos hk).size = (net k n es).es.length := by
    rw [T.edges, List.length_map, (state g.1 pos hk).length]; rfl
  rw [← best_eq M κ] at lo hi
  have rp : 0 ≤ ratio k := by
    have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    have : 1 / (49 * (k:ℝ) * k) ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
    unfold ratio; linarith
  by_cases small : k*c < es.length
  · refine ⟨fun _ => ?_, fun h => by omega⟩
    have z0 : 0 ≤ z := le_trans (mul_nonneg rp (Nat.cast_nonneg _)) lo
    rw [outCut, if_pos small]
    simp only [Nat.cast_zero]
    linarith
  have r := state_ratio g cub pos hk hm (lowCut_spec (not_lt.mp small)) hd κ z lo hi
  rw [sz] at r
  have e : (outCut k n es c : ℝ) - 1 = (threshold k (wide k es) (net k n es).es.length (40*k*lowCut k es c) : ℕ) := by
    rw [outCut, if_neg small]; push_cast; ring
  rw [e]
  refine ⟨r.1, fun h => r.2 ?_⟩
  unfold lowCut
  rw [Nat.le_div_iff_mul_le hk, Nat.mul_comm]
  omega
end

/-- The approximation half of Theorem 1.3, on bit lists. For fixed b and q the
output is a graph of the stated class with a threshold K. Any value within the
factor 1 - 1/(49k²) below the convex, straight or pseudolinear optimum tells the
two sides of the 3SAT gap apart. So an approximation scheme for one of these
optima on this class would decide the gap problem in polynomial time. -/
theorem scheme_decides_sat {b q : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q) {d : ℕ} (hd : d ≤ 1) (x : Bits)
    (hx : satYes x ∨ satNo b q x) : ∃ N K es, ∃ h : Plain N es,
    (chain program (Lists.program (gapScale b q) d) x).1 = graphBits N K es ∧
    (d = 1 → ConnectedCubic (table N es h.1)) ∧ (d = 0 → TwoShort (table N es h.1)) ∧
    ∀ (κ : Kind) (z : ℝ), ratio (gapScale b q) * κ.best (table N es h.1) ≤ z → z ≤ κ.best (table N es h.1) →
      (satYes x ↔ (K:ℝ) - 1 < z) := by
  have hk := scale_pos hb hq
  obtain ⟨ks, rfl, pr⟩ : ∃ ks, x = Incidence.Wiring.encodeFields ks ∧ Proper ks := by
    rcases hx with ⟨ks, e, p, -⟩ | ⟨ks, e, p, -⟩ <;> exact ⟨ks, e, p⟩
  have g := edges_plain ks
  have cub := edges_cubic ks
  have len := edges_length ks
  have pos : 0 < (edges ks).length := by rw [len]; exact Nat.mul_pos (by decide) (size_pos pr)
  obtain ⟨p, l, -, t, -⟩ := cubic_list g cub pos hk (92*size ks) d hd
  refine ⟨_, outCut (gapScale b q) (64*size ks) (edges ks) (92*size ks), _, p, ?_, fun e => ⟨table_simple p, l, t e⟩, fun e => ?_, fun κ z lo hi => ?_⟩
  · show (Lists.program (gapScale b q) d (program _).1).1 = _
    rw [program_proper pr, program_fine hk (k := gapScale b q) (d := d) (a := (64*size ks, 92*size ks, edges ks))
      ⟨g, pos, cubic_small g cub, by dsimp only; omega⟩]
  · subst e
    exact short_list g cub pos hk p
  · have r := list_ratio g cub pos hk (92*size ks) hd p κ z lo hi
    constructor
    · intro y
      have c := (correct _).mp y
      rw [program_proper pr] at c
      obtain ⟨n, c, es, h, -, -, e, le⟩ := c
      obtain ⟨rfl, rfl, rfl⟩ := graphBits_injective e
      exact r.1 le
    · intro lt
      refine hx.resolve_right fun f => ?_
      have c := gap_correct f
      rw [program_proper pr] at c
      obtain ⟨n, c, es, h, -, -, e, le⟩ := c
      obtain ⟨rfl, rfl, rfl⟩ := graphBits_injective e
      exact absurd (r.2 le) (not_le.mpr lt)

end MRCN.Split.Sat
