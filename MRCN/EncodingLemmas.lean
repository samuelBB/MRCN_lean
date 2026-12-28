import MRCN.DenseVariants
import MRCN.StraightCuts

/-! # Lemmas 4.2, 4.6 and 4.8 and Corollary 4.9 in the paper's form
Three absolute core bounds with a convex drawing that attains the first (4.2),
the halfplane deficit with an arbitrary choice for vertices on the line (4.6),
and the defect budget and candidate gap for every bound on the crossings of
the readers and the pole edge (4.8 and 4.9). -/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace MRCN.Encoding
variable {V : Type}

/-! ## 4.2 -/

section
variable (T : Row V) (z : V → Pt)

/-- One edge, such as the edge between the poles, crosses at most all core edges. -/
theorem pole_bound (a b : Pt) : ∑ i, ∑ j, cr (T.A i) (T.B j) a b ≤ q T.k ^ 2 := by
  have h := core_le T a b
  unfold core at h
  simpa only [cr_swap a b] using h

/-- The readers of a row cross its own core at most 2Rq(q-1) times. -/
theorem reader_bound : ∑ i, ∑ j, ∑ v ∈ T.R, legs T z (T.A i) (T.B j) v ≤
    2 * T.R.card * q T.k * (q T.k - 1) := by
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun v _ => eligible T z i j v).trans_eq ?_
  rw [show (∑ i, ∑ j, ∑ v ∈ T.R, allowance T i j v) = (∑ v ∈ T.R, ∑ i, ∑ j, allowance T i j v) by
    rw [sum_comm (s := T.R)]
    exact sum_congr rfl fun _ _ => sum_comm]
  simp [allowance, sum_sub_distrib, sum_add_distrib, q]
  ring

/-- If every four-cycle of the core has a crossing, the core attains its bound. -/
theorem within_exact (h : ∀ i u j v, u ≠ i → v ≠ j →
    cr (T.A i) (T.B j) (T.A u) (T.B v) + cr (T.A i) (T.B v) (T.A u) (T.B j) = 1) :
    within T = withinMax T := by
  let f := fun i u j v => cr (T.A i) (T.B j) (T.A u) (T.B v)
  let k := fun (i u : Ix T.k) => 1 - (if u = i then (1:ℝ) else 0)
  have hh (i u j v : Ix T.k) : f i u j v + f i u v j = k i u * k j v := by
    by_cases e : u = i
    · subst u; simp [f,k,cr,mark,Cross]
    by_cases d : v = j
    · subst v; simp [f,k,cr,mark,Cross]
    simpa [f,k,e,d] using h i u j v e d
  have hr := sum_congr (s₁:=univ) rfl fun i _ => sum_congr (s₁:=univ) rfl fun u _ =>
      sum_congr (s₁:=univ) rfl fun j _ => sum_congr (s₁:=univ) rfl fun v _ => hh i u j v
  simp only [sum_add_distrib] at hr
  have hc (i u : Ix T.k) : (∑ j, ∑ v, f i u v j) = (∑ j, ∑ v, f i u j v) := sum_comm
  simp only [hc] at hr
  have hq : (∑ i, ∑ u, ∑ j, ∑ v, k i u * k j v) = (q T.k*(q T.k-1))^2 := by
    simp [k,← mul_sum,← sum_mul,sum_sub_distrib,q]; ring
  rw [hq] at hr
  change (∑ i, ∑ u, ∑ j, ∑ v, f i u j v)/2 = (q T.k * (q T.k - 1)/2)^2
  linarith only [hr]
end

/-- The order of the two clusters on a convex curve: first A, then B. -/
def rank (k : ℕ) : Ix k ⊕ Ix k → ℕ
  | .inl i => Fintype.equivFin (Ix k) i
  | .inr j => Fintype.card (Ix k) + Fintype.equivFin (Ix k) j

theorem rank_inj (k : ℕ) : Function.Injective (rank k) := by
  rintro (i | i) (j | j) h
  · exact congrArg _ ((Fintype.equivFin (Ix k)).injective (Fin.ext h))
  · have := (Fintype.equivFin (Ix k) i).isLt
    change (Fintype.equivFin (Ix k) i : ℕ) = Fintype.card (Ix k) + _ at h
    omega
  · have := (Fintype.equivFin (Ix k) j).isLt
    change Fintype.card (Ix k) + _ = (Fintype.equivFin (Ix k) j : ℕ) at h
    omega
  · change Fintype.card (Ix k) + _ = Fintype.card (Ix k) + _ at h
    exact congrArg _ ((Fintype.equivFin (Ix k)).injective (Fin.ext (Nat.add_left_cancel h)))

/-- A row drawn with its two clusters on given points. -/
def drawn (k : ℕ) (d : Ix k ⊕ Ix k → Pt) : Row V := ⟨k, fun i => d (.inl i), fun j => d (.inr j), ∅, fun _ => true⟩

/-- 4.2: the bound on the internal crossings is attained by a drawing in
strictly convex position in which each cluster is contiguous. -/
theorem convex_attains (k : ℕ) : ∃ (r : Ix k ⊕ Ix k → ℕ) (d : Ix k ⊕ Ix k → Pt), Function.Injective r ∧
    Split.curve r d ∧ (∀ i j, r (.inl i) < r (.inr j)) ∧
    within (drawn (V := V) k d) = withinMax (drawn (V := V) k d) := by
  have g := Split.parabolic (rank k)
  have ab (i j : Ix k) : rank k (.inl i) < rank k (.inr j) := by
    have := (Fintype.equivFin (Ix k) i).isLt
    change (Fintype.equivFin (Ix k) i : ℕ) < Fintype.card (Ix k) + _
    omega
  refine ⟨rank k, Split.parabola (rank k), rank_inj k, g, ab, within_exact _ fun i u j v ui vj => ?_⟩
  have most := squareBound (Split.parabola (rank k) (.inl i)) (Split.parabola (rank k) (.inr j))
    (Split.parabola (rank k) (.inl u)) (Split.parabola (rank k) (.inr v))
  refine le_antisymm most ?_
  have nu : rank k (.inl i) ≠ rank k (.inl u) := fun e => ui (Sum.inl_injective (rank_inj k e)).symm
  have nv : rank k (.inr j) ≠ rank k (.inr v) := fun e => vj (Sum.inr_injective (rank_inj k e)).symm
  have one {a b c e : Pt} (h : Cross a b c e) : cr a b c e = 1 := by simp [cr, mark, h]
  have pos (a b c e : Pt) : 0 ≤ cr a b c e := mark_nn _
  rcases lt_or_gt_of_ne nu with a | a <;> rcases lt_or_gt_of_ne nv with b | b
  · exact (one (Split.curve_cross g a (ab u j) b)).ge.trans (le_add_of_nonneg_right (pos _ _ _ _))
  · exact (one (Split.curve_cross g a (ab u v) b)).ge.trans (le_add_of_nonneg_left (pos _ _ _ _))
  · refine le_trans ?_ (le_add_of_nonneg_left (pos _ _ _ _))
    rw [cr_swap]
    exact (one (Split.curve_cross g a (ab i j) b)).ge
  · refine le_trans ?_ (le_add_of_nonneg_right (pos _ _ _ _))
    rw [cr_swap]
    exact (one (Split.curve_cross g a (ab i v) b)).ge

/-- 4.2 in one statement. -/
theorem core_bounds (T : Row V) (z : V → Pt) (p m : V) :
    within T ≤ (q T.k * (q T.k - 1) / 2) ^ 2 ∧
    ∑ i, ∑ j, cr (T.A i) (T.B j) (z p) (z m) ≤ q T.k ^ 2 ∧
    ∑ i, ∑ j, ∑ v ∈ T.R, legs T z (T.A i) (T.B j) v ≤ 2 * T.R.card * q T.k * (q T.k - 1) :=
  ⟨internal_bound T, pole_bound T _ _, reader_bound T z⟩

/-! ## 4.6 -/

/-- A choice of side for a point. Points on the line may go to either side. -/
def Fair (a b : Pt) (x : Pt) (s : Bool) : Prop :=
  (0 < det a b x → s = true) ∧ (det a b x < 0 → s = false)

/-- The number of vertices of a cluster that are not on side o. -/
def misplaced {k : ℕ} (s : Ix k → Bool) (o : Bool) : ℝ := ∑ i, if s i = o then 0 else 1

theorem misplaced_not {k : ℕ} (s : Ix k → Bool) (o : Bool) : misplaced s o + misplaced s (!o) = q k := by
  unfold misplaced
  rw [← sum_add_distrib, ← sizeIx, ← nsmul_one, ← card_univ, ← sum_const]
  refine sum_congr rfl fun i _ => ?_
  cases s i <;> cases o <;> simp

theorem misplaced_nonneg {k : ℕ} (s : Ix k → Bool) (o : Bool) : 0 ≤ misplaced s o :=
  sum_nonneg fun i _ => by split <;> norm_num

section
variable {T : Row V} {a b : Pt} {s t : Ix T.k → Bool}

/-- 4.6 for either orientation: A is meant to be on side o and B on the other side. -/
theorem halfplane_any (hs : ∀ i, Fair a b (T.A i) (s i)) (ht : ∀ j, Fair a b (T.B j) (t j)) (o : Bool) :
    q T.k * (misplaced s o + misplaced t (!o)) - 2 * misplaced s o * misplaced t (!o) ≤
      q T.k ^ 2 - core T a b := by
  let u := fun i => if s i = o then (0:ℝ) else 1
  let w := fun j => if t j = !o then (0:ℝ) else 1
  have h (i j) : cr a b (T.A i) (T.B j) ≤ u i * w j + (1 - u i) * (1 - w j) := by
    by_cases c : Cross a b (T.A i) (T.B j)
    · have e : cr a b (T.A i) (T.B j) = 1 := by simp [cr, mark, c]
      rw [e]
      rcases diffSide c.1 with ⟨x, y⟩ | ⟨x, y⟩
      · simp only [u, w, (hs i).1 x, (ht j).2 y]; cases o <;> simp
      · simp only [u, w, (hs i).2 x, (ht j).1 y]; cases o <;> simp
    · have e : cr a b (T.A i) (T.B j) = 0 := by simp [cr, mark, c]
      rw [e]
      simp only [u, w]
      split <;> split <;> norm_num
  have e := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => h i j
  have k1 : ∑ i, (1 - u i) = q T.k - misplaced s o := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_one, sizeIx]; rfl
  have k2 : ∑ j, (1 - w j) = q T.k - misplaced t (!o) := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_one, sizeIx]; rfl
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at e
  rw [k1, k2] at e
  change core T a b ≤ misplaced s o * misplaced t (!o) + _ at e
  linarith

/-- 4.6. Some orientation has at most q misplaced vertices, and every such
orientation satisfies both inequalities. -/
theorem halfplane_deficit (hs : ∀ i, Fair a b (T.A i) (s i)) (ht : ∀ j, Fair a b (T.B j) (t j)) :
    (∃ o, misplaced s o + misplaced t (!o) ≤ q T.k) ∧
    ∀ o, misplaced s o + misplaced t (!o) ≤ q T.k →
      q T.k * (misplaced s o + misplaced t (!o)) - 2 * misplaced s o * misplaced t (!o) ≤
        q T.k ^ 2 - core T a b ∧
      q T.k / 2 * (misplaced s o + misplaced t (!o)) ≤
        q T.k * (misplaced s o + misplaced t (!o)) - 2 * misplaced s o * misplaced t (!o) := by
  constructor
  · have e := misplaced_not s true
    have f := misplaced_not t true
    by_contra! h
    have h1 := h true
    have h2 := h false
    simp only [Bool.not_true, Bool.not_false] at e f h1 h2
    linarith
  · intro o h
    refine ⟨halfplane_any hs ht o, ?_⟩
    have x := misplaced_nonneg s o
    have y := misplaced_nonneg t (!o)
    nlinarith [mul_le_mul_of_nonneg_right h (add_nonneg x y), sq_nonneg (misplaced s o - misplaced t (!o))]
end

/-! ## 4.8 and 4.9 -/

variable {I : Type} [Fintype I] (T : I → Row V) (z : V → Pt) (p m : V)

/-- 4.8 for any bound B on the crossings among the readers and the pole edge.
A bad row i has no fully designated candidate, and k_i = q_i - 2. -/
theorem bad_budget (hf : Fits T) {B L : ℝ} (hB : residual T z p m ≤ B)
    (hu : target T - L ≤ score T z p m) :
    ∑ i ∈ univ.filter (fun i => ¬Good (T i) z p m), ((T i).k : ℝ) ^ 2 ≤ B + L := by
  have e : ∑ i ∈ univ.filter (fun i => ¬Good (T i) z p m), ((T i).k : ℝ) ^ 2 =
      ∑ i, penalty (T i) z p m := by
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    unfold penalty
    by_cases g : Good (T i) z p m <;> simp [g]
  rw [e]
  unfold score at hu
  linarith only [hu, hB, defect T z p m hf]

theorem score_upper (hf : Fits T) {B : ℝ} (hB : residual T z p m ≤ B) :
    score T z p m ≤ target T + B := by
  have h := defect T z p m hf
  have n := sum_nonneg (s := univ) fun i _ => penalty_nn (T i) z p m
  unfold score
  linarith only [h, n, hB]

omit [Fintype I] in
/-- The default bound is the number of pairs of residual edges. -/
theorem budget_choose [Fintype I] : budget (readers T) = ((2 * ∑ i, (T i).R.card + 1).choose 2 : ℕ) := by
  have e (n : ℕ) : (((2 * n + 1).choose 2 : ℕ) : ℝ) = (2 * n + 1) * n := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, show (2 * n + 1) * (2 * n) = 2 * ((2 * n + 1) * n) by ring,
      Nat.mul_div_cancel_left _ (by decide)]
    push_cast; ring
  rw [e]
  unfold budget readers
  push_cast; ring

/-- 4.9 for uniform size q = K + 2 and any bound B on the residual crossings. -/
theorem candidate_gap (valid : ∀ i, Valid (T i) p m) {K : ℕ} (size : ∀ i, (T i).k = K)
    (first : ∀ i j, i ≠ j → 2 * (((T i).R.card : ℝ) + (T j).R.card) ≤ q K) {B : ℝ}
    (hB : residual T z p m ≤ B) :
    ((∃ i, ¬Good (T i) z p m) → score T z p m ≤ target T + B - (q K - 2) ^ 2) ∧
    (B < (q K - 2) ^ 2 → target T ≤ score T z p m → (∀ i, Good (T i) z p m) ∧ Realizes T z) := by
  have hf : Fits T := fits_of_uniform T (q K) (fun i => by rw [size i]) first
  have low : (∃ i, ¬Good (T i) z p m) → score T z p m ≤ target T + B - (q K - 2) ^ 2 := by
    rintro ⟨i, bad⟩
    have b := bad_row T z p m hf i bad
    rw [size i] at b
    unfold score q
    linarith only [b, hB]
  refine ⟨low, fun small reach => ?_⟩
  have all : ∀ i, Good (T i) z p m := by
    by_contra! h
    linarith only [low h, small, reach]
  exact ⟨all, extract T z p m valid all⟩

/-- 4.9, last sentence: q = 2R+3 satisfies both conditions with the default bound. -/
theorem default_size {K : ℕ} (hK : (K : ℝ) = 2 * readers T + 1) :
    (∀ i j, i ≠ j → 2 * (((T i).R.card : ℝ) + (T j).R.card) ≤ q K) ∧
      residual T z p m ≤ budget (readers T) ∧ budget (readers T) < (q K - 2) ^ 2 := by
  have r := readers_nn T
  refine ⟨fun i j ne => ?_, residual_cap T z p m, ?_⟩
  · have hp : ((T i).R.card:ℝ) + (T j).R.card ≤ readers T := by
      have e := sum_le_sum_of_subset_of_nonneg (f := fun a => ((T a).R.card:ℝ))
        (subset_univ ({i,j} : Finset I)) (fun _ _ _ => Nat.cast_nonneg _)
      rw [sum_pair ne] at e
      exact e
    unfold q; linarith
  · unfold q budget
    rw [hK]
    nlinarith
end MRCN.Encoding
