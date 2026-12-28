import MRCN.PlanarConvex

/-!
# The convex drawing of the planar reduction: the summed count (Theorem 3.7)

The graph has these edges:
- `nA` paths of the `y`-fan, ranked, path `m` in bundle `blkA m` (`0` = dummy);
- `nB` paths of the `x`-fan, path `m` at symbol block `blkB m` (`r` = dummy, last);
- one source edge per position `i < L`, from `a (i+1)` to symbol `w i < r`.

Every path has a center leg and a terminal leg. `convex_total` gives the number
of ordered crossing pairs in the convex drawing of `PlanarConvex`, that is,
twice the crossing number of the drawing:

    2·GA + TTA + 2·GB + TTB + 8·nA·nB + 2L·nA + 2L·nB + 2·PA + 2·PB + 2·AG

The terms are:
- `GA`, `GB`: center–terminal pairs within one fan;
- `TTA`, `TTB`: terminal pairs in different bundles, counted as ordered pairs;
- `PA`, `PB`: crossings of source edges with terminal legs;
- `AG`: agreeing source pairs, as in `McGarvey.agree`.

The bundle functions only need to be monotone. The paper's multipliers are
one instance.
-/

set_option autoImplicit false
noncomputable section
namespace MRCN.Planar
open Finset
open scoped Classical

variable (r : ℕ) {nA nB L : ℕ} (blkA : Fin nA → ℕ) (blkB : Fin nB → ℕ) (w : Fin L → ℕ)

abbrev Edge (nA nB L : ℕ) := Fin nA ⊕ Fin nA ⊕ Fin nB ⊕ Fin nB ⊕ Fin L

def ends : Edge nA nB L → V × V
  | .inl m => (.D m, .y)
  | .inr (.inl m) => (.D m, .a (blkA m))
  | .inr (.inr (.inl m)) => (.E m, .x)
  | .inr (.inr (.inr (.inl m))) => (.E m, .b (blkB m))
  | .inr (.inr (.inr (.inr i))) => (.a (i.val + 1), .b (w i))

def cr (e f : Edge nA nB L) : ℕ :=
  if Cross r (ends blkA blkB w e) (ends blkA blkB w f) then 1 else 0

def GA : ℕ := ∑ m : Fin nA, ∑ m' : Fin nA,
  if (m.val ≠ m'.val ∧ (m.val < m'.val ↔ blkA m' ≠ 0)) then 1 else 0
def TTA : ℕ := ∑ m : Fin nA, ∑ m' : Fin nA, if blkA m ≠ blkA m' then 1 else 0
def GB : ℕ := ∑ m : Fin nB, ∑ m' : Fin nB,
  if (m.val ≠ m'.val ∧ (m'.val < m.val ↔ blkB m' ≠ r)) then 1 else 0
def TTB : ℕ := ∑ m : Fin nB, ∑ m' : Fin nB, if blkB m ≠ blkB m' then 1 else 0
def PA : ℕ := ∑ i : Fin L, ∑ m : Fin nA, if blkA m ≤ i.val then 1 else 0
def PB : ℕ := ∑ i : Fin L, ∑ m : Fin nB, if w i < blkB m then 1 else 0
def AG : ℕ := ∑ i : Fin L, ∑ i' : Fin L, if i.val < i'.val ∧ w i < w i' then 1 else 0

variable {blkA blkB w}
variable (hmA : Monotone blkA) (hmB : Monotone blkB) (hB : ∀ m, blkB m ≤ r) (hw : ∀ i, w i < r)

variable (m m' : Fin nA) (n n' : Fin nB) (i i' : Fin L)

theorem cr_cA_cA : cr r blkA blkB w (.inl m) (.inl m') = 0 := if_neg (cc_A r m m')
theorem cr_cB_cB : cr r blkA blkB w (.inr (.inr (.inl n))) (.inr (.inr (.inl n'))) = 0 :=
  if_neg (cc_B r n n')

theorem cr_cA_tA : cr r blkA blkB w (.inl m) (.inr (.inl m')) =
    if (m.val ≠ m'.val ∧ (m.val < m'.val ↔ blkA m' ≠ 0)) then 1 else 0 :=
  if_congr (ct_A r m m' _) rfl rfl
theorem cr_tA_cA : cr r blkA blkB w (.inr (.inl m)) (.inl m') =
    if (m.val ≠ m'.val ∧ (m.val < m'.val ↔ blkA m = 0)) then 1 else 0 :=
  if_congr (tc_A r m m' _) rfl rfl

include hmA in
theorem cr_tA_tA : cr r blkA blkB w (.inr (.inl m)) (.inr (.inl m')) =
    if blkA m ≠ blkA m' then 1 else 0 := by
  refine if_congr ((tt_A r m m' _ _).trans ?_) rfl rfl
  constructor
  · exact fun h => h.2.1
  · intro h
    have ne : m.val ≠ m'.val := fun e => h (by rw [Fin.ext e])
    refine ⟨ne, h, ?_⟩
    rcases lt_or_gt_of_ne ne with l | l
    · have := hmA (Fin.le_of_lt (show m < m' from l))
      constructor
      · intro _; omega
      · intro _; exact l
    · have := hmA (Fin.le_of_lt (show m' < m from l))
      constructor
      · intro g; omega
      · intro g; omega

theorem cr_cB_tB : cr r blkA blkB w (.inr (.inr (.inl n))) (.inr (.inr (.inr (.inl n')))) =
    if (n.val ≠ n'.val ∧ (n'.val < n.val ↔ blkB n' ≠ r)) then 1 else 0 :=
  if_congr (ct_B r n n' _) rfl rfl
theorem cr_tB_cB : cr r blkA blkB w (.inr (.inr (.inr (.inl n)))) (.inr (.inr (.inl n'))) =
    if (n.val ≠ n'.val ∧ (n.val < n'.val ↔ blkB n ≠ r)) then 1 else 0 :=
  if_congr (tc_B r n n' _) rfl rfl

include hmB hB in
theorem cr_tB_tB :
    cr r blkA blkB w (.inr (.inr (.inr (.inl n)))) (.inr (.inr (.inr (.inl n')))) =
      if blkB n ≠ blkB n' then 1 else 0 := by
  refine if_congr ((tt_B r n n' _ _ (hB n) (hB n')).trans ?_) rfl rfl
  constructor
  · exact fun h => h.2.1
  · intro h
    have ne : n.val ≠ n'.val := fun e => h (by rw [Fin.ext e])
    refine ⟨ne, h, ?_⟩
    rcases lt_or_gt_of_ne ne with l | l
    · have := hmB (Fin.le_of_lt (show n < n' from l))
      constructor
      · intro g; omega
      · intro _; omega
    · have := hmB (Fin.le_of_lt (show n' < n from l))
      constructor
      · intro _; omega
      · intro _; exact l

theorem cr_opp :
    cr r blkA blkB w (.inl m) (.inr (.inr (.inl n))) = 1 ∧
    cr r blkA blkB w (.inl m) (.inr (.inr (.inr (.inl n)))) = 1 ∧
    cr r blkA blkB w (.inr (.inl m)) (.inr (.inr (.inl n))) = 1 ∧
    cr r blkA blkB w (.inr (.inl m)) (.inr (.inr (.inr (.inl n)))) = 1 ∧
    cr r blkA blkB w (.inr (.inr (.inl n))) (.inl m) = 1 ∧
    cr r blkA blkB w (.inr (.inr (.inr (.inl n)))) (.inl m) = 1 ∧
    cr r blkA blkB w (.inr (.inr (.inl n))) (.inr (.inl m)) = 1 ∧
    cr r blkA blkB w (.inr (.inr (.inr (.inl n)))) (.inr (.inl m)) = 1 := by
  have o := opp r m n (blkA m) (blkB n)
  have o' := opp' r m n (blkA m) (blkB n)
  simp only [cr, ends]
  exact ⟨if_pos o.1, if_pos o.2.1, if_pos o.2.2.1, if_pos o.2.2.2,
    if_pos o'.1, if_pos o'.2.1, if_pos o'.2.2.1, if_pos o'.2.2.2⟩

include hw in
theorem cr_src_cA : cr r blkA blkB w (.inr (.inr (.inr (.inr i)))) (.inl m) = 1 := by
  simp only [cr, ends]
  exact if_pos (src_center r i (w i) m (hw i)).1
include hw in
theorem cr_src_cB : cr r blkA blkB w (.inr (.inr (.inr (.inr i)))) (.inr (.inr (.inl n))) = 1 := by
  simp only [cr, ends]
  exact if_pos (src_center r i (w i) n (hw i)).2
include hw in
theorem cr_cA_src : cr r blkA blkB w (.inl m) (.inr (.inr (.inr (.inr i)))) = 1 := by
  simp only [cr, ends]
  exact if_pos (center_src r i (w i) m (hw i)).1
include hw in
theorem cr_cB_src : cr r blkA blkB w (.inr (.inr (.inl n))) (.inr (.inr (.inr (.inr i)))) = 1 := by
  simp only [cr, ends]
  exact if_pos (center_src r i (w i) n (hw i)).2

include hw in
theorem cr_src_tA : cr r blkA blkB w (.inr (.inr (.inr (.inr i)))) (.inr (.inl m)) =
    if blkA m ≤ i.val then 1 else 0 :=
  if_congr (src_tA r i (w i) m _ (hw i)) rfl rfl
include hw in
theorem cr_tA_src : cr r blkA blkB w (.inr (.inl m)) (.inr (.inr (.inr (.inr i)))) =
    if blkA m ≤ i.val then 1 else 0 :=
  if_congr (tA_src r i (w i) m _ (hw i)) rfl rfl
include hw in
theorem cr_src_tB :
    cr r blkA blkB w (.inr (.inr (.inr (.inr i)))) (.inr (.inr (.inr (.inl n)))) =
      if w i < blkB n then 1 else 0 :=
  if_congr (src_tB r i (w i) n _ (hw i)) rfl rfl
include hw in
theorem cr_tB_src :
    cr r blkA blkB w (.inr (.inr (.inr (.inl n)))) (.inr (.inr (.inr (.inr i)))) =
      if w i < blkB n then 1 else 0 :=
  if_congr (tB_src r i (w i) n _ (hw i)) rfl rfl
include hw in
theorem cr_src_src :
    cr r blkA blkB w (.inr (.inr (.inr (.inr i)))) (.inr (.inr (.inr (.inr i')))) =
      if (i.val < i'.val ∧ w i < w i') ∨ (i'.val < i.val ∧ w i' < w i) then 1 else 0 :=
  if_congr (src_src r i i' (w i) (w i') (hw i) (hw i')) rfl rfl


include hmA hmB hB hw in
/-- The ordered crossing pairs of the convex drawing. -/
theorem convex_total :
    (∑ e : Edge nA nB L, ∑ f : Edge nA nB L, cr r blkA blkB w e f) =
      2 * GA blkA + TTA blkA + 2 * GB r blkB + TTB blkB + 8 * (nA * nB) + 2 * (L * nA) +
        2 * (L * nB) + 2 * PA (L := L) blkA + 2 * PB blkB w + 2 * AG w := by
  have opp := fun m n => cr_opp (blkA := blkA) (blkB := blkB) (w := w) r m n
  simp only [Fintype.sum_sum_type, sum_add_distrib, cr_cA_cA, cr_cB_cB, cr_cA_tA, cr_tA_cA,
    cr_tA_tA r hmA, cr_cB_tB, cr_tB_cB, cr_tB_tB r hmB hB, cr_src_tA r hw, cr_tA_src r hw,
    cr_src_tB r hw, cr_tB_src r hw, cr_src_src r hw,
    fun m n => (opp m n).1, fun m n => (opp m n).2.1, fun m n => (opp m n).2.2.1,
    fun m n => (opp m n).2.2.2.1, fun m n => (opp m n).2.2.2.2.1,
    fun m n => (opp m n).2.2.2.2.2.1, fun m n => (opp m n).2.2.2.2.2.2.1,
    fun m n => (opp m n).2.2.2.2.2.2.2,
    cr_src_cA r hw, cr_src_cB r hw, cr_cA_src r hw, cr_cB_src r hw,
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  -- the reversed center–terminal sums
  have gA : (∑ m : Fin nA, ∑ m' : Fin nA,
      if (m.val ≠ m'.val ∧ (m.val < m'.val ↔ blkA m = 0)) then 1 else 0) = GA blkA := by
    unfold GA
    rw [sum_comm]
    refine sum_congr rfl fun m _ => sum_congr rfl fun m' _ => if_congr ?_ rfl rfl
    constructor
    · rintro ⟨ne, h⟩
      exact ⟨Ne.symm ne, by omega⟩
    · rintro ⟨ne, h⟩
      exact ⟨Ne.symm ne, by omega⟩
  have gB : (∑ n : Fin nB, ∑ n' : Fin nB,
      if (n.val ≠ n'.val ∧ (n.val < n'.val ↔ blkB n ≠ r)) then 1 else 0) = GB r blkB := by
    unfold GB
    rw [sum_comm]
    refine sum_congr rfl fun n _ => sum_congr rfl fun n' _ => if_congr ?_ rfl rfl
    constructor
    · rintro ⟨ne, h⟩
      exact ⟨Ne.symm ne, h⟩
    · rintro ⟨ne, h⟩
      exact ⟨Ne.symm ne, h⟩
  have pA : (∑ m : Fin nA, ∑ i : Fin L, if blkA m ≤ i.val then 1 else 0) = PA (L := L) blkA := by
    unfold PA
    rw [sum_comm]
  have pB : (∑ n : Fin nB, ∑ i : Fin L, if w i < blkB n then 1 else 0) = PB blkB w := by
    unfold PB
    rw [sum_comm]
  have ag : (∑ i : Fin L, ∑ i' : Fin L,
      if (i.val < i'.val ∧ w i < w i') ∨ (i'.val < i.val ∧ w i' < w i) then 1 else 0) =
        2 * AG w := by
    unfold AG
    have split : ∀ i i' : Fin L,
        (if (i.val < i'.val ∧ w i < w i') ∨ (i'.val < i.val ∧ w i' < w i) then 1 else 0) =
          (if i.val < i'.val ∧ w i < w i' then 1 else 0) +
            (if i'.val < i.val ∧ w i' < w i then 1 else 0) := by
      intro i i'
      split_ifs <;> omega
    simp only [split, sum_add_distrib]
    rw [sum_comm (f := fun i i' => if i'.val < i.val ∧ w i' < w i then 1 else 0)]
    ring
  rw [gA, gB, pA, pB, ag]
  unfold GA TTA GB TTB PA PB
  ring

end MRCN.Planar
