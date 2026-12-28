import MRCN.WiringStretch

/-!
# Sweeping a family of lines

For lines `y = slope i * x + icept i`, `rk x i` counts the lines strictly
below line `i` at abscissa `x`. It orders the lines by height (`rk_lt_iff`)
and, where no two lines meet (`Good x`), is a rank permutation `rho x`.
Two distinct lines with distinct slopes meet only at `cx i j` (`meet_iff`),
and if their order differs at `x < x'` then `x < cx i j < x'` (`flip_between`).
If exactly the pair `i, j` changes order between two good abscissae, the two
lines are adjacent and the ranks change by one adjacent exchange
(`rho_flip`), the step of a wiring diagram.
-/

set_option autoImplicit false
noncomputable section
namespace MRCN.Arrangement.Sweep.Raw
open Finset

variable {n : ℕ}

/-- A finite family of non-vertical lines. -/
structure Lines (n : ℕ) where
  slope : Fin n → ℝ
  icept : Fin n → ℝ

namespace Lines
variable (L : Lines n)

def y (i : Fin n) (x : ℝ) : ℝ := L.slope i * x + L.icept i

/-- Abscissa where lines `i` and `j` meet. -/
def cx (i j : Fin n) : ℝ := (L.icept j - L.icept i) / (L.slope i - L.slope j)

theorem meet_iff {i j : Fin n} (h : L.slope i ≠ L.slope j) (x : ℝ) :
    L.y i x = L.y j x ↔ x = L.cx i j := by
  have h' : L.slope i - L.slope j ≠ 0 := sub_ne_zero.2 h
  unfold y cx
  rw [eq_div_iff h']
  constructor <;> intro e <;> linear_combination e

theorem cx_comm (i j : Fin n) : L.cx i j = L.cx j i := by
  unfold cx
  rw [← neg_sub (L.icept i), ← neg_sub (L.slope j), neg_div_neg_eq]

theorem diff_eq {i j : Fin n} (h : L.slope i ≠ L.slope j) (x : ℝ) :
    L.y i x - L.y j x = (L.slope i - L.slope j) * (x - L.cx i j) := by
  have h' : L.slope i - L.slope j ≠ 0 := sub_ne_zero.2 h
  unfold y cx
  field_simp
  ring

/-- A change of order between `x < x'` happens strictly between them. -/
theorem flip_between {i j : Fin n} (h : L.slope i ≠ L.slope j) {x x' : ℝ} (hx : x < x')
    (a : L.y i x < L.y j x) (b : L.y j x' < L.y i x') : x < L.cx i j ∧ L.cx i j < x' := by
  have e := L.diff_eq h x
  have e' := L.diff_eq h x'
  have d : 0 < L.slope i - L.slope j := by
    by_contra hd
    push_neg at hd
    nlinarith
  constructor
  · by_contra c
    push_neg at c
    nlinarith
  · by_contra c
    push_neg at c
    nlinarith

/-- Number of lines strictly below line `i` at `x`. -/
def rk (x : ℝ) (i : Fin n) : ℕ := (univ.filter fun b => L.y b x < L.y i x).card

theorem rk_lt_iff (x : ℝ) (a b : Fin n) : L.rk x a < L.rk x b ↔ L.y a x < L.y b x := by
  constructor
  · intro h
    by_contra c
    push_neg at c
    have : univ.filter (fun c => L.y c x < L.y b x) ⊆ univ.filter fun c => L.y c x < L.y a x := by
      intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz ⊢
      exact hz.trans_le c
    exact absurd (card_le_card this) (not_le.2 h)
  · intro h
    apply card_lt_card
    refine ⟨fun z hz => ?_, fun sub => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hz ⊢
      exact hz.trans h
    · have := sub (by simp [h] : a ∈ univ.filter fun c => L.y c x < L.y b x)
      simp at this

theorem rk_lt (x : ℝ) (i : Fin n) : L.rk x i < n := by
  have : (univ.filter fun b => L.y b x < L.y i x).card < (univ : Finset (Fin n)).card :=
    card_lt_card (filter_ssubset.2 ⟨i, mem_univ _, lt_irrefl _⟩)
  simpa [rk] using this

/-- No two lines meet at `x`. -/
def Good (x : ℝ) : Prop := ∀ a b : Fin n, a ≠ b → L.y a x ≠ L.y b x

theorem rk_injective {x : ℝ} (g : L.Good x) : Function.Injective (L.rk x) := by
  intro a b h
  by_contra ne
  rcases lt_or_gt_of_ne (g a b ne) with c | c
  · exact absurd h (ne_of_lt ((L.rk_lt_iff x a b).2 c))
  · exact absurd h (ne_of_gt ((L.rk_lt_iff x b a).2 c))

/-- Rank permutation at a good abscissa. -/
def rho (x : ℝ) (g : L.Good x) : Fin n ≃ Fin n :=
  Equiv.ofBijective (fun i => ⟨L.rk x i, L.rk_lt x i⟩)
    (Finite.injective_iff_bijective.1 fun _ _ h => L.rk_injective g (congrArg Fin.val h))

theorem rho_val (x : ℝ) (g : L.Good x) (i : Fin n) : (L.rho x g i).val = L.rk x i := rfl

theorem rho_lt_iff (x : ℝ) (g : L.Good x) (a b : Fin n) :
    L.rho x g a < L.rho x g b ↔ L.y a x < L.y b x := by
  rw [Fin.lt_def, rho_val, rho_val, rk_lt_iff]

/-- Between `x` and `x'` exactly the pair `i, j` changes order. -/
structure OnlyFlip (x x' : ℝ) (i j : Fin n) : Prop where
  ne : i ≠ j
  before : L.y i x < L.y j x
  after : L.y j x' < L.y i x'
  keep : ∀ a b, a ≠ b → ¬((a = i ∧ b = j) ∨ (a = j ∧ b = i)) → (L.y a x < L.y b x ↔ L.y a x' < L.y b x')

variable {L} {x x' : ℝ} {i j : Fin n}

theorem rk_other (F : L.OnlyFlip x x' i j) {c : Fin n} (ci : c ≠ i) (cj : c ≠ j) :
    L.rk x' c = L.rk x c := by
  unfold rk
  congr 1
  ext b
  simp only [mem_filter, mem_univ, true_and]
  by_cases hb : b = c
  · subst hb
    simp
  · exact (F.keep b c hb (by tauto)).symm

theorem rk_low (F : L.OnlyFlip x x' i j) : L.rk x' i = L.rk x i + 1 := by
  unfold rk
  rw [← card_insert_of_notMem (s := univ.filter fun b => L.y b x < L.y i x) (a := j)
    (by simp [not_lt.2 F.before.le])]
  congr 1
  ext b
  simp only [mem_filter, mem_univ, true_and, mem_insert]
  by_cases hj : b = j
  · subst hj
    simp [F.after]
  · by_cases hi : b = i
    · subst hi
      simp [hj]
    · simp only [hj, false_or]
      exact (F.keep b i hi (by tauto)).symm

theorem rk_high (F : L.OnlyFlip x x' i j) : L.rk x j = L.rk x' j + 1 := by
  unfold rk
  rw [← card_insert_of_notMem (s := univ.filter fun b => L.y b x' < L.y j x') (a := i)
    (by simp [not_lt.2 F.after.le])]
  congr 1
  ext b
  simp only [mem_filter, mem_univ, true_and, mem_insert]
  by_cases hi : b = i
  · subst hi
    simp [F.before]
  · by_cases hj : b = j
    · subst hj
      simp [hi]
    · simp only [hi, false_or]
      exact F.keep b j hj (by tauto)

/-- The flipping lines are adjacent at `x`. -/
theorem rk_adjacent (F : L.OnlyFlip x x' i j) (g : L.Good x) (g' : L.Good x') :
    L.rk x j = L.rk x i + 1 := by
  have lt : L.rk x i < L.rk x j := (L.rk_lt_iff x i j).2 F.before
  by_contra ne
  have hlt : L.rk x i + 1 < n := lt_of_lt_of_le (by omega) (L.rk_lt x j).le
  obtain ⟨c, hc⟩ := (L.rho x g).surjective ⟨L.rk x i + 1, hlt⟩
  have hc' : L.rk x c = L.rk x i + 1 := congrArg Fin.val hc
  have ci : c ≠ i := by
    rintro rfl
    omega
  have cj : c ≠ j := by
    rintro rfl
    exact ne hc'
  have := L.rk_injective g' ((rk_other F ci cj).trans (hc'.trans (rk_low F).symm))
  exact ci this

/-- The position of line `i` at `x`, below the top. -/
def pos (F : L.OnlyFlip x x' i j) (g : L.Good x) (g' : L.Good x') : Pos n :=
  ⟨L.rk x i, by have := L.rk_lt x j; rw [rk_adjacent F g g'] at this; exact this⟩

/-- Crossing a single adjacent pair is one step of the wiring diagram. -/
theorem rho_flip (F : L.OnlyFlip x x' i j) (g : L.Good x) (g' : L.Good x') :
    L.rho x' g' = step (L.rho x g) (pos F g g') := by
  have adj := rk_adjacent F g g'
  ext a
  simp only [step, Equiv.trans_apply]
  by_cases hi : a = i
  · subst hi
    have : L.rho x g a = (pos F g g').lo := Fin.ext rfl
    rw [this, Equiv.swap_apply_left]
    simp only [rho_val, Pos.hi, pos, rk_low F]
  · by_cases hj : a = j
    · subst hj
      have : L.rho x g a = (pos F g g').hi := Fin.ext adj
      rw [this, Equiv.swap_apply_right]
      simp only [rho_val, Pos.lo, pos]
      have := rk_high F
      omega
    · have lo : L.rho x g a ≠ (pos F g g').lo := fun h =>
        hi (L.rk_injective g (congrArg Fin.val h))
      have hi' : L.rho x g a ≠ (pos F g g').hi := fun h =>
        hj (L.rk_injective g ((congrArg Fin.val h).trans adj.symm))
      rw [Equiv.swap_apply_of_ne_of_ne lo hi']
      simp only [rho_val, rk_other F hi hj]

end Lines
end MRCN.Arrangement.Sweep.Raw
