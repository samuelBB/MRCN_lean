import MRCN.Gate
set_option autoImplicit false
noncomputable section
namespace MRCN.Cells
open Gate

/-- One positive choice, or no positive choice, in each opposite pair. -/
structure Block where
  f : Bool → Form
  u : Bool → Form
  q : Option Bool → Option Bool → Pt
  first : ∀ i j k, if i = some k then 0 < (f k).val (q i j) else (f k).val (q i j) < 0
  second : ∀ i j k, if j = some k then 0 < (u k).val (q i j) else (u k).val (q i j) < 0

def Closed (B : Block) (p : Pt) :=
  (∀ i, (B.f i).val p ≤ 0) ∧ ∀ j, (B.u j).val p ≤ 0
def OpenCell (B : Block) (p : Pt) :=
  (∀ i, (B.f i).val p < 0) ∧ ∀ j, (B.u j).val p < 0
def OnNine (B : Block) (k : Form) := ∀ i j, k.val (B.q i j) < 0

theorem closed_of_open {B : Block} {p : Pt} (e : OpenCell B p) : Closed B p :=
  ⟨fun i => (e.1 i).le, fun j => (e.2 j).le⟩

theorem mix_neg {f : Form} {a b : Pt} {t : ℝ} (ht : 0 < t) (lt : t < 1)
    (ha : f.val a < 0) (hb : f.val b < 0) : f.val (mix a b t) < 0 := by
  rw [affine]; exact weakMix ht lt ha.le hb.le (.inl ha)

theorem mix_pos {f : Form} {a b : Pt} {t : ℝ} (ht : 0 < t) (lt : t < 1)
    (ha : 0 < f.val a) (hb : 0 < f.val b) : 0 < f.val (mix a b t) := by
  rw [affine]; exact add_pos (mul_pos (sub_pos.mpr lt) ha) (mul_pos ht hb)

variable (B : Block)
theorem edge_sample (i j : Bool) (l : Option Bool) (h : l = none ∨ l = some j) :
    ∃ p, (B.f i).val p = 0 ∧ (B.f (!i)).val p < 0 ∧ (B.u (!j)).val p < 0 ∧
      (if l = some j then 0 < (B.u j).val p else (B.u j).val p < 0) ∧
      ∀ k, OnNine B k → k.val p < 0 := by
  have ni : some i ≠ some (!i) := by cases i <;> decide
  have nj : l ≠ some (!j) := by rcases h with rfl|rfl <;> cases j <;> decide
  have ha : (B.f i).val (B.q none l) < 0 := by simpa using B.first none l i
  have hb : 0 < (B.f i).val (B.q (some i) l) := by simpa using B.first (some i) l i
  obtain ⟨t,ht,lt,z⟩ := zeroMix (mul_neg_of_neg_of_pos ha hb)
  refine ⟨_,z,mix_neg ht lt (by simpa using B.first none l (!i))
    (by simpa only [if_neg ni] using B.first (some i) l (!i)),
    mix_neg ht lt (by simpa only [if_neg nj] using B.second none l (!j))
      (by simpa only [if_neg nj] using B.second (some i) l (!j)),?_,
    fun k hk => mix_neg ht lt (hk _ _) (hk _ _)⟩
  have x := B.second none l j
  have y := B.second (some i) l j
  split
  · rw [if_pos ‹_›] at x y; exact mix_pos ht lt x y
  · rw [if_neg ‹_›] at x y; exact mix_neg ht lt x y

theorem get_corner (i j : Bool) :
    ∃ p, Corner (B.f i) (B.f (!i)) (B.u j) (B.u (!j)) p ∧
      ∀ k, OnNine B k → k.val p < 0 := by
  obtain ⟨a,fa,ga,va,ua,ka⟩ := edge_sample B i j none (.inl rfl)
  obtain ⟨b,fb,gb,vb,ub,kb⟩ := edge_sample B i j (some j) (.inr rfl)
  simp only [reduceCtorEq,if_false,if_true] at ua ub
  obtain ⟨t,ht,lt,z⟩ := zeroMix (mul_neg_of_neg_of_pos ua ub)
  exact ⟨_,⟨by simp [affine,fa,fb],mix_neg ht lt ga gb,z,mix_neg ht lt va vb⟩,
    fun k h => mix_neg ht lt (ka k h) (kb k h)⟩

def corner (i j : Bool) := (get_corner B i j).choose
theorem corners (i j : Bool) :
    Corner (B.f i) (B.f (!i)) (B.u j) (B.u (!j)) (corner B i j) :=
  (get_corner B i j).choose_spec.1
theorem corner_neg (i j : Bool) {k : Form} (h : OnNine B k) :
    k.val (corner B i j) < 0 := (get_corner B i j).choose_spec.2 k h

end MRCN.Cells
