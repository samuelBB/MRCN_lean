import MRCN.Geometry
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace MRCN

abbrev Ix (k : ℕ) := Bool ⊕ Fin k
def q (k : ℕ) : ℝ := (k : ℝ)+2
theorem qpos (k : ℕ) : 0 < q k := by unfold q; positivity
theorem sizeIx (k : ℕ) : (Fintype.card (Ix k) : ℝ) = q k := by
  simp [Ix,q,add_comm]

/-- The two ports (indexed by the sign of their readers) are separated
from the k ordinary sites in each cap. V indexes the shared apices. -/
structure Row (V : Type) where
  k : ℕ
  A : Ix k → Pt
  B : Ix k → Pt
  R : Finset V
  pos : V → Bool

variable {V : Type} (T : Row V) (z : V → Pt) (p m : V)
abbrev port (v : V) : Ix T.k := Sum.inl (T.pos v)
def Valid : Prop :=
  p ∈ T.R ∧ m ∈ T.R ∧ T.pos p = true ∧ T.pos m = false
def Realized (f : Form) : Prop :=
  ∀ v ∈ T.R, if T.pos v then 0 < f.val (z v) else f.val (z v) < 0
def Full (a b : Pt) : Prop :=
  Cross a b (z p) (z m) ∧ ∀ v ∈ T.R,
    Cross a b (z v) (T.A (port T v)) ∧ Cross a b (z v) (T.B (port T v))

def Good : Prop := ∃ i j : Fin T.k,
  Full T z p m (T.A (.inr i)) (T.B (.inr j))

theorem decode (ht : Valid T p m) (g : Good T z p m) :
    ∃ i j : Fin T.k, Realized T z (oriented (T.A (.inr i)) (T.B (.inr j)) (z p)) := by
  obtain ⟨i,j,h,hh⟩ := g
  refine ⟨i,j,?_⟩
  intro v hv
  split
  · rename_i he
    have hp := (hh p ht.1).1
    simp only [port,ht.2.2.1] at hp
    have hv' := (hh v hv).1
    simp only [port,he] at hv'
    exact reader_pos hp hv'
  · rename_i he
    have hm := (hh m ht.2.1).1
    simp only [port,ht.2.2.2] at hm
    have hv' := (hh v hv).1
    simp only [port,Bool.eq_false_iff.mpr he] at hv'
    exact reader_neg h hm hv'

def legs (a b : Pt) (v : V) :=
  cr a b (z v) (T.A (port T v)) + cr a b (z v) (T.B (port T v))

def allowance (i j : Ix T.k) (v : V) : ℝ :=
  (1 - (if i = port T v then 1 else 0)) + (1 - (if j = port T v then 1 else 0))

theorem eligible (i j : Ix T.k) (v : V) :
    legs T z (T.A i) (T.B j) v ≤ allowance T i j v := by
  unfold legs allowance
  apply add_le_add
  · by_cases hi : i = port T v
    · simp [hi]
    · rw [if_neg hi, sub_zero]; exact mark_le _
  · by_cases hj : j = port T v
    · simp [hj]
    · rw [if_neg hj, sub_zero]; exact mark_le _

def rowLoss (i j : Ix T.k) :=
  1 - cr (T.A i) (T.B j) (z p) (z m) +
  ∑ v ∈ T.R, (allowance T i j v - legs T z (T.A i) (T.B j) v)

theorem rowLoss_nonneg (i j : Ix T.k) : 0 ≤ rowLoss T z p m i j :=
  add_nonneg (sub_nonneg.mpr (mark_le _))
    (sum_nonneg fun v _ => sub_nonneg.mpr (eligible T z i j v))

theorem full_of_small_loss (i j : Fin T.k)
    (h : rowLoss T z p m (.inr i) (.inr j) < 1) :
    Full T z p m (T.A (.inr i)) (T.B (.inr j)) := by
  let a := T.A (.inr i)
  let b := T.B (.inr j)
  let f := fun v => allowance T (.inr i) (.inr j) v - legs T z a b v
  have hf : ∀ v, 0 ≤ f v := fun v => sub_nonneg.mpr (eligible T z _ _ v)
  change 1 - cr a b (z p) (z m) + ∑ v ∈ T.R, f v < 1 at h
  constructor
  · by_contra ht
    change ¬Cross a b (z p) (z m) at ht
    have nz := sum_nonneg (s := T.R) (fun i _ => hf i)
    simp [cr,mark,ht] at h
    linarith
  · intro v hv
    have h1 := summand f hf hv
    have h2 : cr a b (z p) (z m) ≤ 1 := mark_le _
    have h3 : f v < 1 := by linarith
    have ha : allowance T (.inr i) (.inr j) v = 2 := by simp [allowance,port]; norm_num
    change allowance T (.inr i) (.inr j) v - legs T z a b v < 1 at h3
    rw [ha] at h3
    unfold legs cr mark at h3
    change Cross a b _ _ ∧ Cross a b _ _
    split at h3 <;> split at h3 <;> first | exact ⟨by assumption, by assumption⟩ | norm_num at h3

def own := ∑ i, ∑ j, (cr (T.A i) (T.B j) (z p) (z m) +
  ∑ v ∈ T.R, legs T z (T.A i) (T.B j) v)
def ownMax := q T.k ^ 2 + 2 * T.R.card * q T.k * (q T.k - 1)

theorem own_loss : own T z p m + (∑ i, ∑ j, rowLoss T z p m i j) = ownMax T := by
  unfold own rowLoss ownMax
  simp only [sum_sub_distrib,sum_add_distrib]
  rw [show (∑ i, ∑ j, ∑ v ∈ T.R, allowance T i j v) =
      (∑ v ∈ T.R, ∑ i, ∑ j, allowance T i j v) by
        rw [sum_comm (s := T.R)]
        exact sum_congr rfl fun _ _ => sum_comm]
  simp [allowance,sum_sub_distrib,sum_add_distrib,q]
  ring

def penalty := if Good T z p m then (0 : ℝ) else (T.k : ℝ)^2
theorem penalty_nn : 0 ≤ penalty T z p m := by unfold penalty; split <;> positivity

theorem own_bound : own T z p m + penalty T z p m ≤ ownMax T := by
  rw [← own_loss T z p m]
  apply add_le_add le_rfl
  unfold penalty
  split
  · exact sum_nonneg fun i _ => sum_nonneg fun j _ => rowLoss_nonneg T z p m i j
  · rename_i bad
    have h1 (i j : Fin T.k) : 1 ≤ rowLoss T z p m (.inr i) (.inr j) := by
      by_contra! hh
      exact bad ⟨i,j,full_of_small_loss T z p m i j hh⟩
    calc
      _ = ∑ _ : Fin T.k, ∑ _ : Fin T.k, (1 : ℝ) := by simp; ring
      _ ≤ ∑ i : Fin T.k, ∑ j : Fin T.k, rowLoss T z p m (.inr i) (.inr j) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => h1 i j
      _ ≤ _ := by
        rw [Fintype.sum_sum_type]
        refine le_add_of_nonneg_of_le (sum_nonneg (fun i _ =>
          sum_nonneg (fun j _ => rowLoss_nonneg T z p m _ _))) ?_
        apply sum_le_sum
        intro i _
        rw [Fintype.sum_sum_type]
        exact le_add_of_nonneg_left (sum_nonneg fun j _ => rowLoss_nonneg T z p m _ _)
end MRCN
