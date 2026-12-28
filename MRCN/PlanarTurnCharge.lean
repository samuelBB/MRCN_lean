import MRCN.PlanarTurnSources
import MRCN.PlanarSourceOrder

/-! # Exact mixed equality and source bounds for abstract order types -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Planar.TurnFan
open Split Finset Bundle
open scoped Classical
variable {X I : Type} {L r : ℕ} (t : Turns X) (src : Fin L → Pair X)
  (w : I → ℕ) (z : X) (d v : I → X) (allowed : I → Fin L → Prop)

def contacts (i : I) (j : Fin L) :=
  tick (t.cross (src j) (z,d i)) + tick (t.cross (src j) (v i,d i))

def Complete : Prop := ∀ i j, t.cross (src j) (z,d i) ∧
  (allowed i j → t.cross (src j) (v i,d i))

variable [Fintype I]

def mixed := ∑ i, w i * ∑ j, contacts t src z d v i j
def budget := ∑ i, w i * ∑ j, tick (allowed i j)

/-- Unordered units with the common scale K removed. -/
theorem charge (pos : ∀ i, 0 < w i)
    (permits : ∀ i j, t.cross (src j) (v i,d i) → allowed i j) :
    mixed t src w z d v ≤ L * (∑ i, w i) + budget w allowed ∧
    (mixed t src w z d v = L * (∑ i, w i) + budget w allowed →
      Complete t src z d v allowed) := by
  have each (i : I) (j : Fin L) (_ : j ∈ univ) :
      contacts t src z d v i j ≤ 1 + tick (allowed i j) :=
    Nat.add_le_add (unit _) (mono (permits i j))
  have row (i : I) (_ : i ∈ univ) := Nat.mul_le_mul_left (w i) (sum_le_sum (each i))
  have total : L * (∑ i, w i) + budget w allowed =
      ∑ i, w i * ∑ j, (1 + tick (allowed i j)) := by
    simp only [budget,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
      smul_eq_mul,one_mul,mul_add,← sum_mul,mul_comm L]
  rw [total]
  refine ⟨sum_le_sum row,fun eq i j => ?_⟩
  have line := Nat.eq_of_mul_eq_mul_left (pos i)
    ((sum_eq_sum_iff_of_le row).mp eq i (mem_univ _))
  have h := (sum_eq_sum_iff_of_le (each i)).mp line j (mem_univ _)
  have a := permits i j
  unfold contacts tick at h
  split_ifs at h <;> grind

def permitA (π : Equiv.Perm (Fin L)) : Fin (L+1) → Fin L → Prop :=
  Fin.cases (fun _ => True) (fun i j => (π i).val < (π j).val)

def permitB (s : Fin L → Fin r) (σ : Equiv.Perm (Fin r)) : Fin (r+1) → Fin L → Prop :=
  Fin.lastCases (fun _ => True) (fun j i => (σ (s i)).val < (σ j).val)

theorem budgetA (π : Equiv.Perm (Fin L)) (a : Fin (L+1) → ℕ)
    (weights : ∀ i : Fin L, a i.succ = L - i.val) :
    budget a (permitA π) = a 0 * L + triangular π := by
  rw [budget,Fin.sum_univ_succ]
  congr 1
  · simp [permitA,tick,smul_eq_mul]
  · refine sum_congr rfl fun i _ => ?_
    rw [weights,mul_sum]
    exact sum_congr rfl fun j _ => by simp [permitA,tick,mul_ite]

theorem budgetB (s : Fin L → Fin r) (σ : Equiv.Perm (Fin r)) :
    budget symbolWeight (permitB s σ) = symbolCap s σ := by
  rw [budget,symbolCap,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
  congr 1
  · let F := fun j : Fin r => symbolWeight j.castSucc *
      ∑ i, if (σ (s i)).val < j.val then 1 else 0
    change _ = ∑ j, F j
    rw [← Equiv.sum_comp σ F]
    refine sum_congr rfl fun j _ => ?_
    have wt (q : Fin r) : symbolWeight q.castSucc = 1 := if_neg q.isLt.ne
    simp [F,wt,permitB,tick]
  · simp [permitB,tick]

theorem pairs_le : Split.score src t.cross ≤ L.choose 2 := by
  have h := cap src t.law
  simpa only [choose2,Fintype.card_fin,Nat.choose_two_right] using h

theorem pairs_agree (s : Fin L → Fin r) (σ : Equiv.Perm (Fin r))
    (ok : ∀ i j, i.val < j.val → t.cross (src i) (src j) → (σ (s i)).val < (σ (s j)).val) :
    Split.score src t.cross ≤ AG (fun i => (σ (s i)).val) := by
  let f := fun i j => if i.val < j.val ∧ (σ (s i)).val < (σ (s j)).val then 1 else 0
  have one (i j : Fin L) (lt : i.val < j.val) : tick (t.cross (src i) (src j)) ≤ f i j := by
    by_cases h : t.cross (src i) (src j)
    · rw [yes h]; exact le_of_eq (if_pos ⟨lt,ok i j lt h⟩).symm
    · rw [no h]; exact Nat.zero_le _
  have both (i : Fin L) (_ : i ∈ univ) (j : Fin L) (_ : j ∈ univ) :
      tick (t.cross (src i) (src j)) ≤ f i j + f j i := by
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (one i j h).trans (Nat.le_add_right _ _)
    · rw [Fin.ext h,no (show ¬ t.cross (src j) (src j) from
        fun e => (t.law.disjoint _ _ e).1 rfl)]
      exact Nat.zero_le _
    · rw [t.law.symm]
      exact (one j i h).trans (Nat.le_add_left _ _)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [double _ t.law]
  apply (sum_le_sum fun i hi => sum_le_sum (both i hi)).trans_eq
  simp only [sum_add_distrib,two_mul]
  rw [sum_comm (f := fun i j => f j i)]
  rfl

end MRCN.Planar.TurnFan
