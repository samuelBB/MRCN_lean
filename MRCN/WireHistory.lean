import MRCN.WireProfile
import Mathlib.Data.Prod.Lex

/-! # Constructing primal columns by stable sorting
A finite family of rows has distinct sweep times. At each interior column
group the rows below, through and above its vertex. Preserve the previous
order in each outside group and resolve old ties by increasing sweep time.
A forced comparison may include equality at a vertex. If forced comparisons
never reverse against time, every pair exchanges order exactly once.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace MRCN.Split.Pseudolinear.Wire
open Finset
variable {R : Type} [Fintype R]

private def indexOf {A : Type} [LinearOrder A] (f : R → A) (e : R) :=
  (univ.filter fun u => f u < f e).card

private theorem index_lt {A : Type} [LinearOrder A] (f : R → A) (e g : R) :
    indexOf f e < indexOf f g ↔ f e < f g := by
  have sub (a b : R) (h : f a ≤ f b) :
      (univ.filter fun u => f u < f a) ⊆ (univ.filter fun u => f u < f b) :=
    fun _ hu => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2.trans_le h⟩
  refine ⟨fun h => lt_of_not_ge fun w => h.not_ge (card_le_card (sub g e w)),fun h => ?_⟩
  apply card_lt_card
  refine ⟨sub e g h.le,fun bad => ?_⟩
  exact lt_irrefl _ (mem_filter.mp (bad (mem_filter.mpr ⟨mem_univ e,h⟩))).2

def forces (a b : ℕ) : Prop := b < a ∨ (a = 1 ∧ b = 1)

structure Schedule (R : Type) where
  count : ℕ
  time : R → ℕ
  distinct : Function.Injective time
  band : R → ℕ → ℕ
  forward : ∀ e f, time f < time e → ∀ i j, i < j → j < count →
    forces (band e i) (band f i) → ¬ forces (band f j) (band e j)

namespace Schedule
variable (D : Schedule R)

private def key (prev : R → ℕ) (i : ℕ) (e : R) : ℕ ×ₗ (ℕ ×ₗ ℕ) :=
  toLex (D.band e i, if D.band e i = 1 then toLex (0,0) else toLex (prev e,D.time e))

def history : ℕ → R → ℕ
  | 0 => indexOf fun e => OrderDual.toDual (D.time e)
  | i+1 => indexOf (D.key (history i) i)

theorem step (e f : R) (i : ℕ) :
    D.history (i+1) e < D.history (i+1) f ↔ D.band e i < D.band f i ∨
      (D.band e i = D.band f i ∧ D.band e i ≠ 1 ∧
        (D.history i e < D.history i f ∨
          (D.history i e = D.history i f ∧ D.time e < D.time f))) := by
  rw [history,index_lt,key,key,Prod.Lex.toLex_lt_toLex]
  by_cases h : D.band e i = D.band f i
  · by_cases z : D.band f i = 1 <;> simp [h,z,Prod.Lex.toLex_lt_toLex]
  · simp [h]

theorem tied {e f : R} {i : ℕ} (a : D.band e i = 1) (b : D.band f i = 1) :
    D.history (i+1) e = D.history (i+1) f := by
  apply le_antisymm <;> apply le_of_not_gt <;> simp [step,a,b]

theorem first {e f : R} (lt : D.time f < D.time e) : D.history 0 e < D.history 0 f := by
  rw [history,index_lt]
  exact lt

theorem past {e f : R} (lt : D.time f < D.time e) {j : ℕ}
    (h : D.history j f ≤ D.history j e) :
    ∃ i < j, forces (D.band e i) (D.band f i) := by
  induction j with
  | zero => exact (h.not_gt (D.first lt)).elim
  | succ j ih =>
    by_cases active : forces (D.band e j) (D.band f j)
    · exact ⟨j,Nat.lt_succ_self _,active⟩
    have prev : D.history j f ≤ D.history j e := by
      by_contra! w
      apply h.not_gt
      rw [step]
      unfold forces at active
      omega
    obtain ⟨i,u,v⟩ := ih prev
    exact ⟨i,by omega,v⟩

theorem persists {e f : R} (lt : D.time f < D.time e) {j : ℕ} (hj : j < D.count)
    (h : D.history j f ≤ D.history j e) :
    D.history (j+1) f < D.history (j+1) e := by
  obtain ⟨i,u,v⟩ := D.past lt h
  have w := D.forward e f lt i j u hj v
  rw [step]
  unfold forces at w
  omega

/-- The two outside columns carry opposite total orders. -/
def heights (e : R) (i : ℕ) := if i ≤ D.count then D.history i e else D.time e

theorem strict_after {e f : R} (lt : D.time f < D.time e) {k i : ℕ}
    (h : D.heights f k ≤ D.heights e k) (ki : k < i) :
    D.heights f i < D.heights e i := by
  induction i, ki using Nat.le_induction with
  | base =>
    by_cases u : k+1 ≤ D.count
    · simp only [heights,if_pos u]
      exact D.persists lt u (by simpa [heights,show k ≤ D.count by omega] using h)
    · simpa [heights,u] using lt
  | succ i _ ih =>
    by_cases u : i+1 ≤ D.count
    · simp only [heights,if_pos u]
      exact D.persists lt u (by simpa [heights,show i ≤ D.count by omega] using ih.le)
    · simpa [heights,u] using lt

theorem fall {e f : R} (lt : D.time f < D.time e) :
    falls (D.count+1) (D.heights e) (D.heights f) := by
  have last : D.heights f (D.count+1) < D.heights e (D.count+1) := by
    simpa [heights] using lt
  have w : ∃ k, D.heights f k ≤ D.heights e k := ⟨_,last.le⟩
  let k := Nat.find w
  have le : D.heights f k ≤ D.heights e k := Nat.find_spec w
  have hi : k ≤ D.count+1 := Nat.find_min' w last.le
  have lo : 0 < k := by
    have start : D.heights e 0 < D.heights f 0 := by simpa [heights] using D.first lt
    exact Nat.pos_of_ne_zero fun h => start.not_ge (h ▸ le)
  refine ⟨k,by omega,lo,?_,fun i _ => ⟨fun p => lt_of_not_ge (Nat.find_min w p),
    D.strict_after lt le⟩⟩
  rcases lt_or_eq_of_le le with p|p
  · exact Or.inl p
  · exact Or.inr ⟨p,lt_of_le_of_ne hi (fun eq => last.ne (eq ▸ p))⟩

theorem valid_pair (e f : R) : profile (D.count+1) (D.heights e) (D.heights f) := by
  rcases lt_trichotomy (D.time f) (D.time e) with h|h|h
  · exact Or.inr (Or.inl (D.fall h))
  · exact Or.inl fun i _ => by rw [D.distinct h]
  · exact Or.inr (Or.inr (D.fall h))

end Schedule
end MRCN.Split.Pseudolinear.Wire
