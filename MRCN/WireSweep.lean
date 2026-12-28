import MRCN.WireHistory
import MRCN.CrossRadial

/-! # From local sweep inequalities to primal pseudolines
For p left of q, the time of pq separates rows going from weakly above p
to weakly below q from rows doing the reverse. These local tests imply
the forward condition for all pairs of rows.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace MRCN.Split.Pseudolinear.Wire

structure Sweep (X R : Type) (n : ℕ) where
  order : X ≃ Fin n
  time : R → ℕ
  distinct : Function.Injective time
  row : Pair X → R
  swap : ∀ e, row e.swap = row e
  band : R → X → ℕ
  bound : ∀ e p, band e p ≤ 2
  through : ∀ e, band (row e) e.1 = 1
  local_order : ∀ p q, order p < order q → ∀ e,
    (1 ≤ band e p → band e q ≤ 1 → time e ≤ time (row (p,q))) ∧
    (band e p ≤ 1 → 1 ≤ band e q → time (row (p,q)) ≤ time e)

namespace Sweep
variable {X R : Type} {n : ℕ} (D : Sweep X R n)

def schedule : Schedule R where
  count := n
  time := D.time
  distinct := D.distinct
  band e i := if h : i < n then D.band e (D.order.symm ⟨i,h⟩) else 0
  forward := by
    intro e f lt i j ij jn
    have h : i < n := ij.trans jn
    simp only [dif_pos h,dif_pos jn]
    let p := D.order.symm ⟨i,h⟩
    let q := D.order.symm ⟨j,jn⟩
    have pq : D.order p < D.order q := by simpa [p,q,Fin.lt_def] using ij
    have ep := D.bound e p
    have eq := D.bound e q
    have fp := D.bound f p
    have fq := D.bound f q
    change forces (D.band e p) (D.band f p) → ¬forces (D.band f q) (D.band e q)
    unfold forces
    intro a b
    exact lt.not_ge ((D.local_order p q pq e).1 (by omega) (by omega) |>.trans
      ((D.local_order p q pq f).2 (by omega) (by omega)))

def Signs (t : Turns X) := ∀ a b c, [a,b,c].Nodup →
  D.band (D.row (a,b)) c =
    if t.side a b c = decide (D.order a < D.order b) then 0 else 2

variable [Fintype R]

def column (p : X) := (D.order p).val + 1
def level (e : R) (p : X) := D.schedule.heights e (D.column p)

omit [Fintype R] in
theorem at_column (e : R) (p : X) :
    D.schedule.band e (D.order p).val = D.band e p := by
  simp [schedule,(D.order p).isLt]

theorem level_eq (e : R) (p : X) :
    D.level e p = D.schedule.history ((D.order p).val + 1) e := by
  have hi : D.column p ≤ D.schedule.count := (D.order p).isLt
  exact if_pos hi

theorem incident {e f : R} {p : X} (he : D.band e p = 1) (hf : D.band f p = 1) :
    D.level e p = D.level f p := by
  rw [level_eq,level_eq]
  exact D.schedule.tied ((D.at_column _ _).trans he) ((D.at_column _ _).trans hf)

theorem less {e f : R} {p : X} (h : D.band e p < D.band f p) :
    D.level e p < D.level f p := by
  rw [level_eq,level_eq,Schedule.step,at_column,at_column]
  exact Or.inl h

def model : XCross X where
  pt p := (D.column p,D.level (D.row (p,p)) p)
  x_inj := by
    intro p q h
    have eq : D.column p = D.column q := Nat.cast_injective (R:=ℝ) h
    exact D.order.injective (Fin.ext (Nat.succ.inj eq))
  fn e := interp (n+1) (D.schedule.heights (D.row e))
  swap e := by rw [D.swap]
  through e := by
    change interp (n+1) (D.schedule.heights (D.row e)) (D.column e.1) =
      (D.level (D.row (e.1,e.1)) e.1 : ℝ)
    rw [sample _ (show D.column e.1 ≤ n+1 from (show D.column e.1 ≤ n from (D.order e.1).isLt).trans (Nat.le_succ _))]
    exact congrArg Nat.cast (D.incident (D.through e) (D.through (e.1,e.1)))
  cross e f := interpolate (D.schedule.valid_pair (D.row e) (D.row f))

theorem raw (a b c : X) :
    D.model.chart.side (a,b) (D.model.chart.vertex c) =
      (D.level (D.row (c,c)) c : ℝ) - D.level (D.row (a,b)) c := by
  rw [XCross.side_raw]
  have le : D.column c ≤ n := (D.order c).isLt
  exact congrArg (fun x : ℝ => (D.level (D.row (c,c)) c : ℝ) - x)
    (sample (D.schedule.heights (D.row (a,b))) (le.trans (Nat.le_succ _)))

theorem read_sign {t : Turns X} (h : D.Signs t) (a b c : X) (nd : [a,b,c].Nodup) :
    let z := D.model.chart.side (a,b) (D.model.chart.vertex c)
    z ≠ 0 ∧ t.side a b c = (decide (D.order a < D.order b) == signBit z) := by
  have s := h a b c nd
  have inc : D.band (D.row (c,c)) c = 1 := D.through (c,c)
  intro z
  split at s
  · have pos : 0 < z := by
      unfold z
      rw [raw,sub_pos,Nat.cast_lt]
      exact D.less (by rw [s,inc]; decide)
    exact ⟨pos.ne',by simp [signBit,pos,‹t.side a b c = _›]⟩
  · have neg : z < 0 := by
      unfold z
      rw [raw,sub_neg,Nat.cast_lt]
      exact D.less (by rw [s,inc]; decide)
    have flip : ∀ a b : Bool, a ≠ b → a = (b == false) := by decide
    exact ⟨neg.ne,by rw [signBit,decide_eq_false neg.not_gt]; exact flip _ _ (by assumption)⟩

theorem realizes {t : Turns X} (h : D.Signs t) :
    D.model.chart.Uniform ∧ D.model.chart.Compatible t := by
  exact ⟨fun a b c nd => (D.read_sign h a b c nd).1,fun a b =>
    ⟨decide (D.order a < D.order b),fun c nd _ => (D.read_sign h a b c nd).2⟩⟩

end Sweep
end MRCN.Split.Pseudolinear.Wire
