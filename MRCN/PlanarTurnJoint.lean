import MRCN.PlanarTurnWeight

/-! # Sampling the entire edge objective for abstract signs -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Planar.TurnFan
open Split Finset
open Bundle (Fiber mass withinCap)
variable {X I P : Type} {L K : ℕ} (t : Turns X) (ac : t.Acyclic)
  (src : Fin L → Pair X) (g : P → I) (z a : I → X) (d : P → X)

def interaction (p : P) := 2 * ∑ j, contacts t src (z (g p)) d (a ∘ g) p j

def pair (p q : P) := legs t (z (g p)) (d p) (a (g p)) (z (g q)) (d q) (a (g q))

def joint [Fintype P] := 2 * Split.score src t.cross + (∑ p, interaction t src g z a d p) +
  ∑ p, ∑ q, pair t g z a d p q

variable [Fintype I] [DecidableEq I] [Fintype P]

include ac in
theorem diagonal_le : Bundle.diagonal g (pair t g z a d) ≤ withinCap g := by
  refine sum_le_sum fun i _ => ?_
  have fiber (x : Fiber g i) : g x.val = i := x.property
  simp only [pair,fiber,legs_same]
  classical
  have row (x : Fiber g i) (_ : x ∈ univ) :
      (∑ y : Fiber g i, count t (z i) (d x.val) (a i) (d y.val) (a i)) ≤
        Fintype.card (Fiber g i) - 1 := by
    have noSelf (v w : X) : ¬ t.cross (v,d x.val) (w,d x.val) :=
      fun h => (t.law.disjoint _ _ h).2.2.2 rfl
    have self : count t (z i) (d x.val) (a i) (d x.val) (a i) = 0 := by
      simp only [count,no (noSelf _ _),add_zero]
    rw [← sum_erase_add _ _ (mem_univ x),self,add_zero]
    simpa [card_erase_of_mem] using sum_le_sum (s := univ.erase x)
      (fun y _ => within_le t ac (z i) (d x.val) (a i) (d y.val))
  simpa [smul_eq_mul] using sum_le_sum row

def representatives (w : I → ℕ) (D : I → X) :=
  Bundle.tally w (fun i j => legs t (z i) (D i) (a i) (z j) (D j) (a j))

def sourceScore (K : ℕ) (w : I → ℕ) (D : I → X) :=
  2 * (K * (∑ i, w i * ∑ j, contacts t src (z i) D a i j) + Split.score src t.cross)

include ac in
theorem choice (w : I → ℕ) (kp : 0 < K) (pos : ∀ i, 0 < w i)
    (sizes : ∀ i, mass g i = K * w i) :
    ∃ r : ∀ i, Fiber g i, let D := fun i => d (r i).val
      joint t src g z a d ≤ withinCap g + K^2 * representatives t z a w D +
        sourceScore t src z a K w D := by
  letI nonempty : ∀ i, Nonempty (Fiber g i) := fun i =>
    Fintype.card_pos_iff.mp (show 0 < mass g i by rw [sizes]; exact Nat.mul_pos kp (pos i))
  let f := pair t g z a d
  let A := fun i (x : Fiber g i) => interaction t src g z a d x.val
  let B := fun i j (x : Fiber g i) (y : Fiber g j) => f x.val y.val
  obtain ⟨r,hr⟩ := Bundle.exists_sample A B (2 * Split.score src t.cross + Bundle.diagonal g f)
  refine ⟨r,?_⟩
  rw [joint,Bundle.regroup g]
  apply hr.trans
  rw [Bundle.scaled A B sizes]
  have fiber (i : I) : g (r i).val = i := (r i).property
  simp only [A,B,f,pair,interaction,contacts,Function.comp_apply,fiber,representatives,
    sourceScore, mul_left_comm (w _) 2,← mul_sum]
  have diag := diagonal_le t ac g z a d
  linarith only [diag]

end MRCN.Planar.TurnFan
