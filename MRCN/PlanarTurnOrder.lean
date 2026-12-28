import MRCN.PlanarTurnCharge

/-! # The displayed source total dominates a saturated abstract tuple -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Planar.TurnFan
open Split Finset Bundle
variable {X : Type} {L r K : ℕ} (t : Turns X) (ac : t.Acyclic)
  (s : Fin L → Fin r) (z u : X) (d a : Fin (L+1) → X) (e b : Fin (r+1) → X)

def sources (i : Fin L) : Pair X := (a i.succ,b (s i).castSucc)

def Opposite : Prop := ∀ i j,
  t.cross (z,d i) (u,e j) ∧ t.cross (z,d i) (b j,e j) ∧
  t.cross (a i,d i) (u,e j) ∧ t.cross (a i,d i) (b j,e j)

def Ordinary {n : ℕ} (center : X) (interior terminal : Fin n → X) : Prop :=
  (∃ c, ∀ i, t.side (terminal i) (interior i) center = c) ∧
  ∀ i j, i ≠ j → count t center (interior i) (terminal i) (interior j) (terminal j) = 2

include ac in
theorem orders
    (A : Ordinary t z (fun i : Fin L => d i.succ) (fun i => a i.succ))
    (B : Ordinary t u (fun j : Fin r => e j.castSucc) (fun j => b j.castSucc))
    (opp : Opposite t z u d a e b) :
    ∃ π σ,
      (∀ i j, t.cross (sources s a b j) (a i,d i) → permitA π i j) ∧
      (∀ k j, t.cross (sources s a b j) (b k,e k) → permitB s σ k j) := by
  obtain ⟨⟨_,sa⟩,pa⟩ := A
  obtain ⟨⟨_,sb⟩,pb⟩ := B
  obtain ⟨π,ha⟩ := mixed_order t ac (b := b) (f := e) sa pa
    (fun i => (opp i.succ (Fin.last r)).1) (fun i => (opp i.succ (Fin.last r)).2.2.1)
    (fun i j => (opp i.succ j).2.2)
  obtain ⟨τ,hb⟩ := mixed_order t ac (b := a) (f := d) sb pb
    (fun j => (t.law.symm _ _).mp (opp 0 j.castSucc).1)
    (fun j => (t.law.symm _ _).mp (opp 0 j.castSucc).2.1)
    (fun j i => ⟨(t.law.symm _ _).mp (opp i j.castSucc).2.1,
      (t.law.symm _ _).mp (opp i j.castSucc).2.2.2⟩)
  refine ⟨π,τ.trans Fin.revPerm,?_,?_⟩
  · intro i j h
    cases i using Fin.cases with
    | zero => trivial
    | succ i => exact ha i j (s j).castSucc ((t.law.symm _ _).mp h)
  · intro k j h
    cases k using Fin.lastCases with
    | last => simp [permitB]
    | cast k =>
      have lt := hb k (s j) j.succ ((t.law.symm _ _).mp (flip t h))
      have := (τ k).isLt
      have := (τ (s j)).isLt
      simp [permitB,Fin.val_rev]
      omega

include ac in
theorem source_agreement (π : Equiv.Perm (Fin L)) (σ : Equiv.Perm (Fin r))
    (opp : Opposite t z u d a e b)
    (sorted : ∀ i j, i.val < j.val → (π i).val < (π j).val)
    (ha : Complete t (sources s a b) z d a (permitA π))
    (hb : Complete t (sources s a b) u e b (permitB s σ)) :
    Split.score (sources s a b) t.cross ≤ AG (fun i => (σ (s i)).val) := by
  apply pairs_agree
  intro i j ij hit
  rcases lt_trichotomy (σ (s i)).val (σ (s j)).val with h|h|h
  · exact h
  · have same := σ.injective (Fin.ext h)
    exact ((t.law.disjoint _ _ hit).2.2.2 (congrArg (fun k : Fin r => b k.castSucc) same)).elim
  · have left := (ha i.succ j).2 (by simpa [permitA] using sorted i j ij)
    have right := (hb (s i).castSucc j).2 (by simpa [permitB] using h)
    exact (exclude_inversion t ac (opp j.succ (s j).castSucc).2.2.2
      (ha j.succ j).1 (ha i.succ j).1 (hb (s j).castSucc j).1 (hb (s i).castSucc j).1
      left right ((t.law.symm _ _).mp hit)).elim

private theorem absorb {m bound p q : ℕ} (large : L.choose 2 < K)
    (le : m ≤ bound) (cap : p ≤ L.choose 2) (eq : m = bound → p ≤ q) :
    K * m + p ≤ K * bound + q := by
  rcases le.eq_or_lt with h|h
  · rw [h]; exact Nat.add_le_add_left (eq h) _
  · have loss := Nat.mul_le_mul_left K (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at loss
    omega

/-- The common scale multiplies mixed counts, never source–source pairs. -/
def sourceTotal (K : ℕ) (w : Fin (L+1) → ℕ) :=
  2 * (K * (mixed t (sources s a b) w z d a + mixed t (sources s a b) symbolWeight u e b)
    + Split.score (sources s a b) t.cross)

include ac in
theorem source_order (w : Fin (L+1) → ℕ) (weights : ∀ i : Fin L, w i.succ = L - i.val)
    (pos : ∀ i, 0 < w i) (large : L.choose 2 < K)
    (A : Ordinary t z (fun i : Fin L => d i.succ) (fun i => a i.succ))
    (B : Ordinary t u (fun j : Fin r => e j.castSucc) (fun j => b j.castSucc))
    (opp : Opposite t z u d a e b) :
    ∃ σ, sourceTotal t s z u d a e b K w ≤ sourceCap s K w σ := by
  obtain ⟨π,σ,pa,pb⟩ := orders t ac s z u d a e b A B opp
  obtain ⟨la,ea⟩ := charge t _ w z d a _ pos pa
  obtain ⟨lb,eb⟩ := charge t _ _ u e b _ symbol_pos pb
  rw [budgetA π w weights] at la ea
  rw [budgetB] at lb eb
  obtain ⟨le,sorted⟩ := triangular_le π
  let upper := L * (∑ i, w i) + (w 0 * L + triangular (Equiv.refl (Fin L))) +
    (L * (∑ j : Fin (r+1), symbolWeight j) + symbolCap s σ)
  have h := absorb (bound := upper) (m := mixed t (sources s a b) w z d a +
      mixed t (sources s a b) symbolWeight u e b)
    (q := AG (fun i => (σ (s i)).val)) large (by unfold upper; omega)
    (pairs_le t (sources s a b)) (by
      intro eq
      unfold upper at eq
      exact source_agreement t ac s z u d a e b π σ opp (sorted (by omega))
        (ea (by omega)) (eb (by omega)))
  refine ⟨σ,(Nat.mul_le_mul_left 2 h).trans_eq ?_⟩
  unfold upper sourceCap
  ring

end MRCN.Planar.TurnFan
