import MRCN.SmallOrders

/-!
# Arbitrary convex fans (Theorem 3.7)

All arguments are ranks in the same cyclic order, with an arbitrary cut.
A path has center z, interior d and terminal v. We count each crossing
between two paths once. The center legs meet at z and cannot cross.
-/
set_option autoImplicit false
namespace MRCN.Planar.Bundle
open Split

def count (z d v e w : ℕ) : ℕ :=
  (crossRanks v d z e).toNat + (crossRanks w e z d).toNat +
    (crossRanks v d w e).toNat

private theorem signs {a b c d : ℕ} (h : crossRanks a b c d = true) :
    ccwRanks c d b = ccwRanks a b c ∧ ccwRanks a b d ≠ ccwRanks a b c ∧
      ccwRanks c d a ≠ ccwRanks a b c := by
  simp only [crossRanks, Bool.and_eq_true, Bool.or_eq_true, ccwRanks,
    decide_eq_true_eq] at h
  simp only [ccwRanks, ne_eq, decide_eq_decide]
  omega

private theorem incompatible {z d v e w : ℕ} (s : ccwRanks v d z = ccwRanks w e z)
    (h : crossRanks v d z e = true) (k : crossRanks w e z d = true) : False := by
  have eq := (signs h).1.trans (s.trans (signs k).1.symm)
  simp only [ccwRanks, decide_eq_decide] at eq
  simp only [crossRanks, Bool.and_eq_true, Bool.or_eq_true, ccwRanks,
    decide_eq_true_eq] at h
  omega

/-- Part (i), including the opposite-sign case. -/
theorem pair_le (z d v e w : ℕ) :
    count z d v e w ≤ 2 + (ccwRanks v d z != ccwRanks w e z).toNat := by
  unfold count
  by_cases s : ccwRanks v d z = ccwRanks w e z
  · simp only [s, bne_self_eq_false]
    cases h : crossRanks v d z e <;> cases k : crossRanks w e z d <;>
      cases crossRanks v d w e <;> first | decide | exact (incompatible s h k).elim
  · rw [bne_iff_ne.mpr s]
    cases crossRanks v d z e <;> cases crossRanks w e z d <;>
      cases crossRanks v d w e <;> decide

/-- Tight equal signs force a terminal crossing and exactly one mixed crossing. -/
theorem tight {z d v e w : ℕ} (s : ccwRanks v d z = ccwRanks w e z)
    (h : count z d v e w = 2) :
    crossRanks v d w e = true ∧ crossRanks v d z e ≠ crossRanks w e z d := by
  unfold count at h
  cases l : crossRanks v d z e <;> cases r : crossRanks w e z d <;>
    cases t : crossRanks v d w e <;> simp [l,r,t] at h ⊢
  exact (incompatible s l r).elim

/-- Two paths from the same bundle have at most one crossing. -/
theorem within_le (z d v e : ℕ) : count z d v e v ≤ 1 := by
  have no : crossRanks v d v e = false := by simp [crossRanks, ccwRanks]; omega
  have excl (l : crossRanks v d z e = true) (r : crossRanks v e z d = true) : False := by
    simp only [crossRanks, Bool.and_eq_true, Bool.or_eq_true, ccwRanks,
      decide_eq_true_eq] at l r
    omega
  unfold count
  rw [no]
  cases l : crossRanks v d z e <;> cases r : crossRanks v e z d <;>
    first | decide | exact (excl l r).elim

/-- The cut at z, read in the direction selected by the common sign. -/
def before (z : ℕ) (c : Bool) (d e : ℕ) : Prop :=
  d ≠ e ∧ ccwRanks z d e = c

private theorem rev {z d e : ℕ} (zd : z ≠ d) (ze : z ≠ e) (de : d ≠ e) :
    ccwRanks z d e ≠ ccwRanks z e d := by
  simp only [ccwRanks, ne_eq, decide_eq_decide]
  omega

theorem terminal_side {z d v e w : ℕ} {c : Bool}
    (zd : z ≠ d) (ze : z ≠ e) (de : d ≠ e)
    (s : ccwRanks v d z = c) (t : ccwRanks w e z = c)
    (h : count z d v e w = 2) :
    ccwRanks v d w = c ↔ before z c e d := by
  obtain ⟨tt, mix⟩ := tight (s.trans t.symm) h
  have opp := rev zd ze de
  have ⟨_, a, b⟩ := signs tt
  unfold before
  by_cases l : crossRanks v d z e = true
  · have ⟨p,q,_⟩ := signs l
    cases hx : ccwRanks v d e <;> grind
  · have r : crossRanks w e z d = true := by grind
    have ⟨p,q,_⟩ := signs r
    grind

/-- Part (ii) for arbitrary convex ranks. No transversal is needed here. -/
theorem order {I : Type} {z : ℕ} {d v : I → ℕ} {c : Bool}
    (inj : Function.Injective d) (away : ∀ i, z ≠ d i)
    (sign : ∀ i, ccwRanks (v i) (d i) z = c)
    (sat : ∀ i j, i ≠ j → count z (d i) (v i) (d j) (v j) = 2) :
    ∃ lt : I → I → Prop, IsStrictTotalOrder I lt ∧
      ∀ i j, i ≠ j → (ccwRanks (v i) (d i) (v j) = c ↔ lt j i) := by
  refine ⟨fun i j => before z c (d i) (d j), ?_, fun i j ne =>
    terminal_side (away i) (away j) (inj.ne ne) (sign i) (sign j) (sat i j ne)⟩
  refine { irrefl := ?_, trans := ?_, trichotomous := ?_ }
  · intro i j
    by_cases eq : i = j
    · exact Or.inr (Or.inl eq)
    have ne := inj.ne eq
    have opp := rev (away i) (away j) ne
    simp only [before]
    cases c <;> grind
  · exact fun i h => h.1 rfl
  · intro i j k
    have ai := away i
    have aj := away j
    have ak := away k
    cases c <;> simp [before, ccwRanks] <;> omega

end MRCN.Planar.Bundle
