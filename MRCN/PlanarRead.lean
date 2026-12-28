import MRCN.PlanarGraphForce

/-! # Reading the source orders directly from convex terminal chords (Theorem 3.7)

Cut the terminal order at any opposite terminal, including a dummy.
When all terminal chords cross, the sign of an opposite terminal is
constant along a fan. It determines which direction to read the cut.
-/
set_option autoImplicit false
namespace MRCN.Planar.Bundle
open Finset Split

theorem crossed {a b c d : ℕ} (h : crossRanks a b c d = true) :
    ccwRanks a b c ≠ ccwRanks c d a ∧ ccwRanks a b c = ccwRanks c d b ∧
      ccwRanks a b c ≠ ccwRanks a b d ∧ a ≠ c := by
  simp only [crossRanks,Bool.and_eq_true,Bool.or_eq_true,ccwRanks,decide_eq_true_eq] at h
  simp only [ccwRanks,ne_eq,decide_eq_decide]
  omega

private theorem between_sign {a d b c : ℕ}
    (ne : a ≠ b) (db : d ≠ b) (ac : a ≠ c) (dc : d ≠ c)
    (side : ccwRanks a d b ≠ ccwRanks a d c) :
    ccwRanks a b c = ccwRanks a d c := by
  simp only [ccwRanks,ne_eq,decide_eq_decide] at side ⊢
  omega

private theorem sort_key {X : Type} [Fintype X] {n : ℕ} (card : Fintype.card X = n)
    (k : X → ℕ) (ki : Function.Injective k) :
    ∃ σ : X ≃ Fin n, ∀ i j, (σ i).val < (σ j).val ↔ k i < k j := by
  letI : LinearOrder X := LinearOrder.lift' k ki
  let e := (Fintype.orderIsoFinOfCardEq X card).symm
  exact ⟨e.toEquiv, fun i j => e.lt_iff_lt (x := i) (y := j)⟩

private theorem cut_perm {n : ℕ} (v : Fin n → ℕ) (z : ℕ) (c : Bool)
    (inj : Function.Injective v) (away : ∀ i, v i ≠ z) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i j, i ≠ j →
      ((σ i).val < (σ j).val ↔ ccwRanks (v i) (v j) z = c) := by
  let M := ∑ i, v i
  let k := fun i => if z < v i then v i else M + 1 + v i
  have bound (i) : v i ≤ M := single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have ki : Function.Injective k := by
    intro i j h
    have := bound i
    have := bound j
    apply inj
    unfold k at h
    split_ifs at h <;> omega
  obtain ⟨σ,hσ⟩ := sort_key (Fintype.card_fin n) k ki
  have key (i j) : k i < k j ↔ ccwRanks (v i) (v j) z = true := by
    have := bound i
    have := bound j
    have := away i
    have := away j
    simp only [k,ccwRanks,decide_eq_true_eq]
    split_ifs <;> omega
  cases c with
  | true => exact ⟨σ,fun i j _ => (hσ i j).trans (key i j)⟩
  | false =>
    refine ⟨σ.trans Fin.revPerm,fun i j ne => ?_⟩
    have := (σ i).isLt
    have := (σ j).isLt
    have neq := Fin.val_injective.ne (σ.injective.ne ne)
    have h := (hσ i j).trans (key i j)
    simp only [Equiv.trans_apply,Fin.revPerm_apply,Fin.val_rev]
    cases he : ccwRanks (v i) (v j) z <;> simp [he] at h ⊢ <;> omega

/-- The reference terminal z may be a dummy, so either ordinary family
may be empty. The order also works for every other opposite terminal. -/
theorem read_fan {n : ℕ} (v d : Fin n → ℕ) (z : ℕ) (c : Bool)
    (pair : ∀ i j, i ≠ j → crossRanks (v i) (d i) (v j) (d j) = true)
    (away : ∀ i, v i ≠ z ∧ d i ≠ z) (side : ∀ i, ccwRanks (v i) (d i) z = c) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i j, i ≠ j →
      ∀ t, v i ≠ t → d i ≠ t → v j ≠ t → d j ≠ t →
      ccwRanks (v i) (d i) t = c → ccwRanks (v j) (d j) t = c →
      ((σ i).val < (σ j).val ↔ ccwRanks (v i) (d i) (v j) ≠ c) ∧
      ((σ i).val < (σ j).val ↔ ccwRanks (v i) (v j) t = c) := by
  have distinct (i j) (ne : i ≠ j) : v i ≠ v j ∧ d i ≠ v j := by
    have h := pair i j ne
    refine ⟨(crossed h).2.2.2, ?_⟩
    simp only [crossRanks,Bool.and_eq_true,Bool.or_eq_true,ccwRanks,decide_eq_true_eq] at h
    omega
  have inj : Function.Injective v := fun i j h => by
    by_contra ne
    exact (distinct i j ne).1 h
  have compare (i j) (ne : i ≠ j) (t) (vi : v i ≠ t) (di : d i ≠ t)
      (vj : v j ≠ t) (dj : d j ≠ t)
      (si : ccwRanks (v i) (d i) t = c) (sj : ccwRanks (v j) (d j) t = c) :
      ccwRanks (v i) (v j) t = c ↔ ccwRanks (v i) (d i) (v j) ≠ c := by
    obtain ⟨a,b⟩ := distinct i j ne
    obtain ⟨a',b'⟩ := distinct j i ne.symm
    have opp := (crossed (pair i j ne)).1
    have rev : ccwRanks (v i) (v j) t ≠ ccwRanks (v j) (v i) t := by
      simp only [ccwRanks,ne_eq,decide_eq_decide]; omega
    constructor
    · intro h bad
      have eq := between_sign a' b' vj dj (by rw [sj,← bad]; exact opp.symm)
      exact rev (h.trans (sj.symm.trans eq.symm))
    · intro h
      exact (between_sign a b vi di (by rwa [si])).trans si
  obtain ⟨σ,ord⟩ := cut_perm v z c inj (fun i => (away i).1)
  refine ⟨σ,fun i j ne t vi di vj dj si sj => ?_⟩
  have h := (ord i j ne).trans (compare i j ne z (away i).1 (away i).2
    (away j).1 (away j).2 (side i) (side j))
  exact ⟨h,h.trans (compare i j ne t vi di vj dj si sj).symm⟩

end MRCN.Planar.Bundle
