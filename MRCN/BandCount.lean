import MRCN.CubicBand
set_option autoImplicit false
noncomputable section
namespace MRCN.Split
open Finset
open scoped Classical

theorem few {I : Type} [Fintype I] (P : I → Prop) {d : ℕ} (f : I → ℕ)
    (b : ∀ i, P i → f i < d)
    (inj : ∀ i j, P i → P j → f i = f j → i = j) :
    ∑ i, tick (P i) ≤ d := by
  let s := univ.filter P
  have h : ∑ i, tick (P i) = s.card := by
    simpa only [s,sum_const,smul_eq_mul,mul_one] using
      (sum_filter (s:=univ) (p:=P) (f:=fun _ => (1:ℕ))).symm
  rw [h]
  have j : Set.InjOn f s := fun i u k v e => inj i k (mem_filter.mp u).2 (mem_filter.mp v).2 e
  rw [← card_image_of_injOn j]
  apply le_trans _ (card_range d).le
  apply card_le_card
  intro x hx
  obtain ⟨i,u,rfl⟩ := mem_image.mp hx
  exact mem_range.mpr (b i (mem_filter.mp u).2)

namespace Band
variable {s : ℕ}

theorem wraps : (∑ i : Edges s, tick (bad i)) ≤ 1 := by
  apply few _ (fun _ => 0) (fun _ _ => Nat.zero_lt_one)
  intro i j a b _
  exact ext ((unusual i a).1.trans (unusual j b).1.symm)
    ((unusual i a).2.trans (unusual j b).2.symm)

theorem same_top (i : Edges s) : (∑ j, tick (top i = top j)) ≤ 3 := by
  apply few _ (fun j => (step j).val) (fun j _ => (step j).isLt)
  intro j k e f g
  exact ext (congrArg Fin.val (e.symm.trans f)) g

theorem same_bot (hs : 3 ≤ s) (i : Edges s) : (∑ j, tick (bot i = bot j)) ≤ 3 := by
  apply few _ (fun j => (step j).val) (fun j _ => (step j).isLt)
  intro j k e f g
  have h := congrArg Fin.val (e.symm.trans f)
  rw [bottom hs,bottom hs] at h
  apply ext _ g
  unfold raw at h;split_ifs at h <;> omega

theorem inversions : (∑ i : Edges s, ∑ j : Edges s, tick (flip i j)) ≤ s-1 := by
  let P (i : Edges s) := (top i).val < s-1 ∧ (step i).val = 2
  have b (i) : ∑ j, tick (flip i j) ≤ tick (P i) := by
    by_cases h : P i
    · rw [yes h]
      apply few _ (fun _ => 0) (fun _ _ => Nat.zero_lt_one)
      intro j k a c _
      exact ext (a.1.symm.trans c.1) (a.2.2.trans c.2.2.symm)
    · have u (j) : ¬flip i j := by
        intro e;apply h;exact ⟨by have := e.1;omega,e.2.1⟩
      simp only [no (u _),sum_const_zero,Nat.zero_le]
  apply (sum_le_sum (s:=univ) (fun i _ => b i)).trans
  exact few P (fun i => (top i).val) (fun i h => h.1)
    (fun _ _ a c e => ext e (a.2.trans c.2.symm))
end Band
end MRCN.Split
