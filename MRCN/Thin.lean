import MRCN.Simultaneous
set_option autoImplicit false
noncomputable section
namespace MRCN.Template
open Finset Slots Bypass
open scoped Classical

theorem ordered_sample {m : ℕ} (s : Finset (Fin m)) (n : ℕ) (many : n ≤ s.card) :
    ∃ f : Fin n → Fin m, StrictMono f ∧ ∀ i, f i ∈ s := by
  induction n generalizing s with
  | zero =>
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨x,xs,first⟩ := exists_min_image s Fin.val (card_pos.mp (by omega))
    obtain ⟨g,hg,inG⟩ := ih (s.erase x) (by rw [card_erase_of_mem xs];omega)
    let f : Fin (n+1) → Fin m := Fin.cons x g
    refine ⟨f,?_,?_⟩
    · intro i j e
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (lt_irrefl _ e).elim
        | succ j =>
          obtain ⟨ne,mem⟩ := mem_erase.mp (inG j)
          have t : x < g j := lt_of_le_of_ne (show x ≤ g j from first _ mem) ne.symm
          simpa [f] using t
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (Nat.not_lt_zero _ e).elim
        | succ j => simpa [f] using hg (Fin.succ_lt_succ_iff.mp e)
    · intro i
      cases i using Fin.cases with
      | zero => simpa [f] using xs
      | succ i => simpa [f] using (mem_erase.mp (inG i)).2

theorem thin {K : Type} [Fintype K] {m n : ℕ} (c : Fin m → K)
    (big : Fintype.card K * n < m) :
    ∃ f : Fin n → Fin m, StrictMono f ∧ ∀ i j, c (f i) = c (f j) := by
  have a : ∃ k, n ≤ (univ.filter fun i => c i = k).card := by
    by_contra! h
    have u := sum_le_sum (s:=univ) fun k _ => (h k).le
    rw [sum_card_fiberwise_eq_card_filter univ univ c, sum_const] at u
    simp at u
    omega
  obtain ⟨k,hk⟩ := a
  obtain ⟨f,hf,inside⟩ := ordered_sample _ _ hk
  exact ⟨f,hf,fun i j => (mem_filter.mp (inside i)).2.trans (mem_filter.mp (inside j)).2.symm⟩
end MRCN.Template
