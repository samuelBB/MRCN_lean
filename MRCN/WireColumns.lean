import MRCN.WireTable

/-! # Choosing columns enclosing every crossing
Order the vertex abscissae and put two additional samples strictly outside
all vertices and meetings. No ordering of simultaneous meetings is needed.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace MRCN.Split.Pseudolinear.Wire
open Finset
variable {n : ℕ} (M : XCross (Fin n))

structure Grid where
  x : ℕ → ℝ
  index : Fin n → ℕ
  inside : ∀ a, 0 < index a ∧ index a ≤ n
  locate : ∀ a, x (index a) = (M.pt a).1
  inc : ∀ i j, i < j → j < n+2 → x i < x j
  span : ∀ e f, M.fn e ≠ M.fn f → ∃ z s : ℝ,
    x 0 < z ∧ z < x (n+1) ∧ M.fn e z = M.fn f z ∧
      ∀ t, t ≠ z → 0 < s * (t-z) * (M.fn f t - M.fn e t)

private theorem envelope {A : Type} [Fintype A] (f : A → ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ a, |f a| < b := by
  refine ⟨(∑ a, |f a|) + 1,by positivity,fun a => ?_⟩
  exact lt_add_of_le_of_pos (single_le_sum (f:=fun i => |f i|) (fun _ _ => abs_nonneg _)
    (mem_univ a)) zero_lt_one

private theorem sort {A : Type} [Fintype A] (card : Fintype.card A = n)
    (f : A → ℝ) (inj : Function.Injective f) :
    ∃ order : A ≃ Fin n, ∀ a b, (order a).val < (order b).val → f a < f b := by
  letI : LinearOrder A := LinearOrder.lift' f inj
  let o := (Fintype.orderIsoFinOfCardEq A card).symm
  exact ⟨o.toEquiv,fun _ _ h => o.lt_iff_lt.mp h⟩

theorem grid_exists : Nonempty (Grid M) := by
  classical
  have pair (e f : Row n) : ∃ z s : ℝ, M.fn e ≠ M.fn f →
      M.fn e z = M.fn f z ∧ ∀ t, t ≠ z → 0 < s * (t-z) * (M.fn f t - M.fn e t) := by
    by_cases h : M.fn e = M.fn f
    · exact ⟨0,0,fun bad => (bad h).elim⟩
    obtain ⟨z,s,w⟩ := M.cross _ _ h
    exact ⟨z,s,fun _ => w⟩
  choose z s cross using pair
  obtain ⟨B,pos,bound⟩ := envelope (Sum.elim (fun a => (M.pt a).1)
    (fun p : Row n × Row n => z p.1 p.2))
  obtain ⟨order,sorted⟩ := sort (Fintype.card_fin n) (fun a => (M.pt a).1) M.x_inj
  let idx := fun a => (order a).val + 1
  have inside (a) : 0 < idx a ∧ idx a ≤ n := ⟨Nat.succ_pos _,(order a).isLt⟩
  let x := fun i : ℕ => if i = 0 then -B else
    if h : i-1 < n then (M.pt (order.symm ⟨i-1,h⟩)).1 else B
  have x0 : x 0 = -B := by simp [x]
  have xN : x (n+1) = B := by simp [x]
  have locate (a) : x (idx a) = (M.pt a).1 := by
    simp [x,idx,(order a).isLt]
  have mid (i : ℕ) (hi : 0 < i) (hn : i ≤ n) : ∃ a, idx a = i := by
    refine ⟨order.symm ⟨i-1,by omega⟩,?_⟩
    simp [idx, Nat.sub_add_cancel hi]
  have small (a) : -B < (M.pt a).1 ∧ (M.pt a).1 < B := abs_lt.mp (bound (.inl a))
  refine ⟨⟨x,idx,inside,locate,?_,?_⟩⟩
  · intro i j ij hj
    by_cases l : i = 0
    · subst i
      rw [x0]
      by_cases r : j = n+1
      · rw [r,xN]
        linarith
      obtain ⟨a,rfl⟩ := mid j ij (by omega)
      rw [locate]
      exact (small a).1
    obtain ⟨a,rfl⟩ := mid i (by omega) (by omega)
    rw [locate]
    by_cases r : j = n+1
    · rw [r,xN]
      exact (small a).2
    obtain ⟨b,rfl⟩ := mid j (by omega) (by omega)
    rw [locate]
    exact sorted a b (Nat.lt_of_succ_lt_succ ij)
  · intro e f ne
    have h : -B < z e f ∧ z e f < B := abs_lt.mp (bound (.inr (e,f)))
    rw [x0,xN]
    exact ⟨z e f,s e f,h.1,h.2,cross e f ne⟩

end MRCN.Split.Pseudolinear.Wire
