import MRCN.RingelWiring
import MRCN.CrossChart

/-! # Single crossings visible in a finite sequence of columns
Two distinct wires reverse order between the outer columns. They may be
equal at one interior column, or exchange order in an open strip.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace MRCN.Split.Pseudolinear.Wire
open Ringel

def falls (N : ℕ) (u v : ℕ → ℕ) : Prop :=
  ∃ k < N+1, 0 < k ∧ (v k < u k ∨ (v k = u k ∧ k < N)) ∧
    ∀ i < N+1, (i < k → u i < v i) ∧ (k < i → v i < u i)

def profile (N : ℕ) (u v : ℕ → ℕ) :=
  (∀ i < N+1, u i = v i) ∨ falls N u v ∨ falls N v u

instance (N : ℕ) (u v : ℕ → ℕ) : Decidable (falls N u v) := by
  unfold falls
  infer_instance

instance (N : ℕ) (u v : ℕ → ℕ) : Decidable (profile N u v) := by
  unfold profile
  infer_instance

noncomputable section

private theorem node_cross (a : ℕ → ℝ) {N k : ℕ} (lo : 0 < k) (hi : k < N)
    (left : ∀ i < k, 0 < a i) (zero : a k = 0)
    (right : ∀ i, k < i → i ≤ N → a i < 0) :
    ∀ x : ℝ, x ≠ k → 0 < -(1:ℝ) * (x - k) * pl a N x := by
  intro x hx
  have hk : (0:ℝ) < k := by exact_mod_cast lo
  have hn : (k:ℝ) < N := by exact_mod_cast hi
  by_cases l : x ≤ 0
  · rw [pl_left _ _ l]
    exact mul_pos (by linarith) (left _ lo)
  by_cases r : (N:ℝ) ≤ x
  · rw [pl_right _ _ r]
    exact mul_pos_of_neg_of_neg (by linarith) (right _ hi le_rfl)
  obtain ⟨i,ii,low,high⟩ := seg_of_mem (lo.trans hi) (not_le.mp l).le (not_le.mp r).le
  rcases lt_or_gt_of_ne hx with h|h
  · apply mul_pos (by linarith)
    have ik : i < k := by exact_mod_cast low.trans_lt h
    rcases lt_or_eq_of_le (show i+1 ≤ k from ik) with q|q
    · simpa using pl_pos_seg a ii low high 1 (by simpa using left i ik) (by simpa using left _ q)
    · subst k
      rw [pl_seg a ii low high,zero]
      push_cast at h
      nlinarith only [mul_pos (left i ik) (sub_pos.mpr h)]
  · apply mul_pos_of_neg_of_neg (by linarith)
    have ki : k ≤ i := by
      have : (k:ℝ) < i+1 := h.trans_le high
      exact Nat.le_of_lt_succ (by exact_mod_cast this)
    rcases lt_or_eq_of_le ki with q|q
    · have := pl_pos_seg a ii low high (-1) (by linarith [right i q ii.le])
        (by linarith [right (i+1) (by omega) ii])
      linarith
    · subst i
      rw [pl_seg a ii low high,zero]
      simpa using mul_neg_of_neg_of_pos (right (k+1) (by omega) hi) (sub_pos.mpr h)

def interp (N : ℕ) (u : ℕ → ℕ) := pl (fun i => (u i : ℝ)) N

theorem sample {N i : ℕ} (u : ℕ → ℕ) (h : i ≤ N) : interp N u i = u i := pl_nat _ h

theorem congr_interp {N : ℕ} {u v : ℕ → ℕ} (h : ∀ i < N+1, u i = v i) :
    interp N u = interp N v := by
  ext x
  unfold interp
  rw [pl_apply,pl_apply,h 0 (by omega)]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  rw [h i (by omega),h (i+1) (by omega)]

private theorem falling {N : ℕ} {u v : ℕ → ℕ} (h : falls N u v) :
    ∃ z : ℝ, interp N u z = interp N v z ∧
      ∀ x, x ≠ z → 0 < -(1:ℝ) * (x-z) * (interp N v x - interp N u x) := by
  obtain ⟨k,hk,lo,atK,rel⟩ := h
  let a := fun i => (v i : ℝ) - u i
  have before (i : ℕ) (hi : i < k) : 0 < a i :=
    sub_pos.mpr (Nat.cast_lt.mpr ((rel i (by omega)).1 hi))
  have after (i : ℕ) (hi : k < i) (w : i ≤ N) : a i < 0 :=
    sub_neg.mpr (Nat.cast_lt.mpr ((rel i (by omega)).2 hi))
  have eq (x : ℝ) : interp N v x - interp N u x = pl a N x := pl_sub _ _ N x
  rcases atK with neg|⟨same,lt⟩
  · have b (i : ℕ) (p : i ≤ k-1) : 0 < (1:ℝ)*a i := by
      rw [one_mul]
      exact before _ (by omega)
    have c (i : ℕ) (p : k-1 < i) (q : i ≤ N) : 0 < -(1:ℝ)*a i := by
      rw [neg_one_mul,neg_pos]
      by_cases e : i = k
      · subst i
        exact sub_neg.mpr (Nat.cast_lt.mpr neg)
      exact after _ (by omega) q
    obtain ⟨z,_,_,zero,pos⟩ := pl_cross a (by omega : k-1 < N) 1 b c
    exact ⟨z,(sub_eq_zero.mp ((eq z).trans zero)).symm,fun x hx => by rw [eq]; exact pos x hx⟩
  · have zero : a k = 0 := by simp [a,same]
    exact ⟨k,by rw [sample _ lt.le,sample _ lt.le,same],
      fun x hx => by rw [eq]; exact node_cross a lo lt before zero after x hx⟩

theorem interpolate {N : ℕ} {u v : ℕ → ℕ} (h : profile N u v)
    (ne : interp N u ≠ interp N v) :
    ∃ z s : ℝ, interp N u z = interp N v z ∧
      ∀ x, x ≠ z → 0 < s * (x-z) * (interp N v x - interp N u x) := by
  rcases h with eq|h|h
  · exact (ne (congr_interp eq)).elim
  · obtain ⟨z,w,p⟩ := falling h
    exact ⟨z,-1,w,p⟩
  · obtain ⟨z,w,p⟩ := falling h
    exact ⟨z,1,w.symm,fun x hx => by linarith only [p x hx]⟩

end
end MRCN.Split.Pseudolinear.Wire
