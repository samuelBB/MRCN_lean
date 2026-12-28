import MRCN.PlanarTurnJoint

/-! # A common upper bound for every representative tuple -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Planar.TurnFan
open Split Finset
open Bundle (ceiling limit symbolWeight symbol_pos symbol_heavy sourceCap)
variable {X : Type} {L r K : ℕ} (t : Turns X) (ac : t.Acyclic)

theorem source_strict {I : Type} [Fintype I] (src : Fin L → Pair X)
    (z a : I → X) (w : I → ℕ) (D : I → X)
    (large : 2 * L * (∑ i, w i) + L.choose 2 < K) :
    sourceScore t src z a K w D < 2 * K^2 := by
  have each (i : I) (_ : i ∈ univ) : w i * (∑ j, contacts t src (z i) D a i j) ≤
      w i * (2 * L) := by
    apply Nat.mul_le_mul_left
    have h (j : Fin L) (_ : j ∈ univ) : contacts t src (z i) D a i j ≤ 2 :=
      Nat.add_le_add (unit _) (unit _)
    simpa [smul_eq_mul,mul_comm] using sum_le_sum h
  have h := sum_le_sum each
  rw [← sum_mul] at h
  have kp : 1 ≤ K := by omega
  have room := Nat.mul_lt_mul_of_pos_left large kp
  have lift := Nat.mul_le_mul_right (L.choose 2) kp
  unfold sourceScore
  nlinarith only [Nat.mul_le_mul_left K h,room,lift,pairs_le t src]

variable (s : Fin L → Fin r) (z u : X) (a : Fin (L+1) → X) (b : Fin (r+1) → X)
  (w : Fin (L+1) → ℕ) (D : Fin (L+1) ⊕ Fin (r+1) → X)

def center {I J : Type} : I ⊕ J → X := Sum.elim (fun _ => z) (fun _ => u)

theorem rep_eq :
    representatives t (center z u) (Sum.elim a b) (Sum.elim w symbolWeight) D =
      fanScore t w z (D ∘ Sum.inl) a + fanScore t symbolWeight u (D ∘ Sum.inr) b +
        2 * across t w z (D ∘ Sum.inl) a symbolWeight u (D ∘ Sum.inr) b := by
  have rev (j : Fin (r+1)) (i : Fin (L+1)) :
      symbolWeight j * w i * legs t u (D (.inr j)) (b j) z (D (.inl i)) (a i) =
      w i * symbolWeight j * legs t z (D (.inl i)) (a i) u (D (.inr j)) (b j) := by
    rw [mul_comm (symbolWeight j),legs_swap]
  simp only [representatives,Bundle.tally,Fintype.sum_sum_type,center,Sum.elim_inl,
    Sum.elim_inr,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,if_false,
    legs_same,rev,sum_add_distrib,fanScore,across,two_mul,Function.comp_apply]
  rw [sum_comm (f := fun j i => w i * symbolWeight j *
    legs t z (D (.inl i)) (a i) u (D (.inr j)) (b j))]
  ac_rfl

include ac in
theorem representative_bound (weights : ∀ i : Fin L, w i.succ = L - i.val)
    (pw : ∀ i, 0 < w i) (hw : (∑ i, w i) < 2 * w 0)
    (large : 2 * L * ((∑ i, w i) + ∑ j : Fin (r+1), symbolWeight j) + L.choose 2 < K) :
    ∃ σ, K^2 * representatives t (center z u) (Sum.elim a b) (Sum.elim w symbolWeight) D +
      sourceScore t (sources s a b) (center z u) (Sum.elim a b) K (Sum.elim w symbolWeight) D ≤
      K^2 * ceiling w symbolWeight 0 (Fin.last r) + sourceCap s K w σ := by
  let d := D ∘ Sum.inl
  let e := D ∘ Sum.inr
  let R := fanScore t w z d a + fanScore t symbolWeight u e b +
    2 * across t w z d a symbolWeight u e b
  have small := source_strict t (sources s a b) (center z u) (Sum.elim a b)
    (Sum.elim w symbolWeight) D (K := K)
    (by simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using large)
  rw [rep_eq]
  have lose (loss : R + 2 ≤ ceiling w symbolWeight 0 (Fin.last r)) :
      K^2 * R + sourceScore t (sources s a b) (center z u) (Sum.elim a b) K
        (Sum.elim w symbolWeight) D ≤ K^2 * ceiling w symbolWeight 0 (Fin.last r) +
          sourceCap s K w (Equiv.refl _) := by
    have h := Nat.mul_le_mul_left (K^2) loss
    rw [mul_add,mul_comm _ 2] at h
    omega
  obtain ⟨la,sa⟩ := fan_bound t ac w z d a 0 pw hw
  obtain ⟨lb,sb⟩ := fan_bound t ac symbolWeight u e b (Fin.last r) symbol_pos (symbol_heavy r)
  obtain ⟨lc,sc⟩ := across_bound t w z d a symbolWeight u e b pw symbol_pos
  by_cases ha : fanScore t w z d a = limit w 0
  · by_cases hb : fanScore t symbolWeight u e b = limit symbolWeight (Fin.last r)
    · rcases lc.eq_or_lt with hc|hc
      · have A := sa ha Fin.succ (Fin.succ_injective L) (fun i => Fin.succ_ne_zero i)
        have B := sb hb Fin.castSucc (Fin.castSucc_injective r) (fun j => Fin.castSucc_ne_last j)
        obtain ⟨σ,h⟩ := source_order t ac s z u d a e b w weights pw
          (show L.choose 2 < K by omega) A B (fun i j => four_hits t z u (sc hc i j))
        have eq : R = ceiling w symbolWeight 0 (Fin.last r) := by
          unfold R
          rw [ha,hb,hc]
          rfl
        refine ⟨σ,Nat.add_le_add (Nat.mul_le_mul_left _ eq.le) ?_⟩
        rw [sourceScore,Fintype.sum_sum_type]
        exact h
      · exact ⟨_,lose (by unfold R ceiling; omega)⟩
    · have := fan_gap t ac symbolWeight u e b _ symbol_pos (symbol_heavy r) hb
      exact ⟨_,lose (by unfold R ceiling; omega)⟩
  · have := fan_gap t ac w z d a _ pw hw ha
    exact ⟨_,lose (by unfold R ceiling; omega)⟩

end MRCN.Planar.TurnFan
