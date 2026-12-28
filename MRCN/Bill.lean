import MRCN.Prices
set_option autoImplicit false
noncomputable section
namespace MRCN.Weighted
open Bypass Record Cells Finset
open scoped Classical
variable {I V : Type} [Fintype I] (D : Source.Raw I V) (d : Node I V → Pt)

def gone (v : ℕ) := decide (∃ i, D.owner i = some v ∧ ¬seen (table D) d i)

theorem decode {bts : ℕ} (grid : Grid d bts)
    (prot : ∀ i, D.owner i = none → seen (table D) d i) :
    Nonempty (Decoded (Source.rawSheet D) (2^bts) (gone D d)) := by
  have keep (i) (r : Ready (gone D d) (D.owner i)) : seen (table D) d i := by
    cases e : D.owner i with
    | none => exact prot i e
    | some v =>
      rw [e] at r
      change gone D d v = false at r
      by_contra bad
      have t : gone D d v = true := decide_eq_true (show
        ∃ j, D.owner j = some v ∧ ¬seen (table D) d j from ⟨i,e,bad⟩)
      exact Bool.noConfusion (r.symm.trans t)
  have small (v) : Small (2^bts) (d v) := rational_point (grid v).1 (grid v).2
  refine ⟨⟨support d,z d,?_,?_⟩⟩
  · intro i r
    have e := nonzero_end (keep i r).1.1
    apply backing (small (.inr (i,.inl false))) (small (.inr (i,.inl true)))
    intro t
    change det (a d i) (b d i) t = 0 ↔ (support d i).val t = 0
    simp only [support,oriented_value,mul_eq_zero,e,false_or]
  · rintro i r v _ ⟨hv,rfl⟩
    exact (exact_read (table D) d (keep i r)).2 v hv

variable {h : ℕ} (w : I → ℕ)

theorem pay_ordinary (hw : ∀ i v, D.owner i = some v → unitFee h*price h v ≤ w i) :
    (unitFee h:ℝ)*loss h (gone D d) ≤ ∑ i, charge (table D) w d i := by
  let f := charge (table D) w d
  have nn := charge_nn (table D) w d
  let g := fun v i => if D.owner i = some v then f i else 0
  have nn' (v i) : 0 ≤ g v i := by unfold g;split;exact nn i;exact le_rfl
  let s := range (last h+1)
  have col (i) : (∑ v ∈ s, g v i) ≤ f i := by
    cases e : D.owner i with
    | none => simpa [g,e,f] using nn i
    | some x =>
      simp only [g,e,Option.some.injEq,sum_ite_eq]
      split;exact le_rfl;exact nn i
  have row (v) : (unitFee h:ℝ)*((if gone D d v then price h v else 0 : ℕ):ℝ)
      ≤ ∑ i, g v i := by
    split
    · rename_i he
      obtain ⟨i,ei,hi⟩ := of_decide_eq_true he
      apply le_trans _ (summand (g v) (nn' v) (mem_univ i))
      simp only [g,ei,if_true,f,charge,if_neg hi]
      exact_mod_cast hw i v ei
    · simp only [Nat.cast_zero,mul_zero]
      exact sum_nonneg (fun i _ => nn' v i)
  have paid := sum_le_sum (s:=s) fun v _ => row v
  rw [← mul_sum,sum_comm] at paid
  unfold loss
  rw [← sum_charge,Nat.cast_sum]
  exact paid.trans (sum_le_sum fun i _ => col i)

theorem pay_protected (hw : ∀ i, D.owner i = none →
    (∑ j, charge (table D) w d j) < (w i : ℝ)) :
    ∀ i, D.owner i = none → seen (table D) d i := by
  intro i e
  by_contra bad
  have k := summand _ (charge_nn (table D) w d) (mem_univ i)
  rw [charge,if_neg bad] at k
  exact (hw i e).not_ge k
end MRCN.Weighted
