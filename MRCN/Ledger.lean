import MRCN.Bill
set_option autoImplicit false
noncomputable section
namespace MRCN.Weighted
open Record Bypass Finset
variable {I V : Type} [Fintype I] [Fintype V] {D : Source.Raw I V} {h : ℕ}

def threshold (D : Source.Raw I V) (h : ℕ) :=
  reference (table D) (fee D h) - risk h

theorem additive (sz : Source.LinearSize D h) (layout : Layout (Source.rawSheet D) h)
    (d : Node I V → Pt) (high : threshold D h ≤ score (graph (table D)) (weights (table D) (fee D h)) d)
    (bits : ℕ) (grid : Grid d bits) :
    2^((7*2^h)/8) < 22+48*bits := by
  let w := fee D h
  have cost : (∑ i, charge (table D) w d i) ≤ 2*risk h := by
    unfold threshold at high
    unfold w
    linarith only [high,deficit (table D) (fee D h) d,residual_cap D sz]
  have prot : ∀ i, D.owner i = none → seen (table D) d i := by
    apply pay_protected D d w
    intro i e
    apply cost.trans_lt
    simp only [w,fee,e,load,unitFee,risk,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    linarith only [show 0 < ((2:ℝ)^h)^2 by positivity]
  have spent := (pay_ordinary D d w (h:=h) (by
    intro i v e; simp [w,fee,e,load])).trans cost
  have small : 16*(loss h (gone D d):ℝ) ≤ (2:ℝ)^h := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*(10:ℝ)^10*2^h by positivity)
    simp only [risk,unitFee,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at spent
    linarith only [spent]
  have bound : 16*loss h (gone D d) ≤ 2^h := by exact_mod_cast small
  have e : 0 < (2:ℕ)^h := Nat.pow_pos (by decide)
  obtain ⟨r⟩ := decode D d grid prot
  have t := Cells.program_bits bits (assemble layout r) (by omega)
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) t

theorem order (sz : Source.LinearSize D h) :
    2^h ≤ Fintype.card (Node I V) ∧ Fintype.card (Node I V) ≤ 50000*2^h ∧
      Fintype.card (Label (table D)) ≤ 60000*2^h := by
  have lo : 2^h ≤ Fintype.card I := by exact_mod_cast sz.rows
  have hi : Fintype.card I ≤ 10000*2^h := by exact_mod_cast sz.upper
  have labs : Fintype.card V ≤ 10000*2^h := by exact_mod_cast sz.labels
  have r : (∑ i, ((table D i).R.card:ℝ)) ≤ 10000*2^h := (gamma D).trans sz.signs
  have cap : (∑ i, (table D i).R.card) ≤ 10000*2^h := by exact_mod_cast r
  rw [vertices,edges]
  omega

theorem max_weight (sz : Source.LinearSize D h) (e : Label (table D)) :
    0 < weights (table D) (fee D h) e ∧
    weights (table D) (fee D h) e ≤ 10^12*Fintype.card (Node I V)^2 := by
  refine ⟨positive _ _ (fun i => (fees D h i).1) e,?_⟩
  have big := Nat.pow_le_pow_left (order sz).1 2
  cases e with
  | inl i =>
    change fee D h i ≤ _
    have k := (fees D h i).2
    omega
  | inr j =>
    have u := summand (fun t => (rate (table D) t:ℝ)) (fun t => Nat.cast_nonneg _) (mem_univ j)
    dsimp only at u
    have a : rate (table D) j ≤ 10^5*(2:ℕ)^h := by exact_mod_cast u.trans (light_cap D sz)
    change rate (table D) j ≤ _
    have t : 2^h ≤ ((2:ℕ)^h)^2 := Nat.le_self_pow (by decide) _
    omega
end MRCN.Weighted
