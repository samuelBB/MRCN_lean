import MRCN.ReadRows
import MRCN.Proper
set_option autoImplicit false
noncomputable section
namespace MRCN.Record
open Cells Height Bypass Graph Strip
variable {I V : Type} [Fintype I] (W : I → Row V) (p m : V)
  (owner : I → Option ℕ) (flip : I → Bool) (h : ℕ)

theorem charged (z : V → Pt) (layout : Layout (sheet W owner flip) h)
    (valid : ∀ i, Valid (W i) p m) (hf : Fits W)
    (B : ℝ) (bdef : B = budget (readers W)) (hb : 0 < B)
    (pr : Priced W h owner B) (threshold : target W - B ≤ score W z p m)
    (bits : ℕ) (bounded : Bounded W (2^bits)) :
    2^((7*2^h)/8) < 22+48*bits := by
  apply finite_precision W z p m h owner B bdef hb hf pr threshold bits
  intro prot low
  obtain ⟨D⟩ := decode_sheet W z p m owner flip valid bounded prot
  have pos : (0:ℕ) < 2^h := Nat.pow_pos (by decide)
  exact read_layout layout D (by omega)

def Grid {X : Type} (d : X → Pt) (bits : ℕ) :=
  ∀ v, small (2^bits) (d v).1 ∧ small (2^bits) (d v).2

omit [Fintype I] in
theorem fit_of_size (big : ∀ i, 8*((W i).R.card : ℝ) ≤ q (W i).k) : Fits W := by
  have small (i) : coeff (W i) ≤ 1/4 := by
    rw [coeff,div_le_iff₀ (qpos _)]
    linarith only [big i]
  intro i j _
  linarith only [small i,small j]

/-- No geometric reconstruction hypotheses. Given the discrete layout
and the pricing inequalities, any assignment reaching the additive
threshold forces a large numerator or denominator. -/
theorem drawing_bits (layout : Layout (sheet W owner flip) h)
    (valid : ∀ i, Valid (W i) p m) (big : ∀ i, 8*((W i).R.card : ℝ) ≤ q (W i).k)
    (B : ℝ) (bdef : B = budget (readers W)) (hb : 0 < B)
    (pr : Priced W h owner B) (d : Vertex W → Pt)
    (threshold : target W - B ≤ properCount W p m d)
    (bits : ℕ) (grid : Grid d bits) :
    2^((7*2^h)/8) < 22+48*bits := by
  let U := relabel W (fun i u => d (.inr ⟨i,true,u⟩)) (fun i u => d (.inr ⟨i,false,u⟩))
  rw [counted,unpack] at threshold
  apply charged U p m owner flip h (fun v => d (.inl v)) layout valid
    (fit_of_size W big) B bdef hb pr threshold bits
  intro i u
  exact ⟨rational_point (grid (.inr ⟨i,true,u⟩)).1 (grid (.inr ⟨i,true,u⟩)).2,
         rational_point (grid (.inr ⟨i,false,u⟩)).1 (grid (.inr ⟨i,false,u⟩)).2⟩

/-- Achievability for arbitrary unequal core sizes, using the same
proper segment count as drawing_bits. -/
theorem attainable [Fintype V] [Nonempty I] (valid : ∀ i, Valid (W i) p m)
    (source : ∃ z, Realizes W z) :
    ∃ d : Vertex W → Pt, gp d ∧ target W ≤ properCount W p m d := by
  obtain ⟨z,fit⟩ := source
  obtain ⟨A,B,w,y⟩ := construct W p m valid fit
  let U := relabel W A B
  have hh : target W ≤ count W p m (Graph.place U w) := by
    rw [← count_relabel W p m A B]
    exact y.trans_eq (ungroup U w p m).symm
  obtain ⟨d,hg,hd⟩ := general (ends W p m) (Graph.place U w)
  exact ⟨d,hg,by rw [counted];exact hh.trans hd⟩

/-- An explicit relative tolerance. Stating approximation against every
legal assignment avoids importing an extremum-existence principle. -/
theorem relative_bits [Fintype V] [Nonempty I] (layout : Layout (sheet W owner flip) h)
    (valid : ∀ i, Valid (W i) p m) (big : ∀ i, 8*((W i).R.card : ℝ) ≤ q (W i).k)
    (B : ℝ) (bdef : B = budget (readers W)) (hb : 0 < B)
    (pr : Priced W h owner B) (source : ∃ z, Realizes W z)
    (d : Vertex W → Pt) (δ : ℝ) (hd : δ ≤ 1) (small : δ * target W ≤ B)
    (near : ∀ d' : Vertex W → Pt, gp d' →
      (1-δ)*properCount W p m d' ≤ properCount W p m d)
    (bits : ℕ) (grid : Grid d bits) :
    2^((7*2^h)/8) < 22+48*bits := by
  obtain ⟨d',gg,ge⟩ := attainable W p m valid source
  apply drawing_bits W p m owner flip h layout valid big B bdef hb pr d _ bits grid
  linarith only [near d' gg,small,mul_le_mul_of_nonneg_left ge (sub_nonneg.mpr hd)]
end MRCN.Record
