import MRCN.SourceBound
set_option autoImplicit false
noncomputable section
namespace MRCN.Source
open Bypass Size Finset

/-- Arithmetic of the original and reduced certificates. Assumes the
block-by-block multiplicities, not a mechanized enumeration of wiring. -/
theorem tally (m a : ℕ) :
    4*(8+4*m)+a+1+4 = 16*m+a+37 ∧
    11*(8+4*m)+2*m+4 = 46*m+92 ∧
    44*(8+4*m)+576+432*m+10*m+20+144+36*m+36*a = 654*m+36*a+1092 ∧
    9*(8+4*m)+2*m+4 = 38*m+76 ∧
    36*(8+4*m)+576+432*m+10*m+20+144+36*m+36*a = 622*m+36*a+1028 := by
  omega

/-- Both tables satisfy these bounds. V already includes the two reserved
labels; the bound on the number of prescribed signs excludes both poles. -/
theorem linear_from_counts {I V : Type} [Fintype I] [Fintype V] {D : Raw I V} {h m a : ℕ}
    (hm : m = last h+1) (ha : a ≤ 2*m) (loads : Loads D.owner h)
    (rows : Fintype.card I = 16*m+a+37)
    (labels : Fintype.card V ≤ 46*m+94)
    (inc : (∑ i, (D.used i).card) ≤ 654*m+36*a+1092) :
    LinearSize D h := by
  have eq := vertex_count h
  have p : (0:ℕ) < 2^h := Nat.pow_pos (by decide)
  have lo : 2^h ≤ Fintype.card I := by omega
  have hi : Fintype.card I ≤ 10000*2^h := by omega
  have hv : Fintype.card V ≤ 10000*2^h := by omega
  have b : (∑ i, (D.used i).card) + Fintype.card I * 2 ≤ 10000*2^h := by omega
  refine ⟨loads,by exact_mod_cast lo,by exact_mod_cast hi,by exact_mod_cast hv,?_⟩
  simp only [total,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  exact_mod_cast b
end MRCN.Source
