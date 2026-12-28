import MRCN.GridScale
set_option autoImplicit false
noncomputable section
namespace MRCN.Lattice

variable {X : Type} [Fintype X] {a p : Pt} {t H S : ℝ}

theorem larger (h : 1 ≤ H) (s : 0 < S) :
    S < 20*H*S ∧ S ≤ 20*H*S*H ∧ 18*H*S < 20*H*S := by
  have u : S ≤ H*S := by simpa using mul_le_mul_of_nonneg_right h s.le
  have v : S < 20*H*S := by linarith
  refine ⟨v,v.le.trans ?_,by linarith⟩
  simpa using mul_le_mul_of_nonneg_left h (s.trans v).le

theorem moved (h : 1 ≤ H) (s : 0 < S) (ha : Box H a) (hp : Box S p) :
    Box (21*H^2*S) (bump (20*H*S) a p) := by
  have nn : 0 ≤ 20*H*S := (s.trans (larger h s).1).le
  have aux {x y : ℝ} (hx : |x| ≤ H) (hy : |y| ≤ S) :
      |20*H*S*x+y| ≤ 21*H^2*S := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg nn]
    linarith only [mul_le_mul_of_nonneg_left hx nn,hy,
      mul_le_mul_of_nonneg_right (one_le_pow₀ h (n:=2)) s.le]
  exact ⟨aux ha.1 hp.1,aux ha.2 hp.2⟩

theorem integer (h s : ℕ) (ia : Integral a) (ip : Integral p) :
    Integral (bump (20*h*s) a p) := by
  obtain ⟨x,y,rfl⟩ := ia
  obtain ⟨u,v,rfl⟩ := ip
  exact ⟨20*h*s*x+u,20*h*s*y+v,by simp [bump]⟩

theorem horizontal (d : X → Pt) (ints : ∀ i, Integral (d i))
    (big : (Fintype.card X:ℝ) < t) : Function.Injective fun i => t*(d i).1+tag i := by
  intro i j e
  apply tags
  change t*(d i).1+tag i = t*(d j).1+tag j at e
  by_cases a : (d i).1 = (d j).1
  · rw [a] at e
    exact Nat.cast_injective (R:=ℝ) (add_left_cancel e)
  exfalso
  have u : 1 ≤ |(d i).1-(d j).1| := by
    obtain ⟨x,_,p⟩ := ints i
    obtain ⟨y,_,q⟩ := ints j
    rw [p,q] at a ⊢
    change 1 ≤ |(x:ℝ)-y|
    rw [← Int.cast_sub]
    exact Height.one (sub_ne_zero.mpr (fun f => a (congrArg (fun z : ℤ => (z:ℝ)) f)))
  have v := mul_le_mul_of_nonneg_left u ((Nat.cast_nonneg _).trans big.le)
  have w : t*((d i).1-(d j).1) = (tag j:ℝ)-tag i := by linarith
  have h (k : X) : (tag k:ℝ) < t := lt_trans (Nat.cast_lt.mpr (Fintype.equivFin X k).isLt) big
  have small : |(tag j:ℝ)-tag i| < t := by
    rw [abs_lt]
    constructor <;> linarith [h i,h j,Nat.cast_nonneg (α:=ℝ) (tag i),Nat.cast_nonneg (α:=ℝ) (tag j)]
  rw [← w,abs_mul,abs_of_nonneg ((Nat.cast_nonneg _).trans big.le)] at small
  linarith
end MRCN.Lattice
