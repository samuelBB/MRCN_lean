import MRCN.Supports
set_option autoImplicit false
noncomputable section
open Finset
namespace MRCN.Cells
open Gate Height Envelopes
variable {H : ℝ} (A : Axis H) {B : Block} {x y : ℝ}

/-- A left inverse to the affine axis parametrization. -/
theorem parameter : ∃ k : Form, ∀ t, k.val (point A t) = t := by
  by_cases e : A.b.1 = A.a.1
  · have ne := sub_ne_zero.mpr (show A.b.2 ≠ A.a.2 from fun r => A.distinct (Prod.ext e r).symm)
    refine ⟨⟨0,1/(A.b.2-A.a.2),-A.a.2/(A.b.2-A.a.2)⟩,fun t => ?_⟩
    simp only [Form.val,point,mix]
    field_simp; ring
  · have ne := sub_ne_zero.mpr e
    refine ⟨⟨1/(A.b.1-A.a.1),0,-A.a.1/(A.b.1-A.a.1)⟩,fun t => ?_⟩
    simp only [Form.val,point,mix]
    field_simp; ring

theorem outside (inside : OpenCell B (point A x)) :
    (∃ l, l < x ∧ ¬ Closed B (point A l)) ∧ (∃ r, x < r ∧ ¬ Closed B (point A r)) := by
  obtain ⟨k,hk⟩ := parameter A
  obtain ⟨i,j,upper⟩ := ceiling B k
  obtain ⟨u,v,lower⟩ := ceiling B (scale (-1) k)
  have hx := closed_of_open inside
  have a := upper _ hx
  have b := lower _ hx
  rw [hk] at a
  rw [scaled,scaled,hk] at b
  constructor
  · refine ⟨k.val (corner B u v)-1,by linarith only [b],fun he => ?_⟩
    have c := lower _ he
    rw [scaled,scaled,hk] at c
    linarith only [c]
  · refine ⟨k.val (corner B i j)+1,by linarith only [a],fun he => ?_⟩
    have c := upper _ he
    rw [hk] at c
    linarith only [c]

theorem remix (x y t : ℝ) :
    point A ((1-t)*x+t*y) = mix (point A x) (point A y) t := by
  apply Prod.ext <;> simp [point,mix] <;> ring

/-- Move to the first violated side on the way to any exterior point.
An endpoint tie is harmless; no genericity of the slice is needed. -/
theorem first_exit (supp : Supported H B) (inside : OpenCell B (point A x))
    (out : ¬ Closed B (point A y)) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ Closed B (point A ((1-t)*x+t*y)) ∧
      meet H (point A ((1-t)*x+t*y)) := by
  classical
  let J := univ.filter (fun j => 0 < (side B j).val (point A y))
  have hn : J.Nonempty := by
    rw [closed_iff] at out
    obtain ⟨j,h⟩ := not_forall.mp out
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,lt_of_not_ge h⟩⟩
  have step (j : Side) (hj : j ∈ J) :
      ∃ s : ℝ, 0 < s ∧ s < 1 ∧ (side B j).val (mix (point A x) (point A y) s) = 0 :=
    zeroMix (mul_neg_of_neg_of_pos (interior inside j) (mem_filter.mp hj).2)
  choose s hs using fun j : ↥J => step j.val j.property
  have hne : (univ : Finset ↥J).Nonempty := by
    obtain ⟨j,hj⟩ := hn
    exact ⟨⟨j,hj⟩,mem_univ _⟩
  obtain ⟨i,_,mi⟩ := exists_min_image univ s hne
  obtain ⟨ht,lt,eq⟩ := hs i
  refine ⟨s i,ht,lt,?_,?_⟩
  · rw [remix,closed_iff]
    intro j
    have a := interior inside j
    rw [affine]
    by_cases e : 0 < (side B j).val (point A y)
    · let l : ↥J := ⟨j,mem_filter.mpr ⟨mem_univ _,e⟩⟩
      have g : (side B j).val (mix (point A x) (point A y) (s l)) = 0 := (hs l).2.2
      rw [affine] at g
      linarith only [g,mul_nonneg (sub_nonneg.mpr (mi l (mem_univ _))) (sub_nonneg.mpr (a.le.trans e.le))]
    · exact (weakMix ht lt a.le (le_of_not_gt e) (.inl a)).le
  · obtain ⟨w,hw⟩ := A.off
    exact backed_meet A.support (supp i.val) (on_axis _ _) (by rw [remix]; exact eq)
      (on_axis A x) (interior inside i.val).ne hw

theorem slice (supp : Supported H B) (inside : OpenCell B (point A x)) :
    ∃ band : Band H A.a A.b x,
      Closed B (point A band.lo) ∧ Closed B (point A band.hi) := by
  obtain ⟨⟨l,hl,outl⟩,⟨r,hr,outr⟩⟩ := outside A inside
  obtain ⟨s,hs,_,cs,ms⟩ := first_exit A supp inside outl
  obtain ⟨t,ht,_,ct,mt⟩ := first_exit A supp inside outr
  exact ⟨⟨(1-s)*x+s*l,(1-t)*x+t*r,by linarith only [mul_lt_mul_of_pos_left hl hs],
    by linarith only [mul_lt_mul_of_pos_left hr ht],ms,mt⟩,cs,ct⟩
end MRCN.Cells
