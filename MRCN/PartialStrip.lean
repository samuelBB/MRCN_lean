import MRCN.SameGraphs
set_option autoImplicit false
noncomputable section
namespace MRCN.Strip
open Finset
variable {I V : Type} [Fintype I] (W : I → Row V) (z : V → Pt)
  (p m : V) (skip : I → Bool)

def relaxed (T : Row V) (b : Bool) := { T with R := if b then ∅ else T.R }
def missing := ∑ i, if skip i then ownMax (W i) else 0

/-- Removing constraints on a row does not remove any graph edges. -/
structure Partial (t : ℝ) : Prop where
  ht : 0 < t
  loc : ∀ i, Local (relaxed (W i) (skip i)) z t
  insideAll : ∀ v, inside t (z v)
  nz : ∀ i, Avoid (W i) z
  hits : ∀ i j, i ≠ j → Hits (W i) (W j)

variable {W z skip} {t : ℝ} (D : Partial W z skip t)
include D

omit [Fintype I] in
theorem Partial.foreign {i j : I} (ne : i ≠ j) :
    rc (W i) (W j) z = (W i).R.card * q (W j).k^2 := by
  have e (a b) (v : V) : legs (W i) z ((W j).A a) ((W j).B b) v = 1 :=
    one_leg D.ht ((D.loc j).band a b) ((D.loc i).band _ _)
      (D.hits j i ne.symm a b _ _) (D.insideAll v) (D.nz j a b v)
  simp only [rc,e,sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul,sizeIx]
  ring

theorem Partial.lower (valid : ∀ i, Valid (W i) p m) :
    target W ≤ score W z p m + missing W skip := by
  have hb (i j : I) (ne : i ≠ j) : between (W i) (W j) z = betweenMax (W i) (W j) := by
    unfold between betweenMax
    rw [cc_eq _ _ (D.hits i j ne),D.foreign ne,D.foreign ne.symm]
  classical
  have he : (∑ i, ∑ j, if i = j then 0 else between (W i) (W j) z) =
      ∑ i, ∑ j, if i = j then 0 else betweenMax (W i) (W j) := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split
    · rfl
    · exact hb _ _ ‹_›
  have a : 0 ≤ residual W z p m := div_nonneg (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => mark_nn _) (by norm_num)
  have ab : controlled W z p m ≤ score W z p m := le_add_of_nonneg_right a
  refine le_trans ?_ (add_le_add ab (le_refl (missing W skip)))
  unfold target controlled missing
  rw [he,add_right_comm _ (_ / 2) (∑ i, if skip i then ownMax (W i) else 0),← sum_add_distrib]
  apply add_le_add _ le_rfl
  refine sum_le_sum fun i _ => ?_
  have u : within (W i) = withinMax (W i) := within_eq (relaxed (W i) (skip i)) z D.ht (D.loc i)
  rw [u,add_assoc]
  apply add_le_add le_rfl
  cases e : skip i
  · have g := D.loc i
    simp [e,relaxed] at g
    simp [own_eq _ _ D.ht g p m (valid i)]
  · have nn : 0 ≤ own (W i) z p m := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      add_nonneg (mark_nn _) (sum_nonneg fun _ _ => add_nonneg (mark_nn _) (mark_nn _))
    simp only [if_true];exact le_add_of_nonneg_left nn
end MRCN.Strip
