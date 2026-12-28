import MRCN.Charge
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace MRCN

variable {V : Type} (T S : Row V) (z : V → Pt)

def within := (∑ i, ∑ u, ∑ j, ∑ v, cr (T.A i) (T.B j) (T.A u) (T.B v))/2
def withinMax := (q T.k * (q T.k - 1)/2)^2

theorem internal_bound : within T ≤ withinMax T := by
  let f := fun i u j v => cr (T.A i) (T.B j) (T.A u) (T.B v)
  let g := fun (i u : Ix T.k) => 1 - (if u = i then (1:ℝ) else 0)
  have hh (i u j v : Ix T.k) : f i u j v + f i u v j ≤ g i u * g j v := by
    by_cases e : u = i
    · subst u; simp [f,g,cr,mark,Cross]
    by_cases d : v = j
    · subst v; simp [f,g,cr,mark,Cross]
    simpa [g,d,e,f] using squareBound (T.A i) (T.B j) (T.A u) (T.B v)
  have hr := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun u _ =>
      sum_le_sum (s:=univ) fun j _ => sum_le_sum (s:=univ) fun v _ => hh i u j v
  simp only [sum_add_distrib] at hr
  have hc (i u : Ix T.k) : (∑ j, ∑ v, f i u v j) = (∑ j, ∑ v, f i u j v) := sum_comm
  simp only [hc] at hr
  have hq : (∑ i, ∑ u, ∑ j, ∑ v, g i u * g j v) = (q T.k*(q T.k-1))^2 := by
    simp [g,← mul_sum,← sum_mul,sum_sub_distrib,q]; ring
  rw [hq] at hr
  change (∑ i, ∑ u, ∑ j, ∑ v, f i u j v)/2 ≤ (q T.k * (q T.k - 1)/2)^2
  linarith only [hr]

def cc := ∑ f : Ix S.k × Ix S.k, core T (S.A f.1) (S.B f.2)
def rc := ∑ f : Ix S.k × Ix S.k, ∑ v ∈ T.R, legs T z (S.A f.1) (S.B f.2) v
def between := cc T S + rc T S z + rc S T z
def betweenMax := q T.k^2*q S.k^2 + T.R.card*q S.k^2 + S.R.card*q T.k^2
def coeff := 2*(T.R.card:ℝ)/q T.k

theorem interchange : cc T S = cc S T := by
  have h (U W : Row V) : cc U W = ∑ f : Ix W.k × Ix W.k, ∑ g : Ix U.k × Ix U.k,
      cr (W.A f.1) (W.B f.2) (U.A g.1) (U.B g.2) := by
    unfold cc core
    apply sum_congr rfl
    intro f _
    rw [Fintype.sum_prod_type]
  rw [h,h S T,sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => cr_swap _ _ _ _

theorem cc_le : cc T S ≤ q T.k^2*q S.k^2 := by
  unfold cc
  refine (sum_le_sum (s:=univ) (fun f _ => core_le T (S.A f.1) (S.B f.2))).trans_eq ?_
  simp [q]; ring

theorem rc_le : rc T S z ≤ T.R.card*q S.k^2 + coeff T * (q T.k^2*q S.k^2 - cc T S) := by
  unfold rc
  refine (sum_le_sum (s:=univ) (fun f _ => reader_foreign T z (S.A f.1) (S.B f.2))).trans_eq ?_
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const,card_univ,
    Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul,sizeIx]
  unfold coeff cc
  ring

theorem pair_charge :
    between T S z ≤ betweenMax T S -
      (1 - coeff T - coeff S)*(q T.k^2*q S.k^2 - cc T S) := by
  have e := rc_le S T z
  rw [interchange S T] at e
  unfold between betweenMax
  linarith only [e,rc_le T S z]

theorem foreign_cap (hc : coeff T + coeff S ≤ 1) :
    between T S z ≤ betweenMax T S := by
  apply (pair_charge T S z).trans
  exact sub_le_self _ (mul_nonneg (by linarith) (sub_nonneg.mpr (cc_le T S)))

end MRCN
