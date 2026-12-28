import MRCN.Dense
set_option autoImplicit false
namespace MRCN.Strip
open Finset
/-- Two common vertical guides. This is an alternative straight-line
placement avoiding the topological representation theorem. -/
def inside (T : ℝ) (z : Pt) : Prop := -T < z.1 ∧ z.1 < T
def spans (T : ℝ) (a b : Pt) : Prop := a.1 = -T ∧ b.1 = T
variable {T : ℝ} {a b c d : Pt}

theorem left (ab : spans T a b) (hc : c.1 = -T) :
    det a b c = 2*T*(c.2-a.2) := by
  simp [det,Form.val,join,ab.1,ab.2,hc]; ring

theorem right (ab : spans T a b) (hc : c.1 = T) :
    det a b c = 2*T*(c.2-b.2) := by
  simp [det,Form.val,join,ab.1,ab.2,hc]; ring

theorem traverse (ht : 0 < T) (ab : spans T a b) (hc : inside T c)
    (hd : -T ≤ d.1 ∧ d.1 ≤ T)
    (opp : det a b c * det a b d < 0) : Cross a b c d := by
  have x : (2*T)*det c d a = (c.1+T)*det a b d - (d.1+T)*det a b c := by
    simp [det,Form.val,join,ab.1,ab.2];ring
  have y : (2*T)*det c d b = (c.1-T)*det a b d - (d.1-T)*det a b c := by
    simp [det,Form.val,join,ab.1,ab.2];ring
  have c1 : 0 < c.1+T := by linarith [hc.1]
  have c2 : c.1-T < 0 := by linarith [hc.2]
  have d1 : 0 ≤ d.1+T := by linarith [hd.1]
  have d2 : d.1-T ≤ 0 := by linarith [hd.2]
  refine ⟨opp,neg_of_mul_neg_right (a:=2*T*(2*T)) ?_ (by positivity)⟩
  rw [mul_mul_mul_comm,x,y]
  rcases diffSide opp with h|h
  · exact mul_neg_of_neg_of_pos
      (sub_neg.mpr ((mul_neg_of_pos_of_neg c1 h.2).trans_le (mul_nonneg d1 h.1.le)))
      (sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg d2 h.1.le).trans_lt
        (mul_pos_of_neg_of_neg c2 h.2)))
  · exact mul_neg_of_pos_of_neg
      (sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos d1 h.1.le).trans_lt (mul_pos c1 h.2)))
      (sub_neg.mpr ((mul_neg_of_neg_of_pos c2 h.2).trans_le
        (mul_nonneg_of_nonpos_of_nonpos d2 h.1.le)))

theorem cross_iff (ht : 0 < T) (ab : spans T a b) (cd : spans T c d) :
    Cross a b c d ↔ (c.2-a.2)*(d.2-b.2) < 0 := by
  unfold Cross
  rw [left ab cd.1,right ab cd.2,left cd ab.1,right cd ab.2,
      mul_mul_mul_comm (2*T) (c.2-a.2),mul_mul_mul_comm (2*T) (a.2-c.2),
      show (a.2-c.2)*(b.2-d.2)=(c.2-a.2)*(d.2-b.2) by ring]
  have h : 0 < 2*T*(2*T) := by positivity
  rw [and_self]
  exact ⟨fun e => neg_of_mul_neg_right e h.le, fun e => mul_neg_of_pos_of_neg h e⟩

variable {V : Type} (W : Row V) (z : V → Pt)
structure Local (T : ℝ) : Prop where
  band : ∀ i j, spans T (W.A i) (W.B j)
  sepA : ∀ i j, i ≠ j → (W.A i).2 ≠ (W.A j).2
  sepB : ∀ i j, i ≠ j → (W.B i).2 ≠ (W.B j).2
  apex : ∀ v ∈ W.R, inside T (z v)
  sign : ∀ i j v, v ∈ W.R →
    if W.pos v then 0 < det (W.A i) (W.B j) (z v) else det (W.A i) (W.B j) (z v) < 0
  extremeA : ∀ v ∈ W.R, ∀ i, i ≠ port W v →
    if W.pos v then (W.A (port W v)).2 < (W.A i).2 else (W.A i).2 < (W.A (port W v)).2
  extremeB : ∀ v ∈ W.R, ∀ i, i ≠ port W v →
    if W.pos v then (W.B (port W v)).2 < (W.B i).2 else (W.B i).2 < (W.B (port W v)).2

theorem pair_eq (ht : 0 < T) (g : Local W z T) (i j : Ix W.k) (v : V) (hv : v ∈ W.R) :
    legs W z (W.A i) (W.B j) v = allowance W i j v := by
  have D := g.sign i j v hv
  have E := g.band i j
  have K := g.band (port W v) (port W v)
  unfold legs allowance
  congr 1
  · by_cases hi : i = port W v
    · simp [hi]
    have h₁ := g.extremeA v hv i hi
    have crs : Cross (W.A i) (W.B j) (z v) (W.A (port W v)) := by
      apply traverse ht E (g.apex v hv) (by rw [K.1]; constructor <;> linarith)
      rw [left E K.1]
      split at D
      · rename_i h; rw [if_pos h] at h₁
        exact mul_neg_of_pos_of_neg D (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr h₁))
      · rename_i h; rw [if_neg h] at h₁
        exact mul_neg_of_neg_of_pos D (mul_pos (by positivity) (sub_pos.mpr h₁))
    simp [cr,mark,crs,hi]
  · by_cases hj : j = port W v
    · simp [hj]
    have h₁ := g.extremeB v hv j hj
    have crs : Cross (W.A i) (W.B j) (z v) (W.B (port W v)) := by
      apply traverse ht E (g.apex v hv) (by rw [K.2]; constructor <;> linarith)
      rw [right E K.2]
      split at D
      · rename_i h; rw [if_pos h] at h₁
        exact mul_neg_of_pos_of_neg D (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr h₁))
      · rename_i h; rw [if_neg h] at h₁
        exact mul_neg_of_neg_of_pos D (mul_pos (by positivity) (sub_pos.mpr h₁))
    simp [cr,mark,crs,hj]

theorem own_eq (ht : 0 < T) (g : Local W z T) (p m : V) (hh : Valid W p m) :
    own W z p m = ownMax W := by
  have loss (i j : Ix W.k) : rowLoss W z p m i j = 0 := by
    have hp := g.sign i j p hh.1
    have hm := g.sign i j m hh.2.1
    rw [hh.2.2.1,if_pos rfl] at hp
    rw [hh.2.2.2,if_neg (by decide)] at hm
    have hm' := g.apex m hh.2.1
    have c := traverse ht (g.band i j) (g.apex p hh.1) ⟨hm'.1.le,hm'.2.le⟩
      (mul_neg_of_pos_of_neg hp hm)
    unfold rowLoss
    rw [sum_eq_zero (fun v hv => sub_eq_zero.mpr (pair_eq W z ht g i j v hv).symm)]
    simp [cr,mark,c]
  simpa only [loss,sum_const_zero,add_zero] using own_loss W z p m

theorem within_eq (ht : 0 < T) (g : Local W z T) :
    within W = withinMax W := by
  let f := fun i u j v => cr (W.A i) (W.B j) (W.A u) (W.B v)
  let k := fun (i u : Ix W.k) => 1 - (if u = i then (1:ℝ) else 0)
  have hh (i u j v : Ix W.k) : f i u j v + f i u v j = k i u * k j v := by
    by_cases e : u = i
    · subst u; simp [f,k,cr,mark,Cross]
    by_cases d : v = j
    · subst v; simp [f,k,cr,mark,Cross]
    have nz := mul_ne_zero (sub_ne_zero.mpr (g.sepA _ _ e)) (sub_ne_zero.mpr (g.sepB _ _ d))
    simp only [f,k,cr,mark,cross_iff ht (g.band _ _) (g.band _ _),
      show (W.B j).2 - (W.B v).2 = -((W.B v).2 - (W.B j).2) by ring,
      mul_neg,if_neg e,if_neg d]
    split_ifs <;> norm_num
    all_goals exfalso; apply nz; linarith
  have hr := sum_congr (s₁:=univ) rfl fun i _ => sum_congr (s₁:=univ) rfl fun u _ =>
      sum_congr (s₁:=univ) rfl fun j _ => sum_congr (s₁:=univ) rfl fun v _ => hh i u j v
  simp only [sum_add_distrib] at hr
  have hc (i u : Ix W.k) : (∑ j, ∑ v, f i u v j) = (∑ j, ∑ v, f i u j v) := sum_comm
  simp only [hc] at hr
  have hq : (∑ i, ∑ u, ∑ j, ∑ v, k i u * k j v) = (q W.k*(q W.k-1))^2 := by
    simp [k,← mul_sum,← sum_mul,sum_sub_distrib,q]; ring
  rw [hq] at hr
  change (∑ i, ∑ u, ∑ j, ∑ v, f i u j v)/2 = (q W.k * (q W.k - 1)/2)^2
  linarith only [hr]

theorem one_leg (ht : 0 < T) (ab : spans T a b) (cd : spans T c d)
    (e : Cross a b c d) {w : Pt} (hw : inside T w) (nz : det a b w ≠ 0) :
    cr a b w c + cr a b w d = 1 := by
  have f₁ := traverse (d:=c) ht ab hw (by rw [cd.1];constructor <;> linarith)
  have f₂ := traverse (d:=d) ht ab hw (by rw [cd.2];constructor <;> linarith)
  have hh : (det a b w * det a b c) * (det a b w * det a b d) < 0 := by
    rw [mul_mul_mul_comm]
    exact mul_neg_of_pos_of_neg (mul_self_pos.mpr nz) e.1
  rcases diffSide hh with s|s
  · have x : ¬ Cross a b w c := fun t => (not_lt_of_ge s.1.le) t.1
    simp [cr,mark,x,f₂ s.2]
  · have x : ¬ Cross a b w d := fun t => (not_lt_of_ge s.2.le) t.1
    simp [cr,mark,x,f₁ s.1]

variable (U : Row V)
def Hits := ∀ i j u v, Cross (W.A i) (W.B j) (U.A u) (U.B v)
def Avoid := ∀ i j v, det (W.A i) (W.B j) (z v) ≠ 0

theorem cc_eq (h : Hits W U) : cc W U = q W.k^2*q U.k^2 := by
  rw [interchange]
  unfold Hits at h
  simp only [cc,core,cr,mark,h,if_true,sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul,sizeIx]
  ring

theorem rc_eq (ht : 0 < T) (g : Local W z T) (e : Local U z T)
    (nz : Avoid U z) (h : Hits U W) : rc W U z = W.R.card * q U.k^2 := by
  have a (i j) (v : V) (hv : v ∈ W.R) :
      legs W z (U.A i) (U.B j) v = 1 :=
    one_leg ht (e.band i j) (g.band _ _) (h i j _ _) (g.apex v hv) (nz i j v)
  have b (i j) : (∑ v ∈ W.R, legs W z (U.A i) (U.B j) v) = (W.R.card:ℝ) :=
    (sum_congr rfl (a i j)).trans (by simp)
  simp only [rc,b,sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul,sizeIx]
  ring

variable {I : Type} [Fintype I] (F : I → Row V)
theorem attainment (ht : 0 < T) (g : ∀ i, Local (F i) z T)
    (nz : ∀ i, Avoid (F i) z) (hits : ∀ i j, i ≠ j → Hits (F i) (F j))
    (p m : V) (valid : ∀ i, Valid (F i) p m) :
    target F ≤ score F z p m := by
  have hb (i j : I) (ne : i ≠ j) : between (F i) (F j) z = betweenMax (F i) (F j) := by
    unfold between betweenMax
    rw [cc_eq _ _ (hits i j ne),rc_eq _ _ _ ht (g i) (g j) (nz j) (hits j i ne.symm),
      rc_eq _ _ _ ht (g j) (g i) (nz i) (hits i j ne)]
  have e : controlled F z p m = target F := by
    unfold controlled target
    congr 1
    · exact sum_congr rfl fun i _ => congrArg₂ (· + ·) (within_eq _ _ ht (g i))
        (own_eq _ _ ht (g i) p m (valid i))
    · congr 1
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      split
      · rfl
      · exact hb i j ‹_›
  rw [score,e]
  exact le_add_of_nonneg_right (div_nonneg (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => mark_nn _) (by norm_num))
end MRCN.Strip
