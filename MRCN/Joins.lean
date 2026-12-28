import MRCN.Containment
set_option autoImplicit false
noncomputable section
namespace MRCN.Cells
open Gate
variable {a b c d p : Pt}

theorem along (ne : a ≠ b) (eq : det a b p = 0) :
    ∃ t, p = mix a b t := by
  simp only [det,Form.val,join] at eq
  by_cases h : b.1 = a.1
  · have e := sub_ne_zero.mpr (show b.2 ≠ a.2 from fun k => ne (Prod.ext h k).symm)
    refine ⟨(p.2-a.2)/(b.2-a.2),Prod.ext ?_ ?_⟩
    · simp only [mix];rw [h]
      rw [h] at eq
      field_simp; linear_combination -eq
    · simp only [mix];field_simp;ring
  · have e := sub_ne_zero.mpr h
    refine ⟨(p.1-a.1)/(b.1-a.1),Prod.ext ?_ ?_⟩
    · simp only [mix];field_simp;ring
    · simp only [mix];field_simp;linear_combination eq

theorem column_out {f g u v : Form} (h : Column f g u v a) (e : Inside f g u v p) : a ≠ p := by
  rintro rfl
  obtain ⟨s,hf,_,_,hv⟩ := h
  rcases diffSide hf with w|w
  · exact (mul_neg_of_pos_of_neg w.1 e.2.2.2).not_gt hv
  · exact e.1.not_gt w.2

theorem column_ne {f g u v : Form} (h : Column f g u v a) (l : Column f g v u b) :
    a ≠ b := by
  rintro rfl
  obtain ⟨s,hs,_,hu,_⟩ := h
  obtain ⟨t,ht,_,_,hv⟩ := l
  have hh := mul_pos_of_neg_of_neg hs ht
  have gg := mul_neg_of_neg_of_pos hu hv
  linarith only [mul_nonneg hh.le (sq_nonneg (u.val a)),
    mul_neg_of_neg_of_pos gg (sq_pos_of_ne_zero (nonzero_end
      (show f.val a*s < 0 by rw [mul_comm]; exact hs)))]

/-- The four nonzero brackets will justify normalization in an arbitrary
realization. No assumption of projective general position is needed. -/
structure Crossing (a b c d p : Pt) : Prop where
  ab : a ≠ b
  cd : c ≠ d
  left : det a b p = 0
  right : det c d p = 0
  abc : det a b c ≠ 0
  abd : det a b d ≠ 0
  cda : det c d a ≠ 0
  cdb : det c d b ≠ 0

def Coupled (X Y : Block) (f g u v : Form) :=
  (Port X f g u v ∧ Port Y f g v u) ∨ (Port Y f g u v ∧ Port X f g v u)
def Built (R X Y Z W : Block) :=
  Coupled X Y (R.f false) (R.f true) (R.u false) (R.u true) ∧
  Coupled Z W (R.u false) (R.u true) (R.f false) (R.f true)

theorem orient {X Y : Block} {f g u v : Form} (s : Coupled X Y f g u v)
    (ha : Closed X a) (hb : Closed Y b) :
    ∃ x y, Column f g u v x ∧ Column f g v u y ∧
      ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
  rcases s with ⟨s,t⟩|⟨s,t⟩
  · exact ⟨a,b,transfer _ s ha,transfer _ t hb,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨b,a,transfer _ s hb,transfer _ t ha,.inr ⟨rfl,rfl⟩⟩

theorem reverseL (h : Crossing a b c d p) : Crossing b a c d p :=
  ⟨h.ab.symm,h.cd,by rw [det_swap,h.left,neg_zero],h.right,
    by rw [det_swap];exact neg_ne_zero.mpr h.abc,
    by rw [det_swap];exact neg_ne_zero.mpr h.abd,h.cdb,h.cda⟩
theorem reverseR (h : Crossing a b c d p) : Crossing a b d c p :=
  ⟨h.ab,h.cd.symm,h.left,by rw [det_swap,h.right,neg_zero],h.abd,h.abc,
    by rw [det_swap];exact neg_ne_zero.mpr h.cda,
    by rw [det_swap];exact neg_ne_zero.mpr h.cdb⟩

theorem recover_join {R X Y Z W : Block} (h : Built R X Y Z W)
    (ha : Closed X a) (hb : Closed Y b) (hc : Closed Z c) (hd : Closed W d) :
    ∃ p, OpenCell R p ∧ Crossing a b c d p := by
  obtain ⟨x,y,hx,hy,xy⟩ := orient h.1 ha hb
  obtain ⟨z,w,hz,hw,zw⟩ := orient h.2 hc hd
  obtain ⟨p,l,r,ins,uniq⟩ := four_cell (corners R false false) (corners R true false)
    (corners R false true) (corners R true true) hx hy hz hw
  have rev : Inside (R.u false) (R.u true) (R.f false) (R.f true) p :=
    ⟨ins.2.2.1,ins.2.2.2,ins.1,ins.2.1⟩
  have cross : Crossing x y z w p := by
    refine ⟨column_ne hx hy,column_ne hz hw,l,r,?_,?_,?_,?_⟩
    · exact fun e => column_out hz rev (uniq z e (det_self _ _)).symm
    · exact fun e => column_out hw ⟨rev.1,rev.2.1,rev.2.2.2,rev.2.2.1⟩
        (uniq w e (det_self' _ _)).symm
    · exact fun e => column_out hx ins (uniq x (det_self _ _) e).symm
    · exact fun e => column_out hy ⟨ins.1,ins.2.1,ins.2.2.2,ins.2.2.1⟩
        (uniq y (det_self' _ _) e).symm
  refine ⟨p,⟨fun i => by cases i;exact ins.1;exact ins.2.1,
    fun i => by cases i;exact ins.2.2.1;exact ins.2.2.2⟩,?_⟩
  rcases xy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases zw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact cross
  · exact reverseR cross
  · exact reverseL cross
  · exact reverseR (reverseL cross)
end MRCN.Cells
