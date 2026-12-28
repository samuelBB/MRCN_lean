import MRCN.Frame
set_option autoImplicit false
noncomputable section
namespace MRCN.Cells
open Gate Projective Envelopes
variable {H : ℝ} {F : Frame H}

structure Stage (F : Frame H) where
  V : Block
  Y : Block
  Z : Block
  S : Block
  vBack : Supported H V
  crossAxis : Pierced V F.line
  lift : Built Y F.O F.A V F.Q
  direction : Built Z V F.A F.I F.Q
  result : Built S Y Z F.O F.I
  lo : Above V F.low
  hi : OnNine V F.high
  sqHi : OnNine S F.high

structure Reading (R : Reference F) (U : Stage F) where
  x : ℝ
  s : ℝ
  sample : OpenCell U.V (point R.L x)
  result : OpenCell U.S (point R.L s)
  dx : R.d < x
  xi : x < 1
  si : s < 1
  start : 2 < axis 0 R.p 1 x
  square : axis 0 R.p 1 s = (axis 0 R.p 1 x)^2

variable (R : Reference F) (U : Stage F)
theorem stage_exists : Nonempty (Reading R U) := by
  obtain ⟨v,hv,ev⟩ := pierce U.crossAxis
  rw [← R.line] at ev
  obtain ⟨x,rfl⟩ := axis_param _ ev
  have o := closed_of_open R.o
  have i := closed_of_open R.i
  have cx := closed_of_open hv
  obtain ⟨Y,hy,y⟩ := recover_join U.lift o R.a cx R.q
  obtain ⟨Z,hz,z⟩ := recover_join U.direction cx R.a i R.q
  obtain ⟨S,hs,sq⟩ := recover_join U.result (closed_of_open hy) (closed_of_open hz) o i
  obtain ⟨s,rfl⟩ := along R.L.distinct sq.right
  have lo : Directed R.L F.low := directed R.o R.i F.hlo
  have hi : Directed R.L F.high := directed R.o R.i F.hhi
  have dx : R.d < x := cut_order lo (contain _ F.dlo (closed_of_open R.two))
    (contain_pos _ U.lo cx)
  have xi : x < 1 := cut_order hi (contain _ U.hi cx) (by rw [at_one];exact hi.2)
  have si : s < 1 := cut_order hi (contain _ U.sqHi (closed_of_open hs))
    (by rw [at_one];exact hi.2)
  have two := (read_axis R.K R.one R.op (dx.trans xi) 2).mp R.double
  have gt := axis_strict R.op R.pi' dx xi
  rw [← two] at gt
  refine ⟨⟨x,s,hv,hs,dx,xi,si,gt,?_⟩⟩
  apply Eq.symm
  apply (read_axis R.K R.one R.op si _).mp
  have xv := (read_axis R.K R.one R.op xi _).mpr rfl
  have yv : R.K.Y.val (point R.L x) = 0 := by simp [point,affine,R.K.yo,R.K.yi]
  exact square_coord R.K _ xv yv y z sq

def Comparator (A B : Stage F) (k : Form) :=
  Anchored F.O F.I k ∧ OnNine A.S k ∧ Above B.V k

theorem compare_readings {A B : Stage F} {k : Form}
    (a : Reading R A) (b : Reading R B) (h : Comparator A B k) :
    (axis 0 R.p 1 a.x)^2 < axis 0 R.p 1 b.x := by
  have dir : Directed R.L k := directed R.o R.i h.1
  have order : a.s < b.x := cut_order dir (contain _ h.2.1 (closed_of_open a.result))
    (contain_pos _ h.2.2 (closed_of_open b.sample))
  rw [← a.square]
  exact axis_strict R.op R.pi' order b.xi

/-- All interval endpoints and cut signs are *outputs* here. -/
theorem terminal_exists (v : Reading R U) : Nonempty (Terminal H (axis 0 R.p 1 v.x)) := by
  have h0 : OpenCell F.O (point R.L 0) := by rw [at_zero];exact R.o
  have h1 : OpenCell F.I (point R.L 1) := by rw [at_one];exact R.i
  obtain ⟨O,_,oright⟩ := slice R.L F.oBack h0
  obtain ⟨I,ileft,_⟩ := slice R.L F.iBack h1
  obtain ⟨P,pleft,_⟩ := slice R.L F.pBack R.unit
  obtain ⟨X,_,xright⟩ := slice R.L U.vBack v.sample
  exact ⟨⟨R.L.a,R.L.b,length_pos R.L,0,R.p,v.x,1,R.op,(R.pd.trans v.dx).le,v.xi,
    O,P,X,I,F.c01,F.high,
    contain _ F.h01.1 (closed_of_open h0), contain_pos _ F.p01 (closed_of_open R.unit),
    contain _ F.h01.1 oright, contain_pos _ F.p01 pleft,
    contain _ U.hi (closed_of_open v.sample),contain_pos _ F.hhi.2 (closed_of_open h1),
    contain _ U.hi xright,contain_pos _ F.hhi.2 ileft,rfl⟩⟩
end MRCN.Cells
