import MRCN.Parameters
set_option autoImplicit false
noncomputable section
namespace MRCN.Cells
open Gate Projective

def Anchored (O I : Block) (k : Form) := OnNine O k ∧ Above I k
/-- Retained local data. Only the signs used in reconstruction are listed. -/
structure Frame (H : ℝ) where
  O : Block
  I : Block
  A : Block
  Q : Block
  P : Block
  J : Block
  T : Block
  D : Block
  pGate : Built P A Q O I
  jGate : Built J O A I Q
  tGate : Built T P J A I
  dGate : Built D T Q O I
  line : Form
  backing : Backed H line
  oBack : Supported H O
  iBack : Supported H I
  pBack : Supported H P
  oCut : Pierced O line
  iCut : Pierced I line
  c01 : Form
  c12 : Form
  low : Form
  high : Form
  h01 : Anchored O I c01
  h12 : Anchored O I c12
  hlo : Anchored O I low
  hhi : Anchored O I high
  p01 : Above P c01
  p12 : OnNine P c12
  d12 : Above D c12
  dlo : OnNine D low

variable {H : ℝ} (F : Frame H)

structure Reference where
  L : Axis H
  line : L.line = F.line
  o : OpenCell F.O L.a
  i : OpenCell F.I L.b
  A : Pt
  Q : Pt
  a : Closed F.A A
  q : Closed F.Q Q
  K : Chart L.a L.b Q A
  p : ℝ
  d : ℝ
  unit : OpenCell F.P (point L p)
  two : OpenCell F.D (point L d)
  op : 0 < p
  pd : p < d
  pi' : p < 1
  one : K.X.val (point L p) = K.W.val (point L p)
  double : K.X.val (point L d) = 2*K.W.val (point L d)

theorem centre (B : Block) : Closed B (B.q none none) :=
  closed_of_open ⟨fun i => by simpa using B.first none none i,
    fun j => by simpa using B.second none none j⟩

theorem directed {O I : Block} {k : Form} {L : Axis H}
    (o : OpenCell O L.a) (i : OpenCell I L.b) (s : Anchored O I k) : Directed L k :=
  ⟨contain _ s.1 (closed_of_open o),contain_pos _ s.2 (closed_of_open i)⟩

theorem frame_exists : Nonempty (Reference F) := by
  obtain ⟨o,ho,lo⟩ := pierce F.oCut
  obtain ⟨i,hi,li⟩ := pierce F.iCut
  have no := contain _ F.h01.1 (closed_of_open ho)
  have yi := contain_pos _ F.h01.2 (closed_of_open hi)
  have ne : o ≠ i := fun e => (no.trans yi).ne (congrArg F.c01.val e)
  obtain ⟨w,_,_,_,nw,_⟩ := F.oCut
  let L : Axis H := ⟨o,i,F.line,F.backing,⟨w,nw.ne⟩,lo,li,ne⟩
  have a := centre F.A
  have q := centre F.Q
  have u : Closed F.O L.a := closed_of_open ho
  have v : Closed F.I L.b := closed_of_open hi
  obtain ⟨P,hP,cp⟩ := recover_join F.pGate a q u v
  obtain ⟨J,hJ,cj⟩ := recover_join F.jGate u a v q
  obtain ⟨T,hT,ct⟩ := recover_join F.tGate (closed_of_open hP) (closed_of_open hJ) a v
  obtain ⟨D,hD,cd⟩ := recover_join F.dGate (closed_of_open hT) q u v
  obtain ⟨p,rfl⟩ := along L.distinct cp.right
  obtain ⟨d,rfl⟩ := along L.distinct cd.right
  let K := chart cp
  have c : Directed L F.c01 := directed ho hi F.h01
  have r : Directed L F.c12 := directed ho hi F.h12
  have op : 0 < p := cut_order c (by rw [at_zero]; exact no)
    (contain_pos _ F.p01 (closed_of_open hP))
  have pd : p < d := cut_order r (contain _ F.p12 (closed_of_open hP))
    (contain_pos _ F.d12 (closed_of_open hD))
  have pi' : p < 1 := cut_order r (contain _ F.p12 (closed_of_open hP))
    (by rw [at_one];exact r.2)
  exact ⟨⟨L,rfl,ho,hi,_,_,a,q,K,p,d,hP,hD,op,pd,pi',one_coord cp K,
          double_coord K cp cj ct cd⟩⟩

end MRCN.Cells
