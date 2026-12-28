import MRCN.Sheet
set_option autoImplicit false
noncomputable section
namespace MRCN.Record
open Cells
variable {I V : Type} {S : Sheet I V} {H : ℝ} {gone : ℕ → Bool}
  {a b c d o : Option ℕ} {X : Tile S a} {Y : Tile S b} {Z : Tile S c} {W : Tile S d}

def PairTest (X : Tile S a) (Y : Tile S b) (f g u v : I) :=
  (ColumnTest X f g u v ∧ ColumnTest Y f g v u) ∨
  (ColumnTest Y f g u v ∧ ColumnTest X f g v u)

def Wire (T : Tile S o) (X : Tile S a) (Y : Tile S b) (Z : Tile S c) (W : Tile S d) :=
  PairTest X Y (T.f false) (T.f true) (T.u false) (T.u true) ∧
  PairTest Z W (T.u false) (T.u true) (T.f false) (T.f true)

variable (D : Decoded S H gone)
theorem pair {f g u v : I} (rx : Ready gone a) (ry : Ready gone b)
    (rf : Ready gone (S.owner f)) (rg : Ready gone (S.owner g))
    (ru : Ready gone (S.owner u)) (rv : Ready gone (S.owner v))
    (e : PairTest X Y f g u v) :
    Coupled (load D X rx) (load D Y ry) (D.L f) (D.L g) (D.L u) (D.L v) := by
  rcases e with ⟨e,h⟩|⟨e,h⟩
  · exact .inl ⟨load_column D X rx rf rg ru rv e,load_column D Y ry rf rg rv ru h⟩
  · exact .inr ⟨load_column D Y ry rf rg ru rv e,load_column D X rx rf rg rv ru h⟩

theorem wire {T : Tile S o} (r : Ready gone o) (rx : Ready gone a) (ry : Ready gone b)
    (rz : Ready gone c) (rw' : Ready gone d) (w : Wire T X Y Z W) :
    Built (load D T r) (load D X rx) (load D Y ry) (load D Z rz) (load D W rw') := by
  have f (k) : Ready gone (S.owner (T.f k)) := by rw [T.ofst];exact r
  have u (k) : Ready gone (S.owner (T.u k)) := by rw [T.osnd];exact r
  exact ⟨pair D rx ry (f _) (f _) (u _) (u _) w.1,pair D rz rw' (u _) (u _) (f _) (f _) w.2⟩

def Anchor (O I' : Tile S none) (k : I) := Nine O k false ∧ Nine I' k true

theorem alwaysReady {i : I} (h : S.owner i = none) : Ready gone (S.owner i) := by
  rw [h];exact True.intro

theorem anchor {O I' : Tile S none} {k : I} (rk : Ready gone (S.owner k))
    (e : Anchor O I' k) :
    Anchored (load D O True.intro) (load D I' True.intro) (D.L k) :=
  ⟨below D O True.intro rk e.1,above D I' True.intro rk e.2⟩

structure Fixed (S : Sheet I V) where
  O : Tile S none
  inf : Tile S none
  A : Tile S none
  Q : Tile S none
  P : Tile S none
  J : Tile S none
  T : Tile S none
  two : Tile S none
  pGate : Wire P A Q O inf
  jGate : Wire J O A inf Q
  tGate : Wire T P J A inf
  dGate : Wire two T Q O inf
  line : I
  c01 : I
  c12 : I
  low : I
  high : I
  axisOwner : S.owner line = none
  owner01 : S.owner c01 = none
  owner12 : S.owner c12 = none
  ownerLo : S.owner low = none
  ownerHi : S.owner high = none
  oCut : Straddles O line
  iCut : Straddles inf line
  h01 : Anchor O inf c01
  h12 : Anchor O inf c12
  hlo : Anchor O inf low
  hhi : Anchor O inf high
  p01 : Nine P c01 true
  p12 : Nine P c12 false
  d12 : Nine two c12 true
  dlo : Nine two low false

def frame (D : Decoded S H gone) (F : Fixed S) : Frame H :=
  let r : Ready gone none := True.intro
  let l := alwaysReady (gone:=gone) F.axisOwner
  let a := alwaysReady (gone:=gone) F.owner01
  let b := alwaysReady (gone:=gone) F.owner12
  let c := alwaysReady (gone:=gone) F.ownerLo
  let d := alwaysReady (gone:=gone) F.ownerHi
  ⟨load D F.O r,load D F.inf r,load D F.A r,load D F.Q r,
   load D F.P r,load D F.J r,load D F.T r,load D F.two r,
   wire D r r r r r F.pGate,wire D r r r r r F.jGate,
   wire D r r r r r F.tGate,wire D r r r r r F.dGate,
   D.L F.line,D.backed _ l,supports D F.O r,supports D F.inf r,supports D F.P r,
   axis_test D F.O r l F.oCut,axis_test D F.inf r l F.iCut,
   D.L F.c01,D.L F.c12,D.L F.low,D.L F.high,
   anchor D a F.h01,anchor D b F.h12,anchor D c F.hlo,anchor D d F.hhi,
   above D F.P r a F.p01,below D F.P r b F.p12,above D F.two r b F.d12,below D F.two r c F.dlo⟩
end MRCN.Record
