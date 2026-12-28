import MRCN.Register

/-! # Reading only the surviving labels in Corollary C.3
For every atlas and every deletion mask, retain a sign only when its
witness survives. The owner of a row is unchanged. Rebuild the frame
and each live stage in this smaller sheet, including comparisons only
between live endpoints. This avoids imposing any protected sign on a
discarded local point. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace MRCN.Record
open Cells Bypass
variable {I V : Type} {S : Sheet I V} {a b c d o : Option ℕ}
  {X : Tile S a} {Y : Tile S b} {Z : Tile S c} {W : Tile S d} {T : Tile S o}
  {f g u v : I} {P : V → Prop}

def Sheet.retain (S : Sheet I V) (P : V → Prop) : Sheet I V :=
  ⟨fun i x s => S.has i x s ∧ P x,S.owner⟩

def Keeps (P : V → Prop) (T : Tile S o) := ∀ i j, P (T.q i j)

def Tile.retain (T : Tile S o) (r : Keeps P T) : Tile (S.retain P) o :=
  ⟨T.f,T.u,T.q,T.ofst,T.osnd,fun i j k => ⟨T.first i j k,r i j⟩,
    fun i j k => ⟨T.second i j k,r i j⟩⟩

theorem Nine.retain {s : Bool} (e : Nine X f s) (r : Keeps P X) :
    Nine (X.retain r) f s := fun i j => ⟨e i j,r i j⟩

theorem ColumnTest.retain (e : ColumnTest X f g u v) (r : Keeps P X) :
    ColumnTest (X.retain r) f g u v := by
  obtain ⟨s,i,j,k,l⟩ := e
  exact ⟨s,i.retain r,j.retain r,k.retain r,l.retain r⟩

theorem PairTest.retain (e : PairTest X Y f g u v) (x : Keeps P X) (y : Keeps P Y) :
    PairTest (X.retain x) (Y.retain y) f g u v := by
  rcases e with ⟨i,j⟩|⟨i,j⟩
  · exact .inl ⟨i.retain x,j.retain y⟩
  · exact .inr ⟨i.retain y,j.retain x⟩

theorem Wire.retain (e : Wire T X Y Z W) (t : Keeps P T) (x : Keeps P X)
    (y : Keeps P Y) (z : Keeps P Z) (w : Keeps P W) :
    Wire (T.retain t) (X.retain x) (Y.retain y) (Z.retain z) (W.retain w) :=
  ⟨e.1.retain x y,e.2.retain z w⟩

theorem Straddles.retain (e : Straddles T f) (r : Keeps P T)
    (keep : ∀ p, InTile T p → P p) : Straddles (T.retain r) f := by
  have ins : ∀ p, InTile T p → InTile (T.retain r) p :=
    fun p h k => ⟨⟨(h k).1,keep p h⟩,⟨(h k).2,keep p h⟩⟩
  obtain ⟨x,y,i,j,k,l⟩ := e
  exact ⟨x,y,ins x i,ins y j,⟨k,keep x i⟩,⟨l,keep y j⟩⟩
end MRCN.Record

namespace MRCN.Slots
open Source Record Bypass Cells Finset
variable {h : ℕ} (A : Atlas h) (gone : ℕ → Bool)

def present : Lab h → Prop
  | .inl (.inr (j,_)) => gone j.val = false
  | _ => True

def retained := (rawSheet (data A)).retain (present gone)

private theorem common (a : Fin 8) : Keeps (present gone) (tile A (.inl a)) :=
  fun _ _ => True.intro

private theorem localKeep (j : Id h) (r : gone j.val = false) (a : Fin 4) :
    Keeps (present gone) (tile A (.inr (j,a))) := fun _ _ => r

private theorem inside (a : Face h) (r : Ready gone (who a)) (v : Lab h)
    (e : InTile (tile A a) v) : present gone v := by
  have m : v ∈ mask (edge a false false) := (mem_filter.mp (e false).1.1).1
  rcases v with (v|⟨j,v⟩)|v
  · exact True.intro
  · rcases a with a|⟨k,b⟩
    · simp [edge,mask,commons] at m
    · simp [edge,mask,commons,group] at m
      subst k
      exact r
  · exact True.intro

private def fixedPart : Fixed (retained A gone) :=
  let r := common A gone
  let f := fixed A
  ⟨f.O.retain (r 0),f.inf.retain (r 1),f.A.retain (r 2),f.Q.retain (r 3),
   f.P.retain (r 4),f.J.retain (r 5),f.T.retain (r 6),f.two.retain (r 7),
   f.pGate.retain (r 4) (r 2) (r 3) (r 0) (r 1),
   f.jGate.retain (r 5) (r 0) (r 2) (r 1) (r 3),
   f.tGate.retain (r 6) (r 4) (r 5) (r 2) (r 1),
   f.dGate.retain (r 7) (r 6) (r 3) (r 0) (r 1),
   f.line,f.c01,f.c12,f.low,f.high,f.axisOwner,f.owner01,f.owner12,f.ownerLo,f.ownerHi,
   f.oCut.retain (r 0) (inside A gone (.inl 0) True.intro),
   f.iCut.retain (r 1) (inside A gone (.inl 1) True.intro),
   ⟨f.h01.1.retain (r 0),f.h01.2.retain (r 1)⟩,
   ⟨f.h12.1.retain (r 0),f.h12.2.retain (r 1)⟩,
   ⟨f.hlo.1.retain (r 0),f.hlo.2.retain (r 1)⟩,
   ⟨f.hhi.1.retain (r 0),f.hhi.2.retain (r 1)⟩,
   f.p01.retain (r 4),f.p12.retain (r 4),f.d12.retain (r 7),f.dlo.retain (r 7)⟩

private def part (j : Id h) (ok : gone j.val = false) : Node (fixedPart A gone) j.val :=
  let r := common A gone
  let l := localKeep A gone j ok
  let n := node A j
  ⟨n.input.retain (l 0),n.Y.retain (l 1),n.Z.retain (l 2),n.output.retain (l 3),
   n.cut.retain (l 0) (inside A gone (.inr (j,0)) ok),
   n.lift.retain (l 1) (r 0) (r 2) (l 0) (r 3),
   n.direction.retain (l 2) (l 0) (r 2) (r 1) (r 3),
   n.result.retain (l 3) (l 1) (l 2) (r 0) (r 1),
   n.low.retain (l 0),n.high.retain (l 0),n.sqHigh.retain (l 3)⟩

def retainedProgram {H : ℝ} (D : Decoded (retained A gone) H gone) : Program H h gone where
  F := frame D (fixedPart A gone)
  step := fun i u => stage D (part A gone ⟨i,Nat.lt_succ_of_le u.1⟩ u.2) u.2
  edge := by
    intro i j e u v
    obtain ⟨k,own,a,b,c⟩ := (layout A).link i j e u.1 v.1
    have ready : Ready gone ((retained A gone).owner k) := by
      change Ready gone ((rawSheet (data A)).owner k)
      rw [own]
      exact v.2
    let x : Id h := ⟨i,Nat.lt_succ_of_le u.1⟩
    let y : Id h := ⟨j,Nat.lt_succ_of_le v.1⟩
    have anc : Anchor (fixedPart A gone).O (fixedPart A gone).inf k :=
      ⟨a.1.retain (common A gone 0),a.2.retain (common A gone 1)⟩
    exact ⟨D.L k,anchor D ready anc,
      below D (part A gone x u.2).output u.2 ready (b.retain (localKeep A gone x u.2 3)),
      above D (part A gone y v.2).input v.2 ready (c.retain (localKeep A gone y v.2 0))⟩
end MRCN.Slots
