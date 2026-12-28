import MRCN.SignData
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
namespace MRCN.Table

def plus (a b c : ℕ) := !(neg (100*a+10*b+c))
/-- Boolean chirotope on *distinct* arguments only. -/
def chi (a b c : ℕ) :=
  if a < b then
    if b < c then plus a b c else if a < c then !(plus a c b) else plus c a b
  else
    if a < c then !(plus b a c) else if b < c then plus b c a else !(plus c b a)

def grassmann (a b c d e : ℕ) : Bool :=
  let x := chi a b c == chi a d e
  let y := chi a b d != chi a c e
  let z := chi a b e == chi a c d
  x != y || y != z

def testAt (a : ℕ) : Bool :=
  let bs := (List.range 9).erase a
  bs.all fun b =>
    let cs := bs.erase b
    cs.all fun c =>
      let ds := cs.erase c
      ds.all fun d => (ds.erase d).all fun e => grassmann a b c d e

def sign (v i : ℕ) := (bits v).testBit i
def orth (v a b c d : ℕ) : Bool :=
  let w := sign v a == chi b c d
  let x := sign v b != chi a c d
  let y := sign v c == chi a b d
  let z := sign v d != chi a b c
  w != x || x != y || y != z

def cell (v : ℕ) : Bool :=
  sign v 0 && (List.range 9).all fun a =>
    ((List.range 9).drop (a+1)).all fun b =>
      ((List.range 9).drop (b+1)).all fun c =>
        ((List.range 9).drop (c+1)).all fun d => orth v a b c d

theorem extends_rows : ∀ v : Example.V, ∀ i : Example.I, v ∈ Example.used i →
    sign v.val (i.val+1) = Example.pol i v := by decide +kernel

theorem selected_cells : (List.range 12).all cell = true := by decide +kernel

theorem gp : (List.range 9).all testAt = true := by decide +kernel
end MRCN.Table
