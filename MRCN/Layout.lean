import MRCN.Wiring
set_option autoImplicit false
noncomputable section
namespace MRCN.Record
open Cells Bypass
variable {I V : Type} {S : Sheet I V} {H : ℝ} {gone : ℕ → Bool}
  {F : Fixed S} {h n : ℕ}

/-- Four blocks per DAG vertex, all owned by that vertex. -/
structure Node (F : Fixed S) (n : ℕ) where
  input : Tile S (some n)
  Y : Tile S (some n)
  Z : Tile S (some n)
  output : Tile S (some n)
  cut : Straddles input F.line
  lift : Wire Y F.O F.A input F.Q
  direction : Wire Z input F.A F.inf F.Q
  result : Wire output Y Z F.O F.inf
  low : Nine input F.low true
  high : Nine input F.high false
  sqHigh : Nine output F.high false

/-- Purely discrete: no points, real variables, inequalities or
realizability hypotheses. Only nodes up to last h are requested. -/
structure Layout (S : Sheet I V) (h : ℕ) where
  fixed : Fixed S
  node : ∀ n, n ≤ last h → Node fixed n
  link : ∀ i j, Arc h i j → ∀ (u : i ≤ last h) (v : j ≤ last h),
    ∃ k, S.owner k = some j ∧ Anchor fixed.O fixed.inf k ∧
      Nine (node i u).output k false ∧ Nine (node j v).input k true

def stage (D : Decoded S H gone) (U : Node F n) (r : Ready gone (some n)) :
    Stage (frame D F) :=
  let t : Ready gone none := True.intro
  let hi := alwaysReady (gone:=gone) F.ownerHi
  ⟨load D U.input r,load D U.Y r,load D U.Z r,load D U.output r,
   supports D U.input r,axis_test D U.input r (alwaysReady F.axisOwner) U.cut,
   wire D r t t r t U.lift,wire D r r t t t U.direction,wire D r r r t t U.result,
   above D U.input r (alwaysReady F.ownerLo) U.low,below D U.input r hi U.high,
   below D U.output r hi U.sqHigh⟩

def assemble (L : Layout S h) (D : Decoded S H gone) : Program H h gone where
  F := frame D L.fixed
  step := fun n u => stage D (L.node n u.1) u.2
  edge := by
    intro i j e u v
    obtain ⟨k,own,a,b,c⟩ := L.link i j e u.1 v.1
    have ready : Ready gone (S.owner k) := by rw [own];exact v.2
    exact ⟨D.L k,anchor D ready a,below D (L.node i u.1).output u.2 ready b,above D (L.node j v.1).input v.2 ready c⟩

theorem read_layout (L : Layout S h) (D : Decoded S H gone) (hl : loss h gone < 2^h) :
    ∃ (x : ℕ → ℝ) (u v : ℝ), Squares h gone x ∧ 2 < x 0 ∧
      Ratio H u ∧ Ratio H v ∧ x (last h) ≤ u*v :=
  from_program (assemble L D) hl
end MRCN.Record
