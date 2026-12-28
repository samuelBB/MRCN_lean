import MRCN.Transcribe
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace MRCN.Slots
open Record Source Cells Bypass Graph
variable {h : ℕ} (A : Atlas h)

theorem anchored (n : Fin 5) (e : n ≠ 0) :
    Anchor (tile A (.inl 0)) (tile A (.inl 1)) (test n) :=
  ⟨neg A (fitting _ _) (A.cuts n e).1,pos A (fitting _ _) (A.cuts n e).2⟩

def fixed : Fixed (rawSheet (data A)) where
  O := tile A (.inl 0)
  inf := tile A (.inl 1)
  A := tile A (.inl 2)
  Q := tile A (.inl 3)
  P := tile A (.inl 4)
  J := tile A (.inl 5)
  T := tile A (.inl 6)
  two := tile A (.inl 7)
  pGate := wired A (global _ _) (global _ _) (global _ _) (global _ _) A.pGate
  jGate := wired A (global _ _) (global _ _) (global _ _) (global _ _) A.jGate
  tGate := wired A (global _ _) (global _ _) (global _ _) (global _ _) A.tGate
  dGate := wired A (global _ _) (global _ _) (global _ _) (global _ _) A.dGate
  line := test 0
  c01 := test 1
  c12 := test 2
  low := test 3
  high := test 4
  axisOwner := rfl
  owner01 := rfl
  owner12 := rfl
  ownerLo := rfl
  ownerHi := rfl
  oCut := pins A (.inl false)
  iCut := pins A (.inl true)
  h01 := anchored A 1 (by decide)
  h12 := anchored A 2 (by decide)
  hlo := anchored A 3 (by decide)
  hhi := anchored A 4 (by decide)
  p01 := pos A (fitting (.inl 4) 1) A.p01
  p12 := neg A (fitting (.inl 4) 2) A.p12
  d12 := pos A (fitting (.inl 7) 2) A.d12
  dlo := neg A (fitting (.inl 7) 3) A.dlo

def node (j : Id h) : Node (fixed A) j.val where
  input := tile A (.inr (j,0))
  Y := tile A (.inr (j,1))
  Z := tile A (.inr (j,2))
  output := tile A (.inr (j,3))
  cut := pins A (.inr j)
  lift := wired A (global _ _) (global _ _) (local_ok j _ _) (global _ _) (A.lift j)
  direction := wired A (local_ok j _ _) (global _ _) (global _ _) (global _ _) (A.direction j)
  result := wired A (local_ok j _ _) (local_ok j _ _) (global _ _) (global _ _) (A.result j)
  low := pos A (fitting (.inr (j,0)) 3) (A.low j)
  high := neg A (fitting (.inr (j,0)) 4) (A.high j)
  sqHigh := neg A (fitting (.inr (j,3)) 4) (A.sqHigh j)

def layout : Layout (rawSheet (data A)) h where
  fixed := fixed A
  node := fun n p => node A ⟨n,Nat.lt_succ_of_le p⟩
  link := by
    intro i j e a b
    let u : Id h := ⟨i,Nat.lt_succ_of_le a⟩
    let v : Id h := ⟨j,Nat.lt_succ_of_le b⟩
    exact ⟨cmp v,rfl,⟨neg A (anchor0 v) (A.links v).1,pos A (anchor1 v) (A.links v).2⟩,
      neg A (prior (i:=u) (j:=v) e) (A.before u v e),pos A (head v) (A.after v)⟩

theorem produce (p : 1 ≤ h) :
    ∃ f : Line h → Bool, let W := rows (data A) h f
      let N := Fintype.card (Vertex W)
      Simple (ends W (data A).p (data A).m) ∧ 2^h ≤ N ∧
      (∃ d : Vertex W → Pt, gp d ∧ target W ≤ properCount W (data A).p (data A).m d) ∧
      ∃ e : ℕ, N^2 ≤ 10^17*e^3 ∧
        ∀ L : ℕ, N < 2^L → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
        (10^27*δ*(L:ℝ)^2)^3 * (N:ℝ)^4 ≤ 1 →
        ∀ d : Vertex W → Pt, (∀ d' : Vertex W → Pt, gp d' →
          (1-δ)*properCount W (data A).p (data A).m d' ≤ properCount W (data A).p (data A).m d) →
        ∀ bits, Grid d bits → 2^e < 22+48*bits :=
  Source.compile p (small A) (layout A) (realized A)
end MRCN.Slots
