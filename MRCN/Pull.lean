import MRCN.Register
set_option autoImplicit false
noncomputable section
namespace MRCN.Template
open Slots Cells Bypass
variable {h t : ℕ} (A : Atlas t) (f : Id h → Id t)

def face : Face h → Face t
  | .inl a => .inl a
  | .inr (i,a) => .inr (f i,a)

def wire : Line h → Line t
  | .inl a => .inl a
  | .inr (.inl a) => .inr (.inl a)
  | .inr (.inr (i,a)) => .inr (.inr (f i,a))

def label : Lab h → Lab t
  | .inl (.inl a) => .inl (.inl a)
  | .inl (.inr (i,a)) => .inl (.inr (f i,a))
  | .inr b => .inr b

def Forward := ∀ i j : Id h, Arc h i.val j.val →
  OnNine (A.B (.inr (f i,3))) (A.C (f j))

/-- The full assignment is a genuine input for the existing decoder.
No new geometry is chosen, even for the two axis witnesses of each block. -/
def pull (e : Forward A f) : Atlas h where
  B := A.B ∘ face f
  T := A.T
  C := A.C ∘ f
  pierces := by
    rintro (a|i)
    · cases a
      · exact A.pierces (.inl false)
      · exact A.pierces (.inl true)
    · exact A.pierces (.inr (f i))
  cuts := A.cuts
  links := fun j => A.links (f j)
  pGate := A.pGate
  jGate := A.jGate
  tGate := A.tGate
  dGate := A.dGate
  p01 := A.p01
  p12 := A.p12
  d12 := A.d12
  dlo := A.dlo
  lift := fun j => A.lift (f j)
  direction := fun j => A.direction (f j)
  result := fun j => A.result (f j)
  low := fun j => A.low (f j)
  high := fun j => A.high (f j)
  sqHigh := fun j => A.sqHigh (f j)
  before := e
  after := fun j => A.after (f j)

theorem pull_form (e : Forward A f) (i : Line h) :
    form (pull A f e) i = form A (wire f i) := by
  rcases i with ⟨a,r,k⟩|k|⟨j,⟨a,r,k⟩|_⟩ <;> rfl

theorem pull_point (e : Forward A f) (v : Lab h) :
    point (pull A f e) v = point A (label f v) := by
  rcases v with ((⟨a,x,y⟩|⟨a,b⟩)|⟨j,⟨a,x,y⟩|b⟩)|b
  · rfl
  · cases a <;> rfl
  · rfl
  · rfl
  · rfl

theorem used_le (C : Atlas h) (j : Id h) : ((data C).used (cmp j)).card ≤ 45 :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans (narrow j)
end MRCN.Template
