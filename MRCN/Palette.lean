import MRCN.Thin
set_option autoImplicit false
set_option synthInstance.maxSize 1000
noncomputable section
namespace MRCN.Template
open Slots Bypass Cells
open scoped Classical

/-- The tests at one position. Include both poles and all local and frame
witnesses. Cross-position tests will only use a predecessor's output. -/
abbrev Key := ((Fin 8 × Slots.Side) ⊕ Fin 5 ⊕ Reg) × (Shared ⊕ Local ⊕ Bool)
abbrev Colour := Key → Bool × Bool
variable {t : ℕ}
def row (i : Id t) : ((Fin 8 × Slots.Side) ⊕ Fin 5 ⊕ Reg) → Line t
  | .inl a => .inl a
  | .inr (.inl k) => test k
  | .inr (.inr z) => .inr (.inr (i,z))

def site (A : Atlas t) (P M : Pt) (i : Id t) : Shared ⊕ Local ⊕ Bool → Pt
  | .inl a => point A (.inl (.inl a))
  | .inr (.inl a) => point A (.inl (.inr (i,a)))
  | .inr (.inr b) => if b then P else M

def colour (A : Atlas t) (P M : Pt) (i : Id t) : Colour := fun k =>
  let x := (form A (row i k.1)).val (site A P M i k.2)
  (decide (0 < x),decide (x < 0))

/-- A single finite chain, shared by the full layout and all shorter ranks. -/
structure Bank (n : ℕ) where
  height : ℕ
  A : Atlas height
  P : Pt
  M : Pt
  poles : ∀ r, (form A r).val P * (form A r).val M < 0
  pick : Fin n → Id height
  same : ∀ i j, colour A P M (pick i) = colour A P M (pick j)
  earlier : ∀ i j, i < j → OnNine (A.B (.inr (pick i,3))) (A.C (pick j))

theorem bank (n : ℕ) : Nonempty (Bank n) := by
  let t := Fintype.card Colour * n
  have big : Fintype.card Colour * n < last t + 1 := by
    have v := vertex_count t
    have p := Nat.lt_two_pow_self (n:=t)
    change t < last t + 1
    omega
  obtain ⟨A,all⟩ := Model.chain t
  obtain ⟨p,m,pol⟩ := Source.poles (form A) (real_line A)
  obtain ⟨f,inc,same⟩ := thin (colour A p m) big
  exact ⟨⟨t,A,p,m,pol,f,same,fun i j e => all _ _ (inc e)⟩⟩
end MRCN.Template
