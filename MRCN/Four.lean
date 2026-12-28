import MRCN.Weight
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace MRCN.Weighted
open Finset
variable {I V : Type} (W : I → Row V)

abbrev Node (I V : Type) := V ⊕ I × (Bool ⊕ Bool)
abbrev Minor (T : Row V) := (Unit ⊕ Bool) ⊕ (↥T.R × Bool)
abbrev Light := Σ i, Minor (W i)
abbrev Label := I ⊕ Light W

def hubs (i : I) : Node I V × Node I V :=
  (.inr (i,.inl false),.inr (i,.inl true))

/-- Polarity, two bridges, and a pair of reader edges per specified sign. -/
def aux : Light W → Node I V × Node I V
  | ⟨i,.inl (.inl _)⟩ => (.inr (i,.inr false),.inr (i,.inr true))
  | ⟨i,.inl (.inr s)⟩ => (.inr (i,.inl false),.inr (i,.inr s))
  | ⟨i,.inr (v,false)⟩ => (.inl v.val,.inr (i,.inl false))
  | ⟨i,.inr (v,true)⟩ => (.inl v.val,.inr (i,.inr ((W i).pos v.val)))

def graph : Label W → Node I V × Node I V := Sum.elim hubs (aux W)
def rate : Light W → ℕ
  | ⟨i,.inl (.inr _)⟩ => (W i).R.card+1
  | _ => 1
def weights (w : I → ℕ) : Label W → ℕ := Sum.elim w (rate W)

theorem simple : Graph.Simple (graph W) := by
  constructor
  · rintro (i|⟨i,(_|_)|⟨v,(_|_)⟩⟩) <;> simp [graph,hubs,aux]
  constructor
  · rintro (i|⟨i,(_|_)|⟨v,(_|_)⟩⟩) (j|⟨j,(_|_)|⟨u,(_|_)⟩⟩) e <;>
      simp [graph,hubs,aux] at e ⊢
    all_goals try simp [e]
    all_goals first | exact e | (rcases e with ⟨a,b⟩;subst_vars; simp_all [Subtype.ext_iff])
    obtain ⟨rfl,_⟩ := b
    rw [Subtype.ext a]
  · rintro (i|⟨i,(_|_)|⟨v,(_|_)⟩⟩) (j|⟨j,(_|_)|⟨u,(_|_)⟩⟩) <;>
      simp [graph,hubs,aux]

theorem positive (w : I → ℕ) (p : ∀ i, 0 < w i) : ∀ e, 0 < weights W w e := by
  rintro (i|⟨i,(_|_)|a⟩) <;> simp [weights,rate,p]

variable [Fintype I]
theorem vertices [Fintype V] :
    Fintype.card (Node I V) = Fintype.card V + Fintype.card I * 4 := by simp [Node]

theorem edges : Fintype.card (Label W) =
    4*Fintype.card I + 2*(∑ i, (W i).R.card) := by
  simp [Label,Light,Minor,sum_add_distrib,← sum_mul]
  ring

theorem light_mass : mass (rate W) = 4*readers W + 3*Fintype.card I := by
  simp [mass,Light,Minor,Fintype.sum_sigma,Fintype.sum_sum_type,rate,readers,sum_add_distrib]
  simp only [← sum_mul,← mul_sum]
  ring

theorem weight_mass (w : I → ℕ) :
    mass (weights W w) = mass w + mass (rate W) := by
  simp only [mass,weights,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
end MRCN.Weighted
