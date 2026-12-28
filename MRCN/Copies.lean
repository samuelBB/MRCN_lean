import MRCN.PlainBands
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace MRCN.Copies
open Weighted Finset
open scoped Classical
variable {I V : Type} (W : I → Row V) (r w : I → ℕ)

/-- r counts additional pendants. None is the original leaf. -/
abbrev Index (r : I → ℕ) (i : I) := Option (Fin (r i))
abbrev Core (r : I → ℕ) := Σ i, Index r i
abbrev X (r : I → ℕ) (V : Type) := Node I V ⊕ (Σ i, Fin (r i))
abbrev E := Core r ⊕ Light W

def leaf (i : I) : Index r i → X r V
  | none => .inl (.inr (i,.inl true))
  | some k => .inr ⟨i,k⟩

def heavy (c : Core r) : X r V × X r V :=
  (.inl (.inr (c.1,.inl false)),leaf r c.1 c.2)
def light (e : Light W) : X r V × X r V :=
  (.inl (aux W e).1,.inl (aux W e).2)
def edges : E W r → X r V × X r V := Sum.elim (heavy r) (light W r)
def wt : E W r → ℕ := Sum.elim (fun i => w i.1) (rate W)
def effective (i : I) := (r i+1)*w i

theorem simple : Graph.Simple (edges W r) := by
  constructor
  · rintro (⟨i,_|k⟩|⟨i,(_|_)|⟨v,(_|_)⟩⟩) <;> simp [edges,heavy,leaf,light,aux]
  constructor
  · rintro (⟨i,_|k⟩|⟨i,(_|_)|⟨v,(_|_)⟩⟩) (⟨j,_|l⟩|⟨j,(_|_)|⟨u,(_|_)⟩⟩) e <;>
      simp [edges,heavy,leaf,light,aux] at e ⊢
    all_goals try simp [e]
    all_goals first | exact e | (rcases e with ⟨a,b⟩;subst_vars; simp_all [Subtype.ext_iff])
    all_goals try (obtain ⟨rfl,_⟩ := b;rw [Subtype.ext a])
  · rintro (⟨i,_|k⟩|⟨i,(_|_)|⟨v,(_|_)⟩⟩) (⟨j,_|l⟩|⟨j,(_|_)|⟨u,(_|_)⟩⟩) <;>
      simp [edges,heavy,leaf,light,aux]

variable [Fintype I]
theorem size [Fintype V] : Fintype.card (X r V) = Fintype.card (Node I V) + ∑ i, r i := by
  rw [Fintype.card_sum,Fintype.card_sigma];simp

theorem count : Fintype.card (E W r) = Fintype.card (Label W) + ∑ i, r i := by
  simp only [E,Core,Label,Index,Fintype.card_sum,Fintype.card_sigma,Fintype.card_option,
    Fintype.card_fin,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one]
  omega

theorem packets (F : I → ℝ) :
    (∑ c : Core r, (w c.1:ℝ)*F c.1) = ∑ i, (effective r w i:ℝ)*F i := by
  simp [Core,Fintype.sum_sigma,Index,effective,mul_assoc]
end MRCN.Copies
