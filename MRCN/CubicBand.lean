import MRCN.Star
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace MRCN.Split.Band
open Finset
variable {s : ℕ}

abbrev Edges (s : ℕ) := {e : Fin s × Fin 3 // e.1.val + e.2.val ≠ 0}
def top (i : Edges s) := i.val.1
def step (i : Edges s) := i.val.2
def raw (i : Edges s) := (top i).val + (step i).val
def bot (i : Edges s) : Fin s :=
  ⟨raw i % s,Nat.mod_lt _ (Nat.zero_le _ |>.trans_lt (top i).isLt)⟩

theorem size (hs : 3 ≤ s) : Fintype.card (Edges s) = 3*s-1 := by
  let v : Fin s × Fin 3 := (⟨0,by omega⟩,0)
  let e : Edges s ≃ {x : Fin s × Fin 3 // x ≠ v} := Equiv.subtypeEquivRight fun x => by
    constructor
    · rintro h rfl;exact h rfl
    · intro h a
      apply h
      exact Prod.ext (Fin.ext (show x.1.val = 0 by omega)) (Fin.ext (show x.2.val = 0 by omega))
  rw [Fintype.card_congr e]
  simp [Nat.mul_comm]

theorem bottom (hs : 3 ≤ s) (i : Edges s) :
    (bot i).val = if raw i < s then raw i else raw i - s := by
  have e : raw i < s+2 := by unfold raw;omega
  unfold bot
  dsimp
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

theorem ext {i j : Edges s} (a : (top i).val = (top j).val) (b : (step i).val = (step j).val) :
    i = j := Subtype.ext (Prod.ext (Fin.ext a) (Fin.ext b))

theorem unique (hs : 3 ≤ s) {i j : Edges s} (a : (top i).val = (top j).val)
    (b : (bot i).val = (bot j).val) : i = j := by
  rw [bottom hs,bottom hs] at b
  apply ext a
  unfold raw at b;split_ifs at b <;> omega

/-- Only the drawing order changes: b₁, b₂, ..., bₛ₋₁, b₀. -/
def rotate (i : Fin s) : Fin s :=
  ⟨if i.val = 0 then s-1 else i.val-1,by split <;> omega⟩

theorem injective : Function.Injective (@rotate s) := by
  intro i j e
  apply Fin.ext
  have u := congrArg Fin.val e
  simp only [rotate] at u
  split_ifs at u <;> omega

def bad (i : Edges s) := s < raw i

theorem unusual (i : Edges s) (h : bad i) : (top i).val = s-1 ∧ (step i).val = 2 := by
  unfold bad raw at h;omega

theorem placed (hs : 3 ≤ s) (i : Edges s) (h : ¬ bad i) :
    (rotate (bot i)).val + 1 = raw i := by
  have p : raw i ≠ 0 := i.property
  unfold bad at h
  simp only [rotate,bottom hs]
  split_ifs <;> omega

def flip (i j : Edges s) := (top i).val + 1 = (top j).val ∧
    (step i).val = 2 ∧ (step j).val = 0

theorem inversion (i j : Edges s) (a : (top i).val < (top j).val)
    (b : raw j < raw i) : flip i j := by
  unfold raw at b;unfold flip;omega
end MRCN.Split.Band
