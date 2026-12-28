import MRCN.CutGap
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace MRCN.Split.Chain
open Finset Band
open scoped Classical
variable {V I : Type} (G : I → Pair V)

abbrev L : V ⊕ Bool := Sum.inr false
abbrev R : V ⊕ Bool := Sum.inr true
variable (i : I)

/-- Replace x--y by x--L--R--y. Preserve every other label. -/
def path : I ⊕ Bool → Pair (V ⊕ Bool)
  | .inl j => if j = i then (.inl (G i).1,L) else lift G Sum.inl j
  | .inr false => (L,R)
  | .inr true => (R,.inl (G i).2)

variable [Fintype I]

theorem replace_sum (w : Pair V → ℕ) (z : Pair (V ⊕ Bool) → ℕ)
    (agree : ∀ e, z (.inl e.1,.inl e.2) = w e) :
    (∑ j, z (path G i j)) + w (G i) =
    (∑ j, w (G j)) + z (.inl (G i).1,L) + z (L,R) + z (R,.inl (G i).2) := by
  have e : (∑ j ∈ univ.erase i, z (path G i (.inl j))) =
      ∑ j ∈ univ.erase i, w (G j) := by
    apply sum_congr rfl
    intro j hj
    rw [path,if_neg (mem_erase.mp hj).1]
    exact agree _
  rw [Fintype.sum_sum_type,Fintype.sum_bool,← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ (fun j => w (G j)) (mem_univ i),e]
  simp only [path,if_true]
  omega

def bit {X : Type} (c : X → Bool) (e : Pair X) := tick (c e.1 ≠ c e.2)

theorem cut_identity (c : V ⊕ Bool → Bool) :
    cut (path G i) c + tick (c (.inl (G i).1) ≠ c (.inl (G i).2)) =
    cut G (c ∘ Sum.inl) + tick (c (.inl (G i).1) ≠ c L) +
      tick (c L ≠ c R) + tick (c R ≠ c (.inl (G i).2)) :=
  replace_sum G i (bit (c ∘ Sum.inl)) (bit c) (fun _ => rfl)

theorem path_upper (c : V ⊕ Bool → Bool) :
    cut (path G i) c ≤ cut G (c ∘ Sum.inl) + 2 := by
  have a := cut_identity G i c
  have b (x y l r : Bool) :
      tick (x ≠ l) + tick (l ≠ r) + tick (r ≠ y) ≤ tick (x ≠ y) + 2 := by
    cases x <;> cases y <;> cases l <;> cases r <;> simp [tick]
  specialize b (c (.inl (G i).1)) (c (.inl (G i).2)) (c L) (c R)
  omega

def extend (c : V → Bool) : V ⊕ Bool → Bool :=
  Sum.elim c (fun b => if b then !(c (G i).2) else !(c (G i).1))

theorem path_lower (c : V → Bool) : cut (path G i) (extend G i c) = cut G c + 2 := by
  have a := cut_identity G i (extend G i c)
  change _ + tick (c (G i).1 ≠ c (G i).2) = cut G c +
    tick (c (G i).1 ≠ !(c (G i).1)) + tick ((!(c (G i).1)) ≠ !(c (G i).2)) +
    tick ((!(c (G i).2)) ≠ c (G i).2) at a
  cases e : c (G i).1 <;> cases f : c (G i).2 <;> simp [e,f,tick] at a <;> omega

theorem path_mc : mc (path G i) = mc G + 2 := by
  obtain ⟨c,h⟩ := best (path G i)
  obtain ⟨d,e⟩ := best G
  have a := path_upper G i c
  have b := le_mc G (c ∘ Sum.inl)
  have r := le_mc (path G i) (extend G i d)
  rw [path_lower,e] at r
  omega
end MRCN.Split.Chain
