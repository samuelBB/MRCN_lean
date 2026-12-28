import MRCN.BridgeCut
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace MRCN.Split.Chain
open Finset Band
open scoped Classical
variable {V I : Type} (G : I → Pair V)

variable (i : I)
theorem collapse {P : V ⊕ Bool → Prop} (h : Closed (path G i) P) :
    Closed G (P ∘ Sum.inl) ∧ (P (.inl (G i).1) ↔ P L) ∧ (P L ↔ P R) ∧
    (P R ↔ P (.inl (G i).2)) := by
  have a : P (.inl (G i).1) ↔ P L := by simpa [path] using h (.inl i)
  have b : P L ↔ P R := h (.inr false)
  have c : P R ↔ P (.inl (G i).2) := h (.inr true)
  refine ⟨?_,a,b,c⟩
  intro j
  by_cases e : j = i
  · subst j;exact a.trans (b.trans c)
  · simpa [path,e,lift] using h (.inl j)

def spread (P : V → Prop) : V ⊕ Bool → Prop := Sum.elim P (fun _ => P (G i).1)
theorem spread_closed {P : V → Prop} (h : Closed G P) :
    Closed (path G i) (spread G i P) := by
  rintro (j|(_|_))
  · by_cases e : j = i
    · subst j; simp [path,spread,L]
    · simpa [path,e,spread,lift] using h j
  · exact Iff.rfl
  · exact h i

variable (p q : V)
def grow := link (path G i) (.inl q) L

theorem grow_reach (a : Same G p q) :
    Same (grow G i q) (.inl p) R ∧
    ∀ x, Same G p x → Same (grow G i q) (.inl p) (.inl x) := by
  have r (P) (h : Closed (grow G i q) P) := collapse G i (P:=P) (fun j => h (some j))
  constructor
  · intro P h
    exact (a _ (r P h).1).trans ((show P (.inl q) ↔ P L from h none).trans (r P h).2.2.1)
  · exact fun x b P h => b _ (r P h).1

variable [Fintype I]
def missing (x : V) := ∑ j, tick (¬Same G x (G j).1)

theorem charge {P : V ⊕ Bool → Prop} (c : Closed (path G i) P) (a : P L) :
    (∑ j, tick (¬P (path G i j).1)) + 1 =
      ∑ j, tick (j = i ∨ ¬P (.inl (G j).1)) := by
  have b := collapse G i c
  have t := b.2.1.mpr a
  have u := b.2.2.1.mp a
  rw [Fintype.sum_sum_type,Fintype.sum_bool,← add_sum_erase _ _ (mem_univ i),
      ← add_sum_erase _ (fun j => tick (j = i ∨ ¬P (.inl (G j).1))) (mem_univ i)]
  have e : (∑ j ∈ univ.erase i, tick (¬P (path G i (.inl j)).1)) =
      ∑ j ∈ univ.erase i, tick (j = i ∨ ¬P (.inl (G j).1)) := by
    apply sum_congr rfl
    intro j hj
    simp [path,(mem_erase.mp hj).1,lift]
  rw [e]
  simp [path,t,a,u,tick,add_comm]

theorem start_missing : missing (path G i) L + 1 ≤ Fintype.card I := by
  unfold missing
  rw [charge G i (same_closed _ _) (same_refl _ _)]
  simpa using sum_le_sum (s:=univ) (fun j _ => unit
    (j = i ∨ ¬Same (path G i) L (.inl (G j).1)))

theorem decreases (a : Same G p q) (b : ¬Same G p (G i).1) :
    missing (grow G i q) (.inl p) + 1 ≤ missing G p := by
  let P := Same (grow G i q) (.inl p)
  have c : Closed (path G i) P := fun j => same_closed (grow G i q) (.inl p) (some j)
  have h : P L := (collapse G i c).2.2.1.mpr (grow_reach G i p q a).1
  have z : P (.inl q) := (grow_reach G i p q a).2 q a
  change (∑ j, tick (¬P (grow G i q j).1)) + 1 ≤ _
  rw [Fintype.sum_option]
  change tick (¬P (.inl q)) + (∑ j, tick (¬P (path G i j).1)) + 1 ≤ _
  rw [no (not_not.mpr z),zero_add,charge G i c h]
  apply sum_le_sum
  intro j _
  apply mono
  rintro (rfl|e) t
  · exact b t
  · exact e ((grow_reach G i p q a).2 (G j).1 t)
end MRCN.Split.Chain
