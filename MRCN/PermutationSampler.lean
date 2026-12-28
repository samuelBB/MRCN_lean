import MRCN.CutOracle
import Mathlib.GroupTheory.Perm.Fin
set_option autoImplicit false
namespace MRCN.Split
open Finset

/-- One independent uniform choice in each successive range. -/
def ShuffleChoices : ℕ → Type
  | 0 => Unit
  | n+1 => Fin (n+1) × ShuffleChoices n

instance (n : ℕ) : Fintype (ShuffleChoices n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Fin (n+1) × ShuffleChoices n))

def shuffleEquiv : (n : ℕ) → ShuffleChoices n ≃ Equiv.Perm (Fin n)
  | 0 => ⟨fun _ => Equiv.refl _,fun _ => (),fun x => by cases x; rfl,
      fun σ => by ext i; exact Fin.elim0 i⟩
  | n+1 => ((Equiv.refl _).prodCongr (shuffleEquiv n)).trans Equiv.Perm.decomposeFin.symm

/-- Evaluate one entry and count the calls to the swap primitive. -/
def shuffleEntry : (n : ℕ) → ShuffleChoices n → Fin n → Fin n × ℕ
  | 0, _, i => Fin.elim0 i
  | n+1, choices, i => Fin.cases (choices.1,0)
      (fun j =>
        let a := shuffleEntry n choices.2 j
        (Equiv.swap 0 choices.1 a.1.succ,a.2+1)) i

def shuffleAt (n : ℕ) (c : ShuffleChoices n) (i : Fin n) := (shuffleEntry n c i).1

theorem shuffleAt_eq : ∀ (n : ℕ) (c : ShuffleChoices n) (i : Fin n),
    shuffleAt n c i = shuffleEquiv n c i := by
  intro n
  induction n with
  | zero => intro _ i; exact Fin.elim0 i
  | succ n ih =>
    intro c i
    refine Fin.cases ?_ (fun j => ?_) i
    · change c.1 = (Equiv.Perm.decomposeFin.symm (c.1,shuffleEquiv n c.2)) 0
      simp
    · change Equiv.swap 0 c.1 (shuffleAt n c.2 j).succ =
        (Equiv.Perm.decomposeFin.symm (c.1,shuffleEquiv n c.2)) j.succ
      rw [ih,Equiv.Perm.decomposeFin_symm_apply_succ]

theorem shuffleEntry_swaps : ∀ (n : ℕ) (c : ShuffleChoices n) (i : Fin n),
    (shuffleEntry n c i).2 = i.val := by
  intro n
  induction n with
  | zero => intro _ i; exact Fin.elim0 i
  | succ n ih =>
    intro c i
    refine Fin.cases rfl (fun j => ?_) i
    change (shuffleEntry n c.2 j).2 + 1 = j.val + 1
    rw [ih]

theorem shuffle_swaps_le (n : ℕ) (c : ShuffleChoices n) :
    (∑ i, (shuffleEntry n c i).2) ≤ n^2 := by
  calc
    _ ≤ ∑ _ : Fin n, n := sum_le_sum fun i _ => by rw [shuffleEntry_swaps]; exact i.isLt.le
    _ = _ := by simp [pow_two]

noncomputable def shuffleOn (X : Type) [Fintype X] :
    ShuffleChoices (Fintype.card X) ≃ Equiv.Perm X :=
  (shuffleEquiv _).trans (Fintype.equivFin X).symm.permCongr

end MRCN.Split
