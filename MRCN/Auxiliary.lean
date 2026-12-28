import MRCN.Base
set_option autoImplicit false
noncomputable section
namespace MRCN.Cuts
open Finset

/-- The star's score interval determines the cut value. -/
theorem recover {c t v b : ℕ} (ht : b < t) (lo : t*c ≤ v) (hi : v ≤ t*c+b) :
    v/t = c := by
  have hp : 0 < t := by omega
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hp,Nat.succ_mul,mul_comm c t]; omega
  · rw [Nat.le_div_iff_mul_le hp,mul_comm]; exact lo

def diff (u v : Bool) : ℕ := if u = v then 0 else 1
def path (a x y p : Bool) := diff a x + diff x y + diff y p

theorem path3 : ∀ a x y p, path a x y p ≤ 2+diff a p := by decide +kernel
theorem path2 : ∀ a x p, diff a x + diff x p + diff a p ≤ 2 := by decide +kernel

/-- A foreign support colors the vertices of the entire weighted row.
The polarity selected by each literal is arbitrary. -/
theorem external {D : Type} (s : Finset D) (a x y p u v q : Bool)
    (w pol : D → Bool) :
    (s.card+2)*(path a x y p + path a u v q) + diff p q +
      (∑ j ∈ s, (diff a (w j) + diff (w j) (if pol j then p else q))) ≤
    6*(s.card+2)+s.card := by
  let cap := if diff a p = 1 ∧ diff a q = 1 then 1 else 2
  have h : (∑ j ∈ s, (diff a (w j) + diff (w j) (if pol j then p else q))) ≤
      s.card * cap := by
    have t (j) : diff a (w j) + diff (w j) (if pol j then p else q) ≤ cap := by
      unfold cap
      cases he : pol j <;> simp only [if_true,Bool.false_eq_true,if_false] <;>
        split <;> have := path2 a (w j) p <;> have := path2 a (w j) q <;> omega
    simpa using (sum_le_sum (s:=s) fun j _ => t j)
  have g := Nat.mul_le_mul_left (s.card+2) (Nat.add_le_add (path3 a x y p) (path3 a u v q))
  apply (Nat.add_le_add (Nat.add_le_add_right g _) h).trans
  cases a <;> cases p <;> cases q <;> simp [diff,cap] <;> omega
end MRCN.Cuts
