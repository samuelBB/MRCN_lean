import MRCN.TurnPackets

/-! # Inserting the rightmost label in an event order
Read the new events in radial order. Old pairs on the positive side
come before all new events, the others after. Preserve relative order
within each old group. The packet condition makes both cuts consistent.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000
namespace MRCN.Split.Turns
open Finset
variable {X : Type} {n : ℕ} {t : Turns X} {x : X ≃ Fin n}

private theorem previous_linear (h : t.Consistent x) (d : X) {S : Finset X}
    (below : ∀ a ∈ S, x a < x d) : t.LinearRays d S := by
  have order (a b c : X) (ab : x a < x b) (bc : x b < x c) (cd : x c < x d) :
      t.side d a b = t.side d b c → t.side d a b = t.side d a c := by
    have u := (h a b c d ab bc cd).2.2
    rw [t.cyc d a b (by simp; grind),t.cyc d b c (by simp; grind),
      t.cyc d a c (by simp; grind)] at u
    exact u
  intro a ha b hb c hc nd u v
  have ad := below a ha
  have bd := below b hb
  have cd := below c hc
  simp at nd
  have ba := t.last_rev d a b (by simp; grind)
  have cb := t.last_rev d b c (by simp; grind)
  have ca := t.last_rev d a c (by simp; grind)
  rcases lt_or_gt_of_ne (x.injective.ne nd.1.1) with i|i
  · rcases lt_or_gt_of_ne (x.injective.ne nd.2) with j|j
    · have := order a b c i j cd
      grind
    rcases lt_or_gt_of_ne (x.injective.ne nd.1.2) with k|k
    · have := order a c b k j bd
      grind
    · have := order c a b k i bd
      grind
  · rcases lt_or_gt_of_ne (x.injective.ne nd.1.2) with k|k
    · have := order b a c i k cd
      grind
    rcases lt_or_gt_of_ne (x.injective.ne nd.2) with j|j
    · have := order b c a j k ad
      grind
    · have := order c b a j i ad
      grind

theorem incoming [Fintype X] (h : t.Consistent x) (d : X) :
    ∃ r : X → ℕ, ∀ a b, x a < x b → x b < x d →
      (r a < r b ↔ t.side a b d = true) ∧ (r b < r a ↔ t.side a b d = false) := by
  classical
  let S := univ.filter (fun a => x a < x d)
  have mem (a) : a ∈ S ↔ x a < x d := by simp [S]
  have out : d ∉ S := by simp [mem]
  obtain ⟨r,hr⟩ := t.ray_numbers out (previous_linear h d (fun a ha => (mem a).mp ha))
  refine ⟨r,fun a b ab bd => ?_⟩
  have ha := (mem a).mpr (ab.trans bd)
  have hb := (mem b).mpr bd
  have ne := ne_of_apply_ne x ab.ne
  rw [hr a ha b hb ne,hr b hb a ha ne.symm,
    t.last_rev d a b (by simp; grind),t.cyc d a b (by simp; grind)]
  simp

namespace Insert

def Chain (u : Bool) (i j k : ℕ) : Prop :=
  (u = true ∧ i < j ∧ j < k) ∨ (u = false ∧ k < j ∧ j < i)

def shift (B : ℕ) (v : Bool) (i : ℕ) := if v then i else 2*B+i

theorem old {u v w y : Bool} {B i j k : ℕ} (hi : i < B) (hj : j < B) (hk : k < B)
    (packet : Packet u v w y) (chain : Chain u i j k) :
    Chain u (shift B v i) (shift B w j) (shift B y k) := by
  have bits : ∀ u v w y : Bool, Packet u v w y →
      (u = true → (v = false → w = false) ∧ (w = false → y = false)) ∧
      (u = false → (v = true → w = true) ∧ (w = true → y = true)) := by
    unfold Packet
    grind
  obtain ⟨pos,neg⟩ := bits _ _ _ _ packet
  rcases chain with ⟨e,l,r⟩|⟨e,l,r⟩
  · obtain ⟨a,b⟩ := pos e
    refine .inl ⟨e,?_,?_⟩ <;> unfold shift <;> split_ifs <;> grind
  · obtain ⟨a,b⟩ := neg e
    refine .inr ⟨e,?_,?_⟩ <;> unfold shift <;> split_ifs <;> grind

theorem fresh {v : Bool} {B i j k : ℕ} (hi : i < B) (hj : j < B)
    (ord : (j < k ↔ v = true) ∧ (k < j ↔ v = false)) :
    Chain v (shift B v i) (B+j) (B+k) := by
  cases v <;> simp [Chain,shift] at * <;> omega

end Insert
end MRCN.Split.Turns
