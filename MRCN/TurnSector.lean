import MRCN.OrderAcyclic

/-! # Ordering rays in a single sector
If all labels in a finite set lie on one side of a reference ray,
the three-term relation forces a linear order on them. The reference
label itself may be included, at the first or last position.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 650000
noncomputable section
namespace MRCN.Split.Turns
open Finset
variable {X : Type} (t : Turns X)

def LinearRays (p : X) (S : Finset X) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, [a,b,c].Nodup →
    t.side p a b = true → t.side p b c = true → t.side p a c = true

theorem sector {p q : X} {S : Finset X} (pq : p ≠ q) (out : p ∉ S)
    (k : Bool) (h : ∀ a ∈ S, a ≠ q → t.side p q a = k) : t.LinearRays p S := by
  intro a ha b hb c hc nd u v
  simp at nd
  have pa : p ≠ a := by grind
  have pb : p ≠ b := by grind
  have pc : p ≠ c := by grind
  by_cases qa : q = a
  · subst a
    exact (h c hc (by grind)).trans ((h b hb (by grind)).symm.trans u)
  by_cases qb : q = b
  · subst b
    rw [t.last_rev p q a (by simp; grind), h a ha (by grind)] at u
    rw [h c hc (by grind)] at v
    grind
  by_cases qc : q = c
  · subst c
    rw [t.last_rev p q b (by simp; grind),h b hb (by grind)] at v
    rw [t.last_rev p q a (by simp; grind),h a ha (by grind),v]
  have g := t.gp p q a b c (by simp; grind)
  rw [t.cyc p a b (by simp; grind),t.cyc p b c (by simp; grind),
    t.cyc p c a (by simp; grind),t.last_rev p a c (by simp; grind),
    h a ha (Ne.symm qa),h b hb (Ne.symm qb),h c hc (Ne.symm qc),u,v] at g
  unfold varied at g
  grind

/-- Counting predecessors embeds any linear ray order into the naturals. -/
theorem ray_numbers {p : X} {S : Finset X} (out : p ∉ S) (lin : t.LinearRays p S) :
    ∃ r : X → ℕ, ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      (r a < r b ↔ t.side p a b = true) := by
  classical
  let before (b : X) := S.filter fun a => a ≠ b ∧ t.side p a b = true
  have lt (a : X) (ha : a ∈ S) (b : X) (hb : b ∈ S) (ab : a ≠ b)
      (e : t.side p a b = true) : (before a).card < (before b).card := by
    apply card_lt_card
    constructor
    · intro x hx
      obtain ⟨xs,xa,u⟩ := mem_filter.mp hx
      have xb : x ≠ b := by
        rintro rfl
        rw [t.last_rev p a x (by simp; grind),e] at u
        contradiction
      exact mem_filter.mpr ⟨xs,xb,lin x xs a ha b hb (by simp; grind) u e⟩
    · intro sub
      have : a ∈ before a := sub (mem_filter.mpr ⟨ha,ab,e⟩)
      exact (mem_filter.mp this).2.1 rfl
  refine ⟨fun x => (before x).card,fun a ha b hb ab => ⟨?_,lt a ha b hb ab⟩⟩
  intro l
  by_contra bad
  have e : t.side p b a = true := by
    rw [t.last_rev p a b (by simp; grind)]
    grind
  exact (lt b hb a ha ab.symm e).asymm l

theorem first_ray {p : X} {S : Finset X} (out : p ∉ S) (lin : t.LinearRays p S)
    (ne : S.Nonempty) : ∃ a ∈ S, ∀ b ∈ S, b ≠ a → t.side p a b = true := by
  obtain ⟨r,h⟩ := t.ray_numbers out lin
  obtain ⟨a,ha,m⟩ := exists_min_image S r ne
  refine ⟨a,ha,fun b hb ba => ?_⟩
  have n := mt (h b hb a ha ba).mpr (not_lt.mpr (m b hb))
  rw [t.last_rev p a b (by simp; grind)] at n
  grind

end MRCN.Split.Turns
