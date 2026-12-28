import MRCN.UseOrder

/-! # Extending a supply forest by chains of local uses -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace MRCN.Branch
open Incidence.Bounded
open scoped Classical
variable {I V G : Type} {R : I → Finset V} {pos : I → V → Bool}

structure Supply (R : I → Finset V) (pos : I → V → Bool) (G : Type) where
  feed : G → Input I V G
  start : Use R → Input I V G
  once : Function.Injective feed
  free : ∀ n u, feed n ≠ start u
  base : G → Base I V
  level : G → ℕ
  down : ∀ n m b, feed n = .inr (m,b) → level n < level m
  same : ∀ n, origin base (feed n) = base n
  route : ∀ u, origin base (start u) = pt R pos u

namespace Supply
variable (S : Supply R pos G) [Fintype I] [Fintype V]

def extend : Input I V G → Input I V (G ⊕ Use R)
  | .inl x => .inl x
  | .inr (n,b) => .inr (.inl n,b)

omit [Fintype I] [Fintype V] in
private theorem ext_inj : Function.Injective (extend (I:=I) (V:=V) (G:=G) (R:=R)) := by
  rintro (x|⟨n,b⟩) (y|⟨m,c⟩) e <;> simp [extend] at e ⊢ <;> exact e

omit [Fintype I] [Fintype V] in
private theorem sep (x : Input I V G) (u : Use R) (b : Bool) :
    extend x ≠ .inr (.inr u,b) := by cases x <;> simp [extend]

def plug : ((G ⊕ Use R) ⊕ Use R) → Input I V (G ⊕ Use R)
  | .inl (.inl n) => extend (S.feed n)
  | .inl (.inr u) => ((chainOrder S.start).prev u).elim extend (fun v => .inr (.inr v,true))
  | .inr u => .inr (.inr u,false)

private theorem fresh (n : G) (u : Use R) : S.plug (.inl (.inl n)) ≠ S.plug (.inl (.inr u)) := by
  simp only [plug]
  cases e : (chainOrder S.start).prev u with
  | inl x =>
    rw [← (chainOrder S.start).first _ _ e]
    exact fun h => S.free n u (ext_inj h)
  | inr v => exact sep _ _ _

private theorem unused (n : G ⊕ Use R) (u : Use R) : S.plug (.inl n) ≠ S.plug (.inr u) := by
  cases n with
  | inl x => exact sep _ _ _
  | inr v =>
    simp only [plug]
    cases (chainOrder S.start).prev v
    · exact sep _ _ _
    · simp

theorem injective : Function.Injective S.plug := by
  have f : Function.Injective (Sum.elim (extend (R:=R) (I:=I) (V:=V) (G:=G))
      (fun v : Use R => Sum.inr (.inr v,true))) := by
    rintro (x|u) (y|v) e
    · exact congrArg _ (ext_inj e)
    · exact absurd e (sep _ _ _)
    · exact absurd e.symm (sep _ _ _)
    · simpa using e
  rintro (a|a) (b|b) e
  · rcases a with a|a <;> rcases b with b|b
    · rw [S.once (ext_inj e)]
    · exact absurd e (S.fresh a b)
    · exact absurd e.symm (S.fresh b a)
    · rw [(chainOrder S.start).inj (f e)]
  · exact absurd e (S.unused a b)
  · exact absurd e.symm (S.unused b a)
  · simpa [plug] using e

def root : G ⊕ Use R → Base I V := Sum.elim S.base (pt R pos)
def depth : G ⊕ Use R → ℕ :=
  Sum.elim (fun n => Fintype.card (Use R) + 1 + S.level n) (chainOrder S.start).level

omit [Fintype I] [Fintype V] in
private theorem ext_root (x : Input I V G) : origin S.root (extend (R:=R) x) = origin S.base x := by
  cases x <;> rfl

private theorem root_eq (n : G ⊕ Use R) : origin S.root (S.plug (.inl n)) = S.root n := by
  cases n with
  | inl n => exact (S.ext_root _).trans (S.same n)
  | inr u =>
    simp only [plug]
    cases e : (chainOrder S.start).prev u with
    | inl x =>
      rw [← (chainOrder S.start).first _ _ e]
      exact (S.ext_root _).trans (S.route u)
    | inr v =>
      exact (S.route v).symm.trans ((congrArg (origin S.base)
        ((chainOrder S.start).next _ _ e).1.symm).trans (S.route u))

private theorem down_eq (n m : G ⊕ Use R) (b : Bool)
    (e : S.plug (.inl n) = .inr (m,b)) : S.depth n < S.depth m := by
  cases n with
  | inl n =>
    simp only [plug] at e
    cases a : S.feed n with
    | inl x => simp [a,extend] at e
    | inr p =>
      rcases p with ⟨k,c⟩
      simp [a,extend] at e
      rw [← e.1]
      exact Nat.add_lt_add_left (S.down _ _ _ a) _
  | inr u =>
    simp only [plug] at e
    cases a : (chainOrder S.start).prev u with
    | inl x =>
      cases m with
      | inl k =>
        have := (chainOrder S.start).bound u
        simp only [depth,Sum.elim_inl,Sum.elim_inr]
        omega
      | inr v => rw [a] at e; exact absurd e (sep x v b)
    | inr v =>
      simp [a] at e
      rw [← e.1]
      exact ((chainOrder S.start).next u v a).2

def forest : Forest R pos (G ⊕ Use R) :=
  ⟨S.plug,S.injective,S.root,S.depth,S.down_eq,S.root_eq,fun _ => rfl⟩

theorem supply_use {allow : Index R (G ⊕ Use R) → Prop} (u : Use R)
    (feed : S.forest.Fed allow (extend (S.start u)))
    (paid : ∀ v, S.start v = S.start u → ∀ r, allow (.inl (.inr v,r))) :
    S.forest.Fed allow (S.forest.plug (.inr u)) := by
  suffices aux : ∀ k v, (chainOrder S.start).level v + k = Fintype.card (Use R) →
      S.start v = S.start u → ∀ b, S.forest.Fed allow (.inr (.inr v,b)) by
    exact aux _ u (Nat.add_sub_of_le ((chainOrder S.start).bound u)) rfl false
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro v len eq b
    apply Forest.Fed.split _ _ _ (paid v eq)
    change S.forest.Fed allow (S.plug (.inl (.inr v)))
    simp only [plug]
    cases e : (chainOrder S.start).prev v with
    | inl x =>
      rw [← (chainOrder S.start).first _ _ e,eq]
      exact feed
    | inr w =>
      obtain ⟨same,lt⟩ := (chainOrder S.start).next _ _ e
      have := (chainOrder S.start).bound w
      exact ih (Fintype.card (Use R) - (chainOrder S.start).level w)
        (by omega) w (by omega) (same.symm.trans eq) true
end Supply
end MRCN.Branch
