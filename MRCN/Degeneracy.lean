import MRCN.Profiles
set_option autoImplicit false
noncomputable section
namespace MRCN.Split
open Finset
variable {V I : Type} [Fintype I] (G : I → Pair V)

def inside (P : V → Prop) (x : V) (e : Pair V) := touches x e ∧ P e.1 ∧ P e.2

def degTwo := ∀ P : V → Prop, (∃ v, P v) →
  ∃ v, P v ∧ (∑ i, tick (inside P v (G i))) ≤ 2

/-- A nonempty induced subgraph of minimum degree three would be
closed under edges and hence would contain the deficient vertex. -/
theorem degenerate (conn : linked G) (cap : ∀ x, degree G x ≤ 3)
    (low : ∃ x, degree G x < 3) : degTwo G := by
  intro P h
  obtain ⟨v,pv⟩ := h
  by_contra! bad
  have sub (x) (i) (_ : i ∈ univ) :
      tick (inside P x (G i)) ≤ tick (touches x (G i)) := mono And.left
  have le (x) (e : P x) : 3 ≤ degree G x := (bad x e).trans_le (sum_le_sum (sub x))
  have all (x) (e : P x) (i) (u : touches x (G i)) : P (G i).1 ∧ P (G i).2 := by
    have eq : (∑ i,tick (inside P x (G i))) = degree G x :=
      le_antisymm (sum_le_sum (sub x)) ((cap x).trans (bad x e))
    have a := (sum_eq_sum_iff_of_le (sub x)).mp eq i (mem_univ i)
    by_contra w
    rw [yes u,no (show ¬inside P x (G i) from fun z => w z.2)] at a
    omega
  have closed (i) : P (G i).1 ↔ P (G i).2 :=
    ⟨fun a => (all _ a i (Or.inl rfl)).2,fun a => (all _ a i (Or.inr rfl)).1⟩
  obtain ⟨x,b⟩ := low
  exact (not_lt_of_ge (le x ((conn P closed v x).mp pv))) b

namespace Band
variable {s : ℕ} (hs : 3 ≤ s)
theorem sparse (p q : V) (a : linked G) (h : endsOnly G p q) :
    degTwo (graph hs G p q 0) := by
  have z := one hs G p q h
  apply degenerate _ (connected hs G p q 0 a)
  · intro x
    have := z x
    omega
  · refine ⟨.inl q,?_⟩
    have u := z (.inl q)
    rw [yes (show (Sum.inl q : Nodes V s s) = .inl q from rfl)] at u
    omega
end Band
end MRCN.Split
