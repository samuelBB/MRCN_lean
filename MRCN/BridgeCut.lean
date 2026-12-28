import MRCN.PathShape
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace MRCN.Split.Chain
open Finset Band
open scoped Classical
variable {V I : Type} (G : I → Pair V)

def Closed (P : V → Prop) := ∀ i, P (G i).1 ↔ P (G i).2
def Same (x y : V) := ∀ P, Closed G P → (P x ↔ P y)

theorem same_refl (x : V) : Same G x x := fun _ _ => Iff.rfl
theorem same_closed (x : V) : Closed G (Same G x) := by
  intro i
  exact ⟨fun h P f => (h P f).trans (f i),fun h P f => (h P f).trans (f i).symm⟩

variable (x y : V)
def link : Option I → Pair V
  | none => (x,y)
  | some j => G j

theorem link_simple (g : Graph.Simple G) {P : V → Prop} (c : Closed G P)
    (a : P x) (b : ¬P y) : Graph.Simple (link G x y) := by
  have ab : x ≠ y := fun e => b (e ▸ a)
  have f (i : I) : (x,y) ≠ G i := by
    intro e
    have r := c i
    rw [← e] at r
    exact b (r.mp a)
  have r (i : I) : G i ≠ (y,x) := by
    intro e
    have t := c i
    rw [e] at t
    exact b (t.mpr a)
  refine ⟨?_,?_,?_⟩
  · rintro (_|i)
    · exact ab
    · exact g.1 i
  · rintro (_|i) (_|j) h
    · rfl
    · exact (f j h).elim
    · exact (f i h.symm).elim
    · exact congrArg some (g.2.1 h)
  · rintro (_|i) (_|j) h
    · exact ab (congrArg Prod.fst h)
    · exact r j (congrArg Prod.swap h.symm)
    · exact r i h
    · exact g.2.2 i j h

variable [Fintype I]
theorem link_degree (a : x ≠ y) (v : V) :
    degree (link G x y) v = degree G v + tick (x=v) + tick (y=v) := by
  rw [degree,Fintype.sum_option]
  by_cases h : x = v
  · have k : y ≠ v := fun e => a (h.trans e.symm)
    simp [degree,link,touches,h,k,tick,add_comm]
  · simp [degree,link,touches,h,tick,add_comm]

theorem link_cut (u : V → Bool) :
    cut (link G x y) u = cut G u + tick (u x ≠ u y) := by
  simp [cut,Fintype.sum_option,link,add_comm]

theorem link_mc {P : V → Prop} (c : Closed G P) (a : P x) (b : ¬P y) :
    mc (link G x y) = mc G + 1 := by
  apply le_antisymm
  · obtain ⟨u,e⟩ := best (link G x y)
    rw [← e,link_cut]
    exact Nat.add_le_add (le_mc G u) (unit _)
  obtain ⟨u,e⟩ := best G
  let v := fun z => if P z ∧ u x = u y then !(u z) else u z
  have d : v x ≠ v y := by
    by_cases h : u x = u y <;> simp [v,a,b,h]
  have t : cut G v = cut G u := by
    apply sum_congr rfl
    intro i _
    simp only [v,c i]
    split <;> simp
  have r := le_mc (link G x y) v
  rw [link_cut,t,e,yes d] at r
  exact r
end MRCN.Split.Chain
