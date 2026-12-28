import MRCN.OrderReal
import MRCN.StraightCuts
import MRCN.SeparationWitness

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace MRCN.Split
variable {X I : Type}

theorem Turns.Realizes.test {t : Turns X} {d : X → Pt} (h : t.Realizes d) :
    t.cross = geom d := by
  funext e f
  exact propext (h.cross_iff e.1 e.2 f.1 f.2)

variable [Fintype X]

def orderFamily (ok : Turns X → Prop)
    (incl : ∀ d : X → Pt, ∀ g : Graph.gp d, ok (Turns.euclidean g)) : Model X where
  adm R := ∃ t : Turns X, t.Acyclic ∧ ok t ∧ t.cross = R
  laws := by rintro _ ⟨t,_,_,rfl⟩; exact t.law
  realize := by
    intro r inj
    obtain ⟨R,⟨d,⟨generic,_⟩,rfl⟩,hit⟩ := convex.realize r inj
    exact ⟨geom d,⟨Turns.euclidean generic.gp,Turns.euclidean_acyclic generic.gp,
      incl d generic.gp,(Turns.of_gp generic.gp).test⟩,hit⟩

def abstractOrders : Model X := orderFamily (fun _ => True) (fun _ _ => trivial)
def realOrders : Model X := orderFamily (fun t => ∃ d, t.Realizes d)
  (fun d g => ⟨d,Turns.of_gp g⟩)

variable [Fintype I]

theorem real_eq_straight (G : I → Pair X) : opt realOrders G = opt straight G := by
  apply le_antisymm
  · obtain ⟨R,⟨t,_,⟨d,h⟩,rfl⟩,s⟩ := attained realOrders G
    rw [← s,h.test]
    exact le_opt straight G ⟨d,trivial,rfl⟩
  · obtain ⟨d,g,e,_⟩ := straight_opt G
    rw [counted] at e
    rw [← Nat.cast_injective (R:=ℝ) e]
    exact le_opt realOrders G ⟨Turns.euclidean g.gp,Turns.euclidean_acyclic g.gp,
      ⟨d,Turns.of_gp g.gp⟩,(Turns.of_gp g.gp).test⟩

end MRCN.Split
namespace MRCN.Example.Witness
open Split

theorem acyclic : orders.turns.Acyclic := by
  apply orders.acyclic (p := cap 0 true (.inl true))
  intro x
  rfl

theorem abstract_lower : 807660041 ≤ opt abstractOrders (Graph.ends fixed 0 1) :=
  score_lower.trans (le_opt abstractOrders _ ⟨orders.turns,acyclic,trivial,rfl⟩)

theorem straight_upper_bound : opt straight (Graph.ends fixed 0 1) ≤ 807659937 := by
  obtain ⟨d,_,e,_⟩ := straight_opt (Graph.ends fixed 0 1)
  have u : Precision.crossings (Graph.ends fixed 0 1) d ≤ 807659937 := actual_upper d
  rw [e] at u
  exact_mod_cast u

theorem abstract_gap :
    opt realOrders (Graph.ends fixed 0 1) + 104 ≤ opt abstractOrders (Graph.ends fixed 0 1) := by
  rw [real_eq_straight]
  exact (Nat.add_le_add_right straight_upper_bound 104).trans abstract_lower

end MRCN.Example.Witness
