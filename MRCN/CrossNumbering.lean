import MRCN.CrossBounds

/-! # Numbering a graph without changing the reduction bounds
Transport the convex lower and abstract upper scores along bijections.
When they agree this identifies all intermediate thresholds on the
numbered graph without a second geometric construction.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace MRCN.Split
variable {X Y I J : Type}

structure Numbering (G : I → Pair X) (H : J → Pair Y) where
  vertex : X ≃ Y
  edge : I ≃ J
  ends : ∀ i, H (edge i) = Prod.map vertex vertex (G i)

namespace Numbering
variable {G : I → Pair X} {H : J → Pair Y} (N : Numbering G H)

include N in
theorem simple (s : Graph.Simple G) : Graph.Simple H := by
  refine ⟨?_,?_,?_⟩
  · intro j
    obtain ⟨i,rfl⟩ := N.edge.surjective j
    rw [N.ends]
    exact N.vertex.injective.ne (s.1 i)
  · intro j k
    obtain ⟨i,rfl⟩ := N.edge.surjective j
    obtain ⟨l,rfl⟩ := N.edge.surjective k
    rw [N.ends,N.ends]
    intro h
    exact congrArg N.edge (s.2.1 (Prod.ext (N.vertex.injective (congrArg Prod.fst h))
      (N.vertex.injective (congrArg Prod.snd h))))
  · intro j k
    obtain ⟨i,rfl⟩ := N.edge.surjective j
    obtain ⟨l,rfl⟩ := N.edge.surjective k
    rw [N.ends,N.ends]
    intro h
    exact s.2.2 i l (Prod.ext (N.vertex.injective (congrArg Prod.fst h))
      (N.vertex.injective (congrArg Prod.snd h)))

def pull (t : Turns Y) : Turns X where
  side a b c := t.side (N.vertex a) (N.vertex b) (N.vertex c)
  rev a b c h := t.rev _ _ _ (by simpa using h.map N.vertex.injective)
  cyc a b c h := t.cyc _ _ _ (by simpa using h.map N.vertex.injective)
  gp p q a b c h := t.gp _ _ _ _ _ (by simpa using h.map N.vertex.injective)

theorem acyclic {t : Turns Y} (h : t.Acyclic) : (N.pull t).Acyclic := by
  intro a b c d nd
  exact h (N.vertex a) (N.vertex b) (N.vertex c) (N.vertex d)
    (by simpa using nd.map N.vertex.injective)

variable [Fintype I] [Fintype J]

theorem reindex (R : Test X) (S : Test Y)
    (same : ∀ i j, R (G i) (G j) ↔ S (H (N.edge i)) (H (N.edge j))) :
    score G R = score H S := by
  unfold score pairs tally
  congr 1
  exact Fintype.sum_equiv N.edge _ _ fun i => Fintype.sum_equiv N.edge _ _ fun j =>
    congrArg tick (propext (same i j))

variable [Fintype X] [Fintype Y]
include N

theorem upper : opt abstractOrders H ≤ opt abstractOrders G := by
  obtain ⟨_,⟨t,ac,_,rfl⟩,best⟩ := attained abstractOrders H
  have eq : score G (N.pull t).cross = score H t.cross := by
    apply N.reindex
    intro i j
    rw [N.ends,N.ends]
    simp [Turns.cross,Turns.hit,pull]
  rw [← best,← eq]
  exact le_opt abstractOrders G ⟨_,N.acyclic ac,trivial,rfl⟩

theorem lower : opt convex G ≤ opt convex H := by
  obtain ⟨_,⟨d,⟨_,q,inj,c⟩,rfl⟩,best⟩ := attained convex G
  let r := q ∘ N.vertex.symm
  have ri := inj.comp N.vertex.symm.injective
  obtain ⟨y,g,p,_⟩ := Sample.universal (parabola r)
  have cy : curve r y := fun a b w u v => (p a b w).1 (parabolic r a b w u v)
  have eq : score G (geom d) = score H (geom y) := by
    apply N.reindex
    intro i j
    simp only [N.ends,Prod.map]
    rw [← crossRanks_iff c inj (G i).1 (G i).2 (G j).1 (G j).2,
      ← crossRanks_iff cy ri (N.vertex (G i).1) (N.vertex (G i).2)
        (N.vertex (G j).1) (N.vertex (G j).2)]
    simp [r]
  rw [← best,eq]
  exact le_opt convex H ⟨y,⟨g,r,ri,cy⟩,rfl⟩

theorem equal (eq : opt abstractOrders G = opt convex G) :
    opt convex H = opt convex G ∧ opt straight H = opt convex G ∧
    opt abstractOrders H = opt convex G := by
  have cs : opt convex H ≤ opt straight H := by
    obtain ⟨_,⟨d,_,rfl⟩,best⟩ := attained convex H
    rw [← best]
    exact le_opt straight H ⟨d,trivial,rfl⟩
  have sa : opt straight H ≤ opt abstractOrders H := by
    rw [← real_eq_straight]
    obtain ⟨_,⟨t,ac,_,rfl⟩,best⟩ := attained realOrders H
    rw [← best]
    exact le_opt abstractOrders H ⟨t,ac,trivial,rfl⟩
  have u := N.upper
  have l := N.lower
  omega

end Numbering
end MRCN.Split
