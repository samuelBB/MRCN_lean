import MRCN.ForestFit

/-! # Reading a crossing along just four paths
Allowed is a predicate on row indices. A crossing needs its six rows
and the three rows at each fork on the four paths. Off-path subtrees
may fail arbitrarily. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace MRCN.Branch.Forest
open Incidence Incidence.Bounded Record
open scoped Classical
variable {I V N : Type} {R : I → Finset V} {pos : I → V → Bool}
  (F : Forest R pos N)

inductive Fed (allow : Index R N → Prop) : Input I V N → Prop
  | root (x) : Fed allow (.inl x)
  | split (n b) : Fed allow (F.plug (.inl n)) →
      (∀ r, allow (.inl (n,r))) → Fed allow (.inr (n,b))

def Routed (allow : Index R N → Prop) (t : Test R) :=
  (∀ s, allow (.inr (t,s))) ∧ ∀ k, F.Fed allow (F.plug (.inr (t,k)))

variable {allow : Index R N → Prop} {z : Point I V N → Pt} {L : Index R N → Form}

theorem contains_root (good : ∀ i, allow i → F.Fits z L i) {p : Input I V N}
    (feed : F.Fed allow p) :
    Above (z (.inl (origin F.base p))) (fun j => z (corner p j)) := by
  induction feed with
  | root x => exact above_self _
  | split n b _ ok ih =>
    rw [F.same] at ih
    apply above_trans ih
    intro k
    let f (r : Fin 3) := L (.inl (n,r))
    have g := fun r => good (.inl (n,r)) (ok r)
    refine copy_sound f (g 0).1 (z (corner (F.plug (.inl n)) k)) (fun r => (g r).2 (0,k))
      (fun j => z (corner (.inr (n,b)) j)) ?_
      (fun j => z (.inr (n,none,j))) (fun j r => (g r).2 (3,j))
    intro j r
    cases b
    · exact (g r).2 (1,j)
    · exact (g r).2 (2,j)

theorem crossing (t : Test R) (path : F.Routed allow t)
    (good : ∀ i, allow i → F.Fits z L i) :
    Cross (z (.inl (pt R pos (t,0)))) (z (.inl (pt R pos (t,1))))
      (z (.inl (pt R pos (t,2)))) (z (.inl (pt R pos (t,3)))) := by
  let T := fun k j => z (corner (F.plug (.inr (t,k))) j)
  have keep (k) : Above (z (.inl (pt R pos (t,k)))) (T k) := by
    have a := F.contains_root good (path.2 k)
    rw [F.route] at a
    exact a
  refine test_sound (fun k => z (.inl (pt R pos (t,k)))) T keep ?_
  intro s hs
  have side (a : Six) (k j) : Strict (a.val k) ((L (.inr (t,a))).val (T k j)) :=
    (good _ (path.1 a)).2 (k,j)
  by_cases h0 : s 0 = true
  · exact ⟨_,side ⟨s,h0,hs⟩⟩
  · have h0' : (fun k => !s k) 0 = true := by simpa using h0
    have hs' : ¬ Excl (fun k => !s k) := by
      simp only [Excl,Bool.not_inj_iff] at hs ⊢
      exact hs
    refine ⟨negForm (L (.inr (t,⟨_,h0',hs'⟩))),fun k j => ?_⟩
    have a := side ⟨_,h0',hs'⟩ k j
    rw [negForm_val]
    cases e : s k <;> simp [Strict,e] at a ⊢ <;> exact a

variable [Fintype I] [Fintype V]
theorem read_crossing (h : Orig R pos) (t : Test R) (path : F.Routed allow t)
    (d : Weighted.Node (Index R N) (Point I V N) → Pt)
    (passes : ∀ i, allow i → Weighted.seen F.rows d i) :
    let p := fun k => Weighted.z d (.inl (pt R pos (t,k)))
    Cross (p 0) (p 1) (p 2) (p 3) := by
  obtain ⟨_,_,fit⟩ := F.fits_of_orig h
  apply F.crossing (L:=Weighted.support d) t path
  intro i hi
  obtain ⟨g,s⟩ := Weighted.exact_read F.rows d (passes i hi)
  refine ⟨g,fun a => ?_⟩
  have a' := s (F.label i a) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  rw [F.signs fit] at a'
  exact a'
end MRCN.Branch.Forest
