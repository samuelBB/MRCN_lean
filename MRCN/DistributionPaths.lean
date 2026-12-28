import MRCN.Distribution

/-! # Every test depends only on ancestors of its two endpoints -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace MRCN.Branch
open Incidence.Bounded Slots Bypass Finset
open scoped Classical
variable {h : ℕ} (A : Atlas h)

private theorem own_chain (i : Option ℕ) :
    ancestors h (i.getD 0) = chain h i := by
  cases i with
  | none => cases h <;> simp [chain,ancestors]
  | some => rfl

theorem focus_chain (t : Check A) : ancestors h (focus A t) ⊆ scope A t := by
  rcases t with i|⟨⟨i,v⟩,e⟩
  · exact (own_chain _).le
  · simp only [focus,scope]
    cases q : Slots.own i with
    | none => exact (own_chain _).le.trans subset_union_right
    | some => exact subset_union_left

theorem point_chain (u : Request A) :
    chain h (home (pointOf A u)) ⊆ scope A u.1 := by
  rcases u with ⟨i|⟨⟨i,v⟩,e⟩,k⟩
  · exact Subset.rfl
  · fin_cases k
    · exact subset_union_left
    · exact subset_union_left
    · exact subset_union_right
    · exact subset_union_left

def allowed (t : Check A) (i : Ticket A (Fork A)) := invoice A i ∈ scope A t

private theorem swap {F : Network A (Fork A)} {P : Ticket A (Fork A) → Prop} {n : Fork A}
    (f : F.Fed P (.inr (n,false))) : F.Fed P (.inr (n,true)) := by
  cases f with
  | split _ _ a b => exact .split _ _ a b

private theorem delivered (t : Check A) (x : SharedPt h) (p : List Bool) (len : p.length ≤ h)
    (ok : ∀ q s : List Bool, p.reverse = q.reverse ++ s → addr h q.reverse ∈ scope A t) :
    (network A).Fed (allowed A t) (.inr (.inl (x,⟨p,len⟩,false),false)) := by
  induction p with
  | nil =>
    apply Forest.Fed.split
    · exact Forest.Fed.root _
    · exact fun _ => ok [] [] rfl
  | cons b p ih =>
    have hp : p.length ≤ h := by simp at len; omega
    have parent (q s : List Bool) (e : p.reverse = q.reverse ++ s) :
        addr h q.reverse ∈ scope A t :=
      ok _ (s ++ [b]) (by simp [List.reverse_cons,e])
    have pay (k r) : allowed A t (.inl (.inl (x,⟨p,hp⟩,k),r)) :=
      parent p [] (by simp)
    apply Forest.Fed.split
    · change (network A).Fed _ (.inr (.inl (x,⟨p,hp⟩,true),b))
      apply Forest.Fed.split _ _ _ (pay true)
      cases p <;> exact swap A (ih hp parent)
    · exact fun _ => ok (b::p) [] (by simp)

private theorem outlet_fed (u : Request A) :
    (network A).Fed (allowed A u.1) (Supply.extend ((supply A).start u)) := by
  change (network A).Fed _ (Supply.extend (outlet (pointOf A u) (focus A u.1)))
  unfold outlet
  split
  · rename_i e
    apply delivered A u.1 ⟨_,e⟩ (path h (focus A u.1)).reverse
    intro q s eq
    rw [List.reverse_reverse] at eq
    exact focus_chain A _ (prefix_mem _ _ _ _ eq)
  · exact .root _

private theorem request_mem (u : Request A) : requestKey A u ∈ scope A u.1 := by
  simp only [requestKey,supply,outlet]
  split
  · apply focus_chain A u.1
    simp only [socketKey,key,dest,List.reverse_reverse]
    exact prefix_mem _ _ _ [] (by simp)
  · apply point_chain A u
    rw [← own_chain]
    simp only [socketKey,key,dest,List.reverse_reverse]
    exact prefix_mem _ _ _ [] (by simp)

theorem routed : LocalRouting A (network A) (invoice A) := by
  intro t
  constructor
  · intro s
    apply focus_chain A t
    simp only [invoice,key,dest,List.reverse_reverse]
    exact prefix_mem _ _ _ [] (by simp)
  · intro k
    apply (supply A).supply_use (t,k) (outlet_fed A (t,k))
    intro v e r
    change requestKey A v ∈ scope A t
    unfold requestKey
    rw [e]
    exact request_mem A (t,k)
end MRCN.Branch
