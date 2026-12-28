import MRCN.Perturb
set_option autoImplicit false
noncomputable section
open Finset
namespace MRCN.Graph
open Strip
variable {I V : Type} [Fintype I] [Fintype V] (W : I → Row V) (p m : V)

def Simple {E X : Type} (e : E → X × X) :=
  (∀ i, (e i).1 ≠ (e i).2) ∧ Function.Injective e ∧ ∀ i j, e i ≠ (e j).swap

omit [Fintype I] [Fintype V] in
theorem simple (ne : p ≠ m) : Simple (ends W p m) := by
  constructor
  · rintro (⟨i,u,v⟩|(_|⟨i,v,b⟩)) <;> simp [ends,ne]
  constructor
  · rintro (⟨i,u,v⟩|(_|⟨i,v,b⟩)) (⟨j,x,y⟩|(_|⟨j,x,c⟩)) h <;> try cases h <;> rfl
    all_goals simp [ends] at h ⊢
    rcases h with ⟨hv,rfl,hx⟩
    have e := Subtype.ext hv
    have f : b = c := congrArg Prod.fst (eq_of_heq hx)
    subst x c
    exact ⟨rfl,HEq.rfl⟩
  · rintro (⟨i,u,v⟩|(_|⟨i,v,b⟩)) (⟨j,x,y⟩|(_|⟨j,x,c⟩)) <;> simp [ends,ne]
    all_goals rintro rfl; simp

omit [Fintype V] in
theorem count_relabel (A B : ∀ i, Ix (W i).k → Pt) (d : Vertex W → Pt) :
    count (relabel W A B) p m d = count W p m d := by
  have eq : ends (relabel W A B) p m = ends W p m := by
    funext x
    rcases x with ⟨i,u,v⟩|(_|⟨i,v,b⟩) <;> rfl
  unfold count
  rw [eq]

omit [Fintype V] in
theorem unpack (d : Vertex W → Pt) :
    count W p m d = score (relabel W (fun i u => d (.inr ⟨i,true,u⟩))
      (fun i u => d (.inr ⟨i,false,u⟩))) (fun v => d (.inl v)) p m := by
  let U := relabel W (fun i u => d (.inr ⟨i,true,u⟩)) (fun i u => d (.inr ⟨i,false,u⟩))
  have e : place U (fun v => d (.inl v)) = d := by
    funext v
    rcases v with v|⟨i,(_|_),u⟩ <;> rfl
  have y := ungroup U (fun v => d (.inl v)) p m
  unfold U at y
  rw [e,count_relabel] at y
  exact y

theorem reduction [Nonempty I] (valid : ∀ i, Valid (W i) p m)
    (hq : ∀ i, ((W i).k:ℝ) = 2*readers W + 1) :
    Simple (ends W p m) ∧
    ((∃ z, Realizes W z) ↔ ∃ d : Vertex W → Pt, gp d ∧ target W ≤ count W p m d) := by
  have ne : p ≠ m := by
    obtain ⟨i⟩ := ‹Nonempty I›
    intro e
    have u := (valid i).2.2.1
    rw [e,(valid i).2.2.2] at u
    contradiction
  refine ⟨simple W p m ne,?_⟩
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨A,B,w,y⟩ := construct W p m valid h
    let U := relabel W A B
    have hh : target W ≤ count W p m (place U w) := by
      rw [← count_relabel W p m A B]
      exact y.trans_eq (ungroup U w p m).symm
    obtain ⟨d,hg,hd⟩ := general (ends W p m) (place U w)
    exact ⟨d,hg,hh.trans hd⟩
  · rintro ⟨d,_,h⟩
    rw [unpack] at h
    exact (dense_iff W p m valid hq).mpr
      ⟨fun i u => d (.inr ⟨i,true,u⟩),fun i u => d (.inr ⟨i,false,u⟩),_,h⟩

theorem vertex_size :
    Fintype.card (Vertex W) = Fintype.card V + ∑ i, 2*((W i).k+2) := by
  simp [Vertex,Ix,add_comm]

omit [Fintype V] in
theorem edge_size :
    Fintype.card (Label W) = (∑ i, ((W i).k+2)^2) + ((∑ i, (W i).R.card * 2)+1) := by
  simp [Label,Core,Residual,ReaderLabel,Ix,sq,add_comm]
end MRCN.Graph
