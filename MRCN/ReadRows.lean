import MRCN.Layout
set_option autoImplicit false
noncomputable section
namespace MRCN.Record
open Cells Height Bypass

theorem rational_point {H : ℝ} {p : Pt} (hx : small H p.1) (hy : small H p.2) :
    Small H p := by
  obtain ⟨u,v,hv,hu,hv',e⟩ := hx
  obtain ⟨s,t,ht,hs,ht',g⟩ := hy
  have nv := (Int.cast_ne_zero (α:=ℝ)).mpr hv
  have nt := (Int.cast_ne_zero (α:=ℝ)).mpr ht
  refine ⟨⟨u*t,s*v,v*t⟩,⟨u,v,s,t,hv,ht,hu,hv',hs,ht',rfl⟩,Prod.ext ?_ ?_⟩
  · rw [e];simp only [coord,Int.cast_mul];field_simp
  · rw [g];simp only [coord,Int.cast_mul];field_simp

variable {I V : Type}
def sheet (W : I → Row V) (owner : I → Option ℕ) (flip : I → Bool) : Sheet I V where
  owner := owner
  has := fun i v b => v ∈ (W i).R ∧ (if flip i then !(W i).pos v else (W i).pos v) = b

def Bounded (W : I → Row V) (H : ℝ) := ∀ i (u : Ix (W i).k),
  Small H ((W i).A u) ∧ Small H ((W i).B u)

theorem undo {b : Bool} {x : ℝ} (r : Bool) (s : Strict b x) :
    Strict (if r then !b else b) ((if r then (-1:ℝ) else 1)*x) := by
  cases r <;> cases b <;> simp [Strict] at * <;> assumption

variable (W : I → Row V) (z : V → Pt) (p m : V) (owner : I → Option ℕ) (flip : I → Bool)
  {H : ℝ}
theorem read_good (valid : ∀ i, Valid (W i) p m) (small : Bounded W H)
    (i : I) (h : Good (W i) z p m) :
    ∃ f, Backed H f ∧ ∀ v b, (sheet W owner flip).has i v b → Strict b (f.val (z v)) := by
  obtain ⟨j,k,hs⟩ := decode _ _ _ _ (valid i) h
  let a := (W i).A (.inr j)
  let b := (W i).B (.inr k)
  let f := oriented a b (z p)
  let r : ℝ := if flip i then -1 else 1
  have nz : r ≠ 0 := by unfold r;split <;> norm_num
  have pos : 0 < f.val (z p) := by
    simpa [(valid i).2.2.1] using hs p (valid i).1
  have det_ne : det a b (z p) ≠ 0 := by
    intro e
    unfold f at pos
    rw [oriented_value,e,zero_mul] at pos
    exact lt_irrefl _ pos
  refine ⟨scale r f,backing (small i (.inr j)).1 (small i (.inr k)).2 ?_,?_⟩
  · intro t
    change det a b t = 0 ↔ (scale r (oriented a b (z p))).val t = 0
    simp only [scaled,oriented_value,mul_eq_zero,nz,det_ne,false_or]
  · rintro v _ ⟨hv,rfl⟩
    rw [scaled]
    exact undo (b:=(W i).pos v) (flip i) (hs v hv)

theorem decode_sheet [Fintype I] (valid : ∀ i, Valid (W i) p m) (small : Bounded W H)
    (prot : ∀ i, owner i = none → Good (W i) z p m) :
    Nonempty (Decoded (sheet W owner flip) H (deleted W z p m owner)) := by
  classical
  have keep (i : I) (e : Ready (deleted W z p m owner) (owner i)) : Good (W i) z p m := by
    cases g : owner i with
    | none => exact prot i g
    | some j =>
      rw [g] at e
      change deleted W z p m owner j = false at e
      by_contra bad
      have y : deleted W z p m owner j = true := decide_eq_true (show
        ∃ i, owner i = some j ∧ ¬Good (W i) z p m from ⟨i,g,bad⟩)
      rw [y] at e
      contradiction
  have each (i : I) : ∃ f, Ready (deleted W z p m owner) (owner i) →
      Backed H f ∧ ∀ v b, (sheet W owner flip).has i v b → Strict b (f.val (z v)) := by
    by_cases r : Ready (deleted W z p m owner) (owner i)
    · obtain ⟨f,hf⟩ := read_good W z p m owner flip valid small i (keep i r)
      exact ⟨f,fun _ => hf⟩
    · exact ⟨⟨0,0,0⟩,fun h => (r h).elim⟩
  choose L h using each
  exact ⟨⟨L,z,fun i r => (h i r).1,fun i r => (h i r).2⟩⟩
end MRCN.Record
