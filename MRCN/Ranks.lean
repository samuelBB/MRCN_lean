import MRCN.RankJoin
set_option autoImplicit false
namespace MRCN.Ranking
open Bypass

/-- A subtree has an interval of ranks with D levels left in its band.
The caller can ask to discard its entrance. At D=0, reset both children,
discarding their entrances and this node's exit. -/
theorem schedule (K h D o : ℕ) (skip : Bool) (dle : D ≤ K) (fits : o+last D ≤ last K) :
    ∃ (f : ℕ → ℕ) (g : ℕ → Bool), Valid K h f g ∧ f 0=o ∧ f (last h)=o+last D ∧
      g 0=skip ∧ (K+1)*loss h g + 2*2^h*D ≤ 2*2^h*(h+K)+(K+1)*2^h*flag skip := by
  induction h generalizing D o skip with
  | zero =>
    refine ⟨fun i => if i=0 then o else o+last D,fun i => if i=0 then skip else false,
      ⟨?_,?_⟩,rfl,rfl,rfl,?_⟩
    · intro i _
      change (if i=0 then o else o+last D) ≤ last K
      split <;> omega
    · intro i j a _
      cases a
      simpa [last] using last_pos D
    · have e : loss 0 (fun i => if i=0 then skip else false) = flag skip := by
        simp [loss,charge,flag]
      rw [e,pow_zero]
      linarith only [dle]
  | succ h ih =>
    cases D with
    | zero =>
      obtain ⟨x,p,l,_,_,p0,px⟩ := ih K 0 true le_rfl (by simp)
      refine ⟨glue h o x x (o+last 0),glue h skip p p true,
        glue_valid l l (by rw [last];omega) fits (by simp [p0]) (by simp [p0]) (by simp),
        start ..,finish ..,start ..,?_⟩
      rw [glued_loss,pow_succ]
      rw [show flag true = 1 from rfl] at px ⊢
      linarith only [px]
    | succ D =>
      obtain ⟨x,p,l,x0,xe,_,px⟩ := ih D (o+1) false (by omega) (by rw [last] at fits;omega)
      obtain ⟨y,q,r,y0,ye,_,qy⟩ := ih D (o+last D+2) false (by omega) (by rw [last] at fits;omega)
      refine ⟨glue h o x y (o+last (D+1)),glue h skip p q false,
        glue_valid l r (by have := last_pos (D+1);omega) fits (by omega) (by omega)
          (by rw [last];omega),start ..,finish ..,start ..,?_⟩
      rw [glued_loss,pow_succ]
      rw [show flag false = 0 from rfl] at px qy ⊢
      linarith only [px,qy]

/-- With k=K+1 the cost of discarded heads is at most 2rh/k.
Every arc into a retained head strictly increases rank. -/
theorem ranks (h K : ℕ) :
    ∃ (f : ℕ → ℕ) (g : ℕ → Bool),
      (∀ i, i ≤ last h → f i < 2*2^(K+1)) ∧
      (∀ i j, Arc h i j → g j=false → f i<f j) ∧ (K+1)*loss h g ≤ 2*2^h*h := by
  obtain ⟨f,g,ok,_,_,_,bill⟩ := schedule K h K 0 false le_rfl (by simp)
  refine ⟨f,g,?_,ok.2,?_⟩
  · intro i e
    have c := vertex_count K
    have a := ok.1 i e
    rw [pow_succ]
    omega
  · rw [show flag false = 0 from rfl] at bill
    linarith only [bill]
end MRCN.Ranking
