import MRCN.SparseEval
set_option autoImplicit false
noncomputable section
namespace MRCN.Sample
open Finset
variable {U : Type} [Fintype U] [DecidableEq U] {z : U → ℝ} {C t : ℝ}

theorem divide (m : Basis U) (h : cutoff U ≤ deg m.val) :
    ∃ (u : U) (r : U → ℕ), m.val = r + spike u 5 := by
  have e : ∃ u, 5 ≤ m.val u := by
    by_contra! b
    have a : deg m.val ≤ Fintype.card U*4 := by
      simpa using (sum_le_sum (s:=univ) (fun i _ => (show m.val i ≤ 4 by have := b i;omega)))
    unfold cutoff at h
    omega
  obtain ⟨i,a⟩ := e
  refine ⟨i,m.val - spike i 5,?_⟩
  funext j
  by_cases g : i = j
  · subst j; simp [spike,Nat.sub_add_cancel a]
  · simp [spike,g]

def Stationary (z : U → ℝ) (C t : ℝ) :=
  ∀ i, ∃ v : ℝ, z i ^ 5 = t*v ∧ Rep z 3 C v

/-- Below the cutoff multiply by the coordinate of interest. At the cutoff
replace a fifth power by the corresponding cubic times t. -/
theorem pivot (sta : Stationary z C t) (cap : 1 ≤ C) (i : U) (m : Basis U) :
    ∃ (b : ℕ) (f : Basis U → ℤ), b ≤ 1 ∧ f m = 0 ∧
      (∀ j, |(f j:ℝ)| ≤ C) ∧ (∀ j, f j ≠ 0 → b = 0 → deg m.val < deg j.val) ∧
      (∑ j, (f j:ℝ)*mon z j.val)*t^b = mon z m.val*(z i)^(1-b) := by
  by_cases a : deg m.val < cutoff U
  · let n : Basis U := ⟨m.val + spike i 1,(mem_powers _).mpr (by rw [plus,one_deg];omega)⟩
    have g : deg m.val < deg n.val := by change _ < deg (_+_);rw [plus,one_deg];omega
    have diff : m ≠ n := fun e => g.ne (congrArg (fun j : Basis U => deg j.val) e)
    refine ⟨0,fun j => if j = n then 1 else 0,by decide,if_neg diff,?_,?_,?_⟩
    · intro j
      dsimp;split <;> norm_num <;> linarith
    · intro j ne _
      by_cases d : j = n
      · exact d.symm ▸ g
      · exact (ne (if_neg d)).elim
    · simp [n,times]
  · obtain ⟨j,r,e⟩ := divide m (le_of_not_gt a)
    obtain ⟨v,u,w⟩ := sta j
    have d : deg m.val = deg r + 5 := by rw [e,plus,one_deg]
    have h := (mem_powers m.val).mp m.property
    obtain ⟨c,p,q,s⟩ := w r (by omega)
    refine ⟨1,c,le_rfl,q m (by omega),p,fun _ _ e' => by contradiction,?_⟩
    rw [s,e,times,one_mon,u]
    ring
end MRCN.Sample
