import MRCN.Lengthen
set_option autoImplicit false
noncomputable section
namespace MRCN.Weighted
open Finset
open scoped Classical
variable {I V : Type} {W : I → Row V} (g : Guides W)
include g in
theorem layout_score (i j : I) :
    interaction W (drawing g) i j = allowance W i j := by
  rw [allowance]
  split
  · subst j
    have h := own_pass g i
    change patrol (W i) g.q (g.x i) (g.r i) (g.x i) (longer (g.x i) (g.y i)) = _
    rw [own_score,show cr (g.x i) (longer (g.x i) (g.y i)) (g.r i false) (g.r i true) = 1
      by simp [cr,mark,h.1]]
    have q := sum_congr (s₁:=(W i).R) (g:=fun _ => (1:ℝ)) rfl
      (fun v hv => show cr (g.x i) (longer (g.x i) (g.y i)) (g.q v) (g.r i ((W i).pos v)) = 1
        by simp [cr,mark,h.2 v hv])
    rw [q];simp [inner,add_comm]
  · rename_i ne
    let A := g.x i
    let B := longer (g.x i) (g.y i)
    have both (s) : Cross A B (g.x j) (g.r j s) := grow (g.bridges i j ne s)
    have no := avoid (both false) (both true)
    have q := sum_congr (s₁:=(W j).R) rfl (fun v _ => one g ne v ((W j).pos v))
    change patrol (W j) g.q (g.x j) (g.r j) A B = _
    rw [patrol,q,show cr A B (g.r j false) (g.r j true) = 0 by simp [cr,mark,no],
      show cr A B (g.x j) (g.r j false) = 1 by simp [cr,mark,both],
      show cr A B (g.x j) (g.r j true) = 1 by simp [cr,mark,both]]
    simp [outer];ring

theorem attain [Fintype I] [Fintype V] (w : I → ℕ) (u : Nonempty (Guides W)) :
    ∃ d, Graph.gp d ∧ reference W w ≤ score (graph W) (weights W w) d := by
  obtain ⟨g⟩ := u
  obtain ⟨d,h,e⟩ := improve (graph W) (weights W w) (drawing g)
  refine ⟨d,h,le_trans (reach W w (drawing g) ?_ (layout_score g)) e⟩
  intro i j ne
  exact grow (swap (grow (swap (g.cores i j ne))))
end MRCN.Weighted
