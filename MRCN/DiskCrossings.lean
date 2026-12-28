import MRCN.DiskDrawing

/-! # Proper crossings on the bounded edges of a disk drawing
Every subarc straddling an interior meeting has its endpoints strictly
on opposite sides of the other support. This excludes tangencies.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk
variable {X I : Type} {G : I → Pair X} {arc : I → unitInterval → Pt}

private theorem opposite {f g : C(ℝ, ℝ)} {z s x y : ℝ} (h : Exchange f g z s)
    (l : x < z) (r : z < y) : (g x - f x) * (g y - f y) < 0 := by
  have n := mul_neg_of_neg_of_pos (h.left _ l) (h.right _ r)
  rw [mul_mul_mul_comm] at n
  exact neg_of_mul_neg_right n (mul_self_nonneg s)

namespace Drawing
variable (D : Drawing G arc)

def side (i : I) (p : Pt) : ℝ := p.2 - (D.A.line i).fn p.1

def straddles (i j : I) (t : unitInterval) : Prop :=
  ∀ a b, a < t → t < b → D.side j (arc i a) * D.side j (arc i b) < 0

theorem transverse {i j : I} (ne : i ≠ j) {t u : unitInterval}
    (e : arc i t = arc j u) : D.straddles i j t := by
  obtain ⟨s,h⟩ := D.meeting ne.symm e.symm
  rw [← e] at h
  have hc : Continuous (fun a => (arc i a).1) := (D.cont i).fst
  intro a b l r
  unfold side
  rw [← (D.onLine i a).2,← (D.onLine i b).2]
  rcases hc.strictMono_of_inj_boundedOrder' (D.sweep i) with inc|dec
  · exact opposite h (inc l) (inc r)
  · rw [mul_comm]
    exact opposite h (dec r) (dec l)

/-- Only independent edges are counted. Both branches must switch sides. -/
def Proper (i j : I) : Prop :=
  separate (G i) (G j) ∧ ∃ t u, interior t ∧ interior u ∧ arc i t = arc j u ∧
    D.straddles i j t ∧ D.straddles j i u

theorem proper_iff (i j : I) : D.Proper i j ↔ arcCross G arc i j := by
  constructor
  · rintro ⟨sep,t,u,a,b,e,_,_⟩
    exact ⟨sep,D.simple.1 i,D.simple.1 j,t,u,a,b,e⟩
  · rintro ⟨sep,_,_,t,u,a,b,e⟩
    have ne : i ≠ j := by rintro rfl; exact sep.1 rfl
    exact ⟨sep,t,u,a,b,e,D.transverse ne e,D.transverse ne.symm e.symm⟩

variable [Fintype I]

/-- The fixed edge ranking selects one orientation of each unordered pair. -/
def total (w : I → ℝ) : ℝ :=
  ∑ i, ∑ j, if rank i < rank j then w i * w j * mark (D.Proper i j) else 0

theorem total_eq (w : I → ℝ) : D.total w = arcTotal G arc w := by
  simp only [total,arcTotal,D.proper_iff]

end Drawing
end MRCN.Split.Pseudolinear.Disk
