import MRCN.Proper
set_option autoImplicit false
noncomputable section
namespace MRCN.Graph
open Finset
variable {X E : Type} [Fintype X] [Fintype E] (e : E → X × X)
def sideProduct (d : X → Pt) (i j : E) :=
  det (d (e i).1) (d (e i).2) (d (e j).1) * det (d (e i).1) (d (e i).2) (d (e j).2)

def actual (d : X → Pt) :=
  (∑ i, ∑ j, mark (Proper (d (e i).1) (d (e i).2) (d (e j).1) (d (e j).2)))/2

omit [Fintype X] in
theorem actual_eq (d : X → Pt) : actual e d = total (draw e d) := by
  simp only [actual,proper_iff]
  rfl

/-- Semantic part of the existential-real encoding. Both orientations
of each pair are indexed; this doubles the requested threshold. -/
theorem exists_real (K : ℝ) :
    (∃ d, gp d ∧ K ≤ actual e d) ↔
    ∃ (d : X → Pt) (z : E × E → ℝ),
      (∀ u, z u*(z u-1) = 0 ∧ (z u = 1 →
        sideProduct e d u.1 u.2 < 0 ∧ sideProduct e d u.2 u.1 < 0)) ∧
        2*K ≤ ∑ u, z u := by
  have sel (d : X → Pt) := selectors (univ : Finset (E × E))
    (fun u => sideProduct e d u.1 u.2) (fun u => sideProduct e d u.2 u.1)
    (fun _ => 1) (2*K) (fun _ _ => zero_le_one)
  simp only [one_mul,mem_univ,forall_true_left,Fintype.sum_prod_type] at sel
  have th (d : X → Pt) : K ≤ actual e d ↔ ∃ z : E × E → ℝ,
      (∀ u, z u*(z u-1) = 0 ∧ (z u = 1 →
        sideProduct e d u.1 u.2 < 0 ∧ sideProduct e d u.2 u.1 < 0)) ∧
        2*K ≤ ∑ u, z u := by
    rw [actual_eq,total,le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm K]
    simp only [Fintype.sum_prod_type]
    exact sel d
  constructor
  · rintro ⟨d,_,h⟩
    exact ⟨d,(th d).mp h⟩
  · rintro ⟨d,h⟩
    obtain ⟨d',g,r⟩ := general e d
    rw [← actual_eq,← actual_eq] at r
    exact ⟨d',g,((th d).mpr h).trans r⟩
end MRCN.Graph
