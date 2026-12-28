import MRCN.CellCount

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace MRCN.Arrangement
open Finset
open scoped Classical
variable {I V : Type} [Fintype I] [Fintype V]

def patterns (s : V → I → Bool) := univ.image s

structure Complete (s : V → I → Bool) : Prop where
  distinct : Function.Injective s
  size : Fintype.card V = count (Fintype.card I)

def fits (s : V → I → Bool) (F : I → Form) :=
  ∃ z : V → Pt, ∀ v i, Strict (s v i) ((F i).val (z v))

theorem cell_iff (F : I → Form) (v : I → Bool) :
    v ∈ cells F univ plane ↔ ∃ x, ∀ i, Strict (v i) ((F i).val x) := by
  simp [mem,plane]

theorem fits_iff (s : V → I → Bool) (F : I → Form) :
    fits s F ↔ patterns s ⊆ cells F univ plane := by
  constructor
  · rintro ⟨z,h⟩ _ hw
    obtain ⟨v,_,rfl⟩ := mem_image.mp hw
    exact (cell_iff _ _).mpr ⟨_,h v⟩
  · intro h
    have one (v : V) := (cell_iff F (s v)).mp (h (mem_image_of_mem s (mem_univ v)))
    choose z hz using one
    exact ⟨z,hz⟩

variable {s : V → I → Bool} (h : Complete s)

theorem Complete.exact_cells (h : Complete s) {F : I → Form} (r : fits s F) :
    patterns s = cells F univ plane := by
  apply eq_of_subset_of_card_le ((fits_iff _ _).mp r)
  rw [patterns,card_image_of_injective _ h.distinct,card_univ,h.size]
  simpa only [card_univ] using plane_bound F univ

theorem Complete.maximal (h : Complete s) {F : I → Form} (r : fits s F) :
    count (Fintype.card I) = (cells F univ plane).card := by
  rw [← h.exact_cells r,patterns,card_image_of_injective _ h.distinct,card_univ,h.size]

/-- none is the distinguished line at infinity. Negative last coordinate
reverses every affine bit in the oriented double cover. -/
def topes (C : Finset (I → Bool)) (v : Option I → Bool) :=
  (fun i => v (some i) == v none) ∈ C

def homogeneous (F : I → Form) (v : Option I → Bool) :=
  ∃ (x : Pt) (t : ℝ), Strict (v none) t ∧ ∀ i,
    Strict (v (some i)) ((F i).a*x.1 + (F i).b*x.2 + (F i).c*t)

theorem chart (F : I → Form) (v : Option I → Bool) :
    homogeneous F v ↔ topes (cells F univ plane) v := by
  unfold topes
  rw [cell_iff]
  constructor
  · rintro ⟨x,t,ht,g⟩
    refine ⟨(x.1/t,x.2/t),fun i => ?_⟩
    let y := (F i).a*x.1 + (F i).b*x.2 + (F i).c*t
    have e : (F i).val (x.1/t,x.2/t) = y/t := by
      have nz := ht.ne
      simp only [Form.val,y]; field_simp
    rw [e]
    have hy : Strict (v (some i)) y := g i
    cases a : v (some i) <;> cases b : v none <;>
      simp [a,b,Strict,div_pos_iff,div_neg_iff] at ht hy ⊢ <;> grind
  · rintro ⟨x,hx⟩
    cases b : v none
    · refine ⟨(-x.1,-x.2),-1,by simp [Strict,b],fun i => ?_⟩
      specialize hx i
      have e : (F i).a*(-x.1) + (F i).b*(-x.2) + (F i).c*(-1) = -(F i).val x := by
        simp only [Form.val]; ring
      change Strict _ ((F i).a*(-x.1) + (F i).b*(-x.2) + (F i).c*(-1))
      rw [e]
      cases c : v (some i) <;> simpa [Strict,b,c] using hx
    · refine ⟨x,1,by simp [Strict,b],fun i => ?_⟩
      simpa [b,Form.val] using hx i

/-- Equality of the entire signed region system, with the infinity label fixed.
No topological representation or matroid theorem is used in this equivalence. -/
theorem Complete.projective (h : Complete s) (F : I → Form) :
    fits s F ↔ homogeneous F = topes (patterns s) := by
  constructor
  · intro r
    rw [h.exact_cells r]
    exact funext fun v => propext (chart F v)
  · intro e
    apply (fits_iff _ _).mpr
    intro u hu
    let v : Option I → Bool := fun a => a.elim true u
    have hv : topes (patterns s) v := by simpa [topes,v] using hu
    rw [← e,chart] at hv
    simpa [topes,v] using hv

end MRCN.Arrangement
