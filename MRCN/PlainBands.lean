import MRCN.BandScale
set_option autoImplicit false
noncomputable section
namespace MRCN.Band
open Bypass Record Graph Size Source Strip
variable {I V : Type} [Fintype I] [Fintype V] {D : Raw I V} {h n : ℕ} {δ : ℝ}

theorem plain_bits (c : LinearSize D h) (layout : Layout (rawSheet D) h)
    (f : I → Bool) (size : n ≤ h) (nn : 0 ≤ δ) (tol : Tolerance h n δ)
    (d : Vertex (rows D h f) → Pt)
    (good : (1-δ)*target (rows D h f) ≤ properCount (rows D h f) D.p D.m d)
    (bits : ℕ) (grid : Grid d bits) :
    2^(2^n/2) < 22+48*bits := by
  let W := rows D h f
  let U := relabel W (fun i u => d (.inr ⟨i,true,u⟩)) (fun i u => d (.inr ⟨i,false,u⟩))
  let z := fun v => d (.inl v)
  have bnd : Bounded U (2^bits) := by
    intro i u
    exact ⟨rational_point (grid (.inr ⟨i,true,u⟩)).1 (grid (.inr ⟨i,true,u⟩)).2,
           rational_point (grid (.inr ⟨i,false,u⟩)).1 (grid (.inr ⟨i,false,u⟩)).2⟩
  have c' := counts c f
  have cc : Counts U D.owner h := ⟨c'.loads,c'.rows,c'.upper,c'.lo,c'.hi,c'.widths⟩
  rw [counted,unpack] at good
  obtain ⟨prot,paid⟩ := dense_loss cc z D.p D.m size nn tol good
  obtain ⟨r⟩ := decode_sheet U z D.p D.m D.owner f (valid D h f) bnd prot
  obtain ⟨r'⟩ := strip_labels (D:=D) (h:=h) f r
  exact all_bands bits (assemble layout r') size paid

/-- One graph and comparator drawing for every accuracy band, chosen
before the universally quantified scale n = k-1. -/
theorem unweighted (h : ℕ) :
    ∃ (X E : Type) (_ : Fintype X) (_ : Fintype E) (G : E → X × X) (d₀ : X → Pt),
      let N := Fintype.card X
      Simple G ∧ gp d₀ ∧ (2^h)^3 ≤ N^2 ∧ N^2 ≤ 10^16*(2^h)^3 ∧
      ∀ n : ℕ, n ≤ h → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → Tolerance h n δ →
        ∀ d : X → Pt, (1-δ)*Precision.crossings G d₀ ≤ Precision.crossings G d →
        ∀ bits, Grid d bits → 2^(2^n/2) < 22+48*bits := by
  obtain ⟨A⟩ := Model.atlas h
  let D := Slots.data A
  obtain ⟨f,z,r⟩ := normalized D h (Slots.realized A)
  let W := rows D h f
  have c := Slots.small A
  obtain ⟨d₀,g,u⟩ := attainable W D.p D.m (valid D h f) ⟨z,r⟩
  obtain ⟨lo,hi⟩ := order_band (counts c f) c.labels
  refine ⟨Vertex W,Label W,inferInstance,inferInstance,ends W D.p D.m,d₀,
    simple W D.p D.m D.ne,g,by exact_mod_cast lo,by exact_mod_cast hi,?_⟩
  intro n size δ nn le tol d near bits grid
  exact plain_bits c (Slots.layout A) f size nn tol d
    ((mul_le_mul_of_nonneg_left u (sub_nonneg.mpr le)).trans near) bits grid
end MRCN.Band
