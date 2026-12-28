import MRCN.FixedRows
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace MRCN.Template
open Slots Bypass Finset
open scoped Classical
variable {h : ℕ} (B : Bank (capacity h)) (p : Plan h)

/-- The two encodings use this same stock of affine forms (before sign
normalization) and point positions, including the two common poles. -/
def Stock (n : ℕ) :=
  ∃ (F : Finset Form) (Z : Finset Pt),
    F.card ≤ 37+17*n ∧ Z.card ≤ 78+38*n ∧
    (∀ i, lineAt B p i ∈ F) ∧ (∀ v, withPoles B p v ∈ Z)

theorem stock {K : ℕ} (small : ∀ i, (p i).val < capacity K) :
    Stock B p (capacity K) := by
  let f := B.pick ∘ p
  let ids := univ.image f
  have card : ids.card ≤ capacity K := by
    let bound := (univ.image p).image (fun i => i.val)
    have e : bound ⊆ range (capacity K) := by
      intro x a
      obtain ⟨i,b,rfl⟩ := mem_image.mp a
      obtain ⟨j,_,rfl⟩ := mem_image.mp b
      exact mem_range.mpr (small j)
    have w : bound.card = (univ.image p).card := card_image_of_injective _ Fin.val_injective
    have sz := card_le_card e
    rw [card_range,w] at sz
    unfold ids f
    rw [← image_image]
    exact card_image_le.trans sz
  let common : (Fin 8 × Slots.Side) ⊕ Fin 5 → Line B.height :=
    Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  let lines := univ.image common ∪ (ids ×ˢ (univ : Finset Reg)).image
    (fun w => (Sum.inr (Sum.inr w) : Line B.height))
  let pts := univ.image (fun a : Shared => (Sum.inl (Sum.inl a) : Lab B.height)) ∪
    (ids ×ˢ (univ : Finset Local)).image (fun w => (Sum.inl (Sum.inr w) : Lab B.height))
  have cs : lines.card ≤ 37+17*capacity K := by
    refine (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans ?_) (card_image_le.trans ?_))
    · simp [Slots.Side]
    · rw [card_product,card_univ,show Fintype.card Reg = 17 by simp [Reg,Slots.Side],mul_comm]
      exact Nat.mul_le_mul_left _ card
  have ps : pts.card ≤ 76+38*capacity K := by
    refine (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans ?_) (card_image_le.trans ?_))
    · simp [Shared,Grid9]
    · rw [card_product,card_univ,show Fintype.card Local = 38 by simp [Local,Grid9],mul_comm]
      exact Nat.mul_le_mul_left _ card
  refine ⟨lines.image (form B.A), insert B.P (insert B.M (pts.image (point B.A))),
    card_image_le.trans cs,?_,?_,?_⟩
  · have a := card_insert_le B.M (pts.image (point B.A))
    have b := card_insert_le B.P (insert B.M (pts.image (point B.A)))
    have c : (pts.image (point B.A)).card ≤ pts.card := card_image_le
    omega
  · intro r
    apply mem_image_of_mem
    rcases r with a|a|⟨i,a⟩
    · exact mem_union_left _ (mem_image.mpr ⟨.inl a,mem_univ _,rfl⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨.inr a,mem_univ _,rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(f i,a),mem_product.mpr
        ⟨mem_image_of_mem _ (mem_univ _),mem_univ _⟩,rfl⟩)
  · intro v
    unfold withPoles
    split
    · exact mem_insert_self _ _
    split
    · exact mem_insert_of_mem (mem_insert_self _ _)
    rename_i np nm
    apply mem_insert_of_mem
    apply mem_insert_of_mem
    apply mem_image_of_mem
    rcases v with (a|⟨i,a⟩)|b
    · exact mem_union_left _ (mem_image.mpr ⟨a,mem_univ _,rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(f i,a),mem_product.mpr
        ⟨mem_image_of_mem _ (mem_univ _),mem_univ _⟩,rfl⟩)
    · cases b
      · exact (nm rfl).elim
      · exact (np rfl).elim
end MRCN.Template
