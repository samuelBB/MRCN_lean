import MRCN.IncidenceInput

/-! Keep row positions when passing from signed tables to weighted graphs. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Incidence.Compute
open Bounded
open scoped Classical

theorem zip_by_position {X : Type} (xs : List X) :
    xs.zipIdx = (List.finRange xs.length).map fun i => (xs[i.val],i.val) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

theorem enumeration {X : Type} [Fintype X] (xs : List X)
    (all : ∀ x, x ∈ xs) (size : xs.length = Fintype.card X) :
    ∃ e : X ≃ Fin xs.length, ∀ x, xs[(e x).val] = x := by
  let f : Fin xs.length → X := fun i => xs[i.val]
  have surj : Function.Surjective f := by
    intro x
    obtain ⟨i,hi,h⟩ := List.mem_iff_getElem.mp (all x)
    exact ⟨⟨i,hi⟩,h⟩
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨surj,by simpa using size⟩)
  exact ⟨e.symm,e.apply_symm_apply⟩

theorem map_positions {X Y : Type} [Fintype X] (xs : List X) (ys : List Y) (f : X → Y)
    (all : ∀ x, x ∈ xs) (size : ys.length = Fintype.card X) (eq : xs.map f = ys) :
    ∃ e : X ≃ Fin ys.length, ∀ x, ys[(e x).val] = f x := by
  subst ys
  obtain ⟨e,he⟩ := enumeration xs all (by simpa using size)
  refine ⟨e.trans (finCongr (by simp)), fun x => ?_⟩
  rw [List.getElem_map]
  exact congrArg f (he x)

variable {I V : Type} [Fintype I] [Fintype V] (R : I → Finset V) (pos : I → V → Bool)
    (D : Input) (bn : Base I V → ℕ)
    (counts : ∀ x, cnt R pos x = (fiber (uses D) (bn x)).length)
    (tn : Bounded.Test R ≃ Fin (tests D).length) (a : Use R ≃ Node R pos)
    (order : ∀ t k, chainIndex R pos (uses D) bn counts (a (t,k)) = 4 * (tn t).val + k.val)

include order in
theorem row_positions :
    ∃ e : Bounded.Row R pos ≃ Fin (table D).length,
      ∀ r, (table D)[(e r).val] = numbered R pos D bn counts a r := by
  let atPos (i : Fin (uses D).length) : Node R pos :=
    a (tn.symm ⟨i.val / 4,by have h := use_count D; omega⟩,
      ⟨i.val % 4,by omega⟩)
  have index (i) : chainIndex R pos (uses D) bn counts (atPos i) = i.val := by
    unfold atPos
    rw [order,tn.apply_symm_apply]
    dsimp
    omega
  have covers (n : Node R pos) : ∃ i, atPos i = n := by
    obtain ⟨⟨t,k⟩,rfl⟩ := a.surjective n
    refine ⟨⟨4*(tn t).val+k.val,by rw [use_count]; omega⟩,?_⟩
    unfold atPos
    apply congrArg a
    apply Prod.ext
    · apply tn.injective
      simp only [Equiv.apply_symm_apply]
      apply Fin.ext
      dsimp
      omega
    · apply Fin.ext
      dsimp
      omega
  let copies (i) : List (Bounded.Row R pos) :=
    (List.finRange 3).map fun j => .inl (atPos i,j)
  let signs (i) : List (Bounded.Row R pos) :=
    (List.finRange 6).map fun j => .inr (tn.symm i,patternAt j)
  let rs := (List.finRange (uses D).length).flatMap copies ++
    (List.finRange (tests D).length).flatMap signs
  apply map_positions rs
  · rintro (⟨n,j⟩ | ⟨t,s⟩)
    · obtain ⟨i,rfl⟩ := covers n
      exact List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩⟩)
    · obtain ⟨j,rfl⟩ := patternAt_bijective.2 s
      exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨tn t,List.mem_finRange _,List.mem_map.mpr ⟨j,List.mem_finRange j,by simp⟩⟩)
  · rw [table_count,card_row,Fintype.card_congr tn,Fintype.card_fin]
  · simp only [rs,List.map_append,List.map_flatMap,table,zip_by_position,List.flatMap_map]
    congr 1
    · apply List.flatMap_congr
      intro i _
      have h := copyRows_encoding R pos (uses D) bn counts (baseCount D) (atPos i)
      have hx := (chainIndex_spec R pos (uses D) bn counts (atPos i)).1
      rw [index,List.getElem?_eq_getElem i.isLt] at hx
      rw [index,← Option.some.inj hx] at h
      simp only [copies,List.map_map]
      exact h
    · rw [← List.map_coe_finRange, List.flatMap_map]
      apply List.flatMap_congr
      intro i _
      have h := ordered_tests R pos D bn counts tn a order (tn.symm i)
      rw [tn.apply_symm_apply] at h
      simp only [signs,List.map_map]
      exact h

end MRCN.Incidence.Compute
