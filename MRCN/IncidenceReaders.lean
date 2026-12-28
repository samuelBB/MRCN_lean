import MRCN.IncidencePositions

/-! Reader enumerations for the ordered weighted rows. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace MRCN.Incidence.Compute
open Bounded
open scoped Classical

variable {I V : Type} [Fintype I] [Fintype V] (R : I → Finset V) (pos : I → V → Bool)
    (a : Use R ≃ Node R pos)

theorem copy_nodup (n : Node R pos) (i : Fin 3) :
    ((signedCopy R pos n i).map Prod.fst).Nodup := by
  have three : List.finRange 3 = [0,1,2] := rfl
  cases hn : Bounded.next R pos n with
  | none =>
    by_cases h : n.2.val = 0 <;> simp [signedCopy,h,hn,signedTriple,three]
  | some m =>
    have ne : n ≠ m := by
      intro he
      subst m
      have := ((next_iff R pos n n).mpr hn).2
      omega
    by_cases h : n.2.val = 0 <;>
      simp [signedCopy,h,hn,signedTriple,three,ne,Ne.symm ne]

theorem readers_nodup (r : Bounded.Row R pos) :
    ((readers R pos a r).map Prod.fst).Nodup := by
  rcases r with ⟨n,i⟩ | ⟨t,s⟩
  · exact copy_nodup R pos n i
  simp only [readers,assignedLeaves,List.map_flatMap,List.map_map,Function.comp_def]
  apply List.nodup_flatMap.mpr
  constructor
  · intro k _
    exact (List.nodup_finRange _).map (by intro j l h; simpa [leaf] using h)
  · apply (List.nodup_finRange _).imp
    intro k l ne x hx hy
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨m,_,he⟩ := List.mem_map.mp hy
    exact ne (Prod.mk.inj (a.injective (Prod.mk.inj (Sum.inr.inj he)).1)).2.symm

def orderedRow (r : Bounded.Row R pos) : MRCN.Row (Wit R pos) where
  k := 0
  A := fun _ => 0
  B := fun _ => 0
  R := ((readers R pos a r).map Prod.fst).toFinset
  pos := fun w => decide (sgnWith R pos a r w = some true)

theorem reader_card (r : Bounded.Row R pos) :
    (orderedRow R pos a r).R.card = (readers R pos a r).length := by
  exact (List.toFinset_card_of_nodup (readers_nodup R pos a r)).trans (List.length_map _)

variable (base : ∀ u, (a u).1 = pt R pos u)

include base in
theorem reader_mem (r : Bounded.Row R pos) (w : Wit R pos) :
    w ∈ (orderedRow R pos a r).R ↔ sgnWith R pos a r w ≠ none := by
  simp only [orderedRow,List.mem_toFinset,List.mem_map,Option.ne_none_iff_exists']
  constructor
  · rintro ⟨⟨v,b⟩,hv,rfl⟩
    exact ⟨b,(readers_spec R pos a base r v b).mp hv⟩
  · rintro ⟨b,hb⟩
    exact ⟨(w,b),(readers_spec R pos a base r w b).mpr hb,rfl⟩

include base in
theorem ordered_feasible : Weighted.Feasible (orderedRow R pos a) ↔ Orig R pos := by
  rw [← bounded_iff_with R pos a base]
  constructor
  · rintro ⟨z,L,h⟩
    refine ⟨z,L,fun r => ⟨(h r).1,fun w b hb => ?_⟩⟩
    have hw := (reader_mem R pos a base r w).mpr (by rw [hb]; simp)
    have := (h r).2 w hw
    cases b <;> simpa [orderedRow,hb] using this
  · rintro ⟨z,L,h⟩
    refine ⟨z,L,fun r => ⟨(h r).1,fun w hw => ?_⟩⟩
    obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp ((reader_mem R pos a base r w).mp hw)
    have := (h r).2 w b hb
    cases b <;> simpa [orderedRow,hb] using this

def readerList (r : Bounded.Row R pos) : List ↥(orderedRow R pos a r).R :=
  (readers R pos a r).attach.map fun p => ⟨p.val.1,
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨p.val,p.property,rfl⟩)⟩

theorem readerList_length (r : Bounded.Row R pos) :
    (readerList R pos a r).length = (orderedRow R pos a r).R.card := by
  simp [readerList,reader_card]

theorem readerList_all (r : Bounded.Row R pos) (v : ↥(orderedRow R pos a r).R) :
    v ∈ readerList R pos a r := by
  obtain ⟨p,hp,he⟩ := List.mem_map.mp (List.mem_toFinset.mp v.property)
  exact List.mem_map.mpr ⟨⟨p,hp⟩,List.mem_attach _ _,Subtype.ext he⟩

include base in
theorem readerList_map (r : Bounded.Row R pos) (vn : Wit R pos → ℕ) :
    ((readerList R pos a r).map fun v => (vn v.val,(orderedRow R pos a r).pos v.val)) =
    (readers R pos a r).map (Prod.map vn id) := by
  rw [readerList,List.map_map]
  conv_rhs => rw [← List.attach_map_val]
  apply List.map_congr_left
  rintro ⟨⟨w,b⟩,hw⟩ _
  have h := (readers_spec R pos a base r w b).mp hw
  cases b <;> simp [orderedRow,h]

end MRCN.Incidence.Compute
