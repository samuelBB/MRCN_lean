import MRCN.IncidenceReduction
import MRCN.ETRHardness

/-! From the computed snapshot rows to uniquely keyed incidences.
The marked sides are fixed to true, so a positive bit means "below".
Only the converse needs the recovery hypothesis, which `Raw.recovers` proves. -/
set_option autoImplicit false
namespace MRCN.Incidence.Wiring
open Arrangement Arrangement.Sweep Arrangement.Sweep.Raw
open Compute

def entries (L : List (List Bool)) : List (ℕ × ℕ × Bool) :=
  L.zipIdx.flatMap fun (r,c) => r.zipIdx.map fun (b,i) => (i,c,b)

variable {n : ℕ}

def source (D : Diagram n) : Input :=
  let L := (tableL D).1
  ⟨n,L.length,entries L⟩

def marked (n : ℕ) : Fin n → Bool := fun _ => true

theorem entries_mem (L : List (List Bool)) (i c : ℕ) (b : Bool) :
    (i,c,b) ∈ entries L ↔ ∃ r, L[c]? = some r ∧ r[i]? = some b := by
  constructor
  · intro h
    obtain ⟨⟨r,j⟩,hr,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨s,k⟩,hs,eq⟩ := List.mem_map.mp hm
    change (k,j,s) = (i,c,b) at eq
    cases eq
    exact ⟨r,List.mk_mem_zipIdx_iff_getElem?.mp hr,List.mk_mem_zipIdx_iff_getElem?.mp hs⟩
  · rintro ⟨r,hr,hb⟩
    exact List.mem_flatMap.mpr ⟨(r,c),List.mk_mem_zipIdx_iff_getElem?.mpr hr,
      List.mem_map.mpr ⟨(b,i),List.mk_mem_zipIdx_iff_getElem?.mpr hb,rfl⟩⟩

theorem source_unique (D : Diagram n) : (source D).UniqueKeys := by
  unfold Input.UniqueKeys
  simp only [source,entries,zip_by_position,List.flatMap_map,List.map_flatMap,List.map_map,
    Function.comp_def]
  apply List.nodup_flatMap.mpr
  constructor
  · intro c _
    apply (List.nodup_finRange _).map
    intro i j h
    exact Fin.ext (congrArg Prod.fst h)
  · apply (List.nodup_finRange _).imp
    intro c d ne x hx hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,eq⟩ := List.mem_map.mp hy
    exact ne (Fin.ext (congrArg Prod.snd eq.symm))

theorem snapshot (D : Diagram n) (v : Cell n) :
    (tableL D).1[(Serial.cellNum n v).val]? =
      some (List.ofFn (below (D.wiring (marked n)) v)) := by
  obtain ⟨a,b⟩ := tableL_rows D (marked n)
  cases v with
  | inl k => rw [Serial.cellNum_inl]; exact a k
  | inr e => rw [Serial.cellNum_inr]; exact b e

theorem row_width (D : Diagram n) (r : List Bool) (h : r ∈ (tableL D).1) : r.length = n := by
  obtain ⟨c,hc,hv⟩ := List.mem_iff_getElem.mp h
  obtain ⟨v,he⟩ := (Serial.cellNum n).surjective ⟨c,by rwa [← tableL_length D]⟩
  have hr := snapshot D v
  rw [he] at hr
  have h' : (tableL D).1[c]? = some r := by rw [List.getElem?_eq_getElem hc,hv]
  rw [← Option.some.inj (hr.symm.trans h'),List.length_ofFn]

theorem source_wf (D : Diagram n) : (source D).WellFormed := by
  intro i c b h
  obtain ⟨r,hr,hb⟩ := (entries_mem _ i c b).mp h
  obtain ⟨hc,eq⟩ := List.getElem?_eq_some_iff.mp hr
  have hi := (List.getElem?_eq_some_iff.mp hb).choose
  rw [row_width D r (eq ▸ List.getElem_mem hc)] at hi
  exact ⟨hi,hc⟩

theorem source_length (D : Diagram n) : (source D).signs.length = count n * n := by
  simp only [source,entries,List.length_flatMap]
  have eq : ((tableL D).1.zipIdx.map fun p => (p.1.zipIdx.map fun q =>
      (q.2,p.2,q.1)).length) = (tableL D).1.zipIdx.map (fun _ => n) := by
    apply List.map_congr_left
    rintro ⟨r,i⟩ h
    obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp h)
    simp [row_width D _ (List.getElem_mem hi)]
  rw [eq]
  simp [List.map_const',tableL_length,smul_eq_mul]

noncomputable def cellIndex (D : Diagram n) : Cell n ≃ Point (source D) :=
  (Serial.cellNum n).trans (finCongr (tableL_length D).symm)

theorem sign_at (D : Diagram n) (v : Cell n) (i : Fin n) (b : Bool) :
    (i.val,(cellIndex D v).val,b) ∈ (source D).signs ↔
      Sweep.table (D.wiring (marked n)) v i = b := by
  change (i.val,(Serial.cellNum n v).val,b) ∈ entries (tableL D).1 ↔ _
  rw [entries_mem,snapshot]
  simp [Sweep.table,Diagram.wiring,marked]

theorem source_iff (D : Diagram n) :
    (source D).Realizable ↔ ∃ F : Fin n → Form,
      (∀ i, Source.Genuine (F i)) ∧ fits (Sweep.table (D.wiring (marked n))) F := by
  constructor
  · rintro ⟨z,F,h⟩
    exact ⟨F,fun i => (h i).1,z ∘ cellIndex D,fun v i =>
      (h i).2 _ _ ((sign_at D v i _).mpr rfl)⟩
  · rintro ⟨F,gen,z,h⟩
    refine ⟨z ∘ (cellIndex D).symm,F,fun i => ⟨gen i,?_⟩⟩
    intro c b hb
    obtain ⟨v,rfl⟩ := (cellIndex D).surjective c
    rw [← (sign_at D v i b).mp hb,Function.comp_apply,Equiv.symm_apply_apply]
    exact h v i

theorem source_of_stretchable (D : Diagram n) (h : ETR.Stretchable D) :
    (source D).Realizable := by
  obtain ⟨D',hi,hw,⟨S⟩⟩ := h
  have perm : (tableL D).1.Perm (tableL D').1 := by
    show (initialRows (ranks D.initial) n ++ (emitL (ranks D.initial) D.word).1).Perm
      (initialRows (ranks D'.initial) n ++ (emitL (ranks D'.initial) D'.word).1)
    rw [← hi]
    exact (words_perm hw _).append_left _
  apply (source_iff D).mpr
  refine ⟨S.form (marked n),fun i => Or.inr ?_,?_⟩
  · simp [Stretch.form,marked]
  · rw [fits_iff,patterns_eq perm]
    exact (fits_iff _ _).mp (S.realizes _)

theorem stretchable_of_source (D : Diagram n) (rec : Recovers D (marked n))
    (h : (source D).Realizable) : ETR.Stretchable D := by
  obtain ⟨F,_,fit⟩ := (source_iff D).mp h
  exact rec ⟨F,((complete (D.wiring (marked n))).projective F).mp fit⟩

end MRCN.Incidence.Wiring
