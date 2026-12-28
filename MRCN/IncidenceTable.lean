import MRCN.IncidenceCopyOrder
import MRCN.IncidenceTestRows

/-! One chain numbering for the copy and test parts of the emitted table. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Incidence.Compute
open Bounded
open scoped Classical

variable {I V : Type} [Fintype I] [Fintype V] (R : I → Finset V) (pos : I → V → Bool)
    (D : Input) (bn : Base I V → ℕ)
    (counts : ∀ x, cnt R pos x = (fiber (uses D) (bn x)).length)

theorem chainWitness_injective (hb : Function.Injective bn) (bound : ∀ x, bn x < baseCount D) :
    Function.Injective (chainWitness R pos (uses D) bn counts (baseCount D)) := by
  rintro (x | ⟨n,j,c⟩) (y | ⟨m,l,d⟩) h <;> simp only [chainWitness,corner] at h
  · exact congrArg Sum.inl (hb h)
  · have := bound x
    omega
  · have := bound y
    omega
  · have he : chainIndex R pos (uses D) bn counts n = chainIndex R pos (uses D) bn counts m := by omega
    have hj : j = l := Fin.ext (by omega)
    have hc : c = d := Fin.ext (by omega)
    rw [chainIndex_injective R pos _ bn counts hb he, hj, hc]

def readers (a : Use R → Node R pos) : Bounded.Row R pos → List (Wit R pos × Bool)
  | .inl (n,r) => signedCopy R pos n r
  | .inr (t,s) => assignedLeaves R pos a t s

theorem readers_spec (a : Use R → Node R pos) (base : ∀ u, (a u).1 = pt R pos u)
    (r : Bounded.Row R pos) (w : Wit R pos) (b : Bool) :
    (w,b) ∈ readers R pos a r ↔ sgnWith R pos a r w = some b := by
  rcases r with ⟨n,i⟩ | ⟨t,s⟩
  · exact signedCopy_spec R pos n i w b
  · exact assignedLeaves_spec R pos a base t s w b

def numbered (a : Use R → Node R pos) (r : Bounded.Row R pos) : List Sign :=
  (readers R pos a r).map (Prod.map (chainWitness R pos (uses D) bn counts (baseCount D)) id)

variable (tn : Bounded.Test R ≃ Fin (tests D).length) (a : Use R ≃ Node R pos)
    (order : ∀ t k, chainIndex R pos (uses D) bn counts (a (t,k)) = 4 * (tn t).val + k.val)

include order in
theorem ordered_tests (t : Bounded.Test R) :
    (List.finRange 6).map (fun i => numbered R pos D bn counts a (.inr (t,patternAt i))) =
      testRows (baseCount D) (tn t).val := by
  simp only [numbered, readers, assignedLeaves, List.map_flatMap, List.map_map,
    Function.comp_def, Prod.map_apply, leaf, chainWitness, order, id_eq, patternAt]
  rfl

include order in
theorem table_mem (r : List Sign) :
    r ∈ table D ↔ ∃ i, numbered R pos D bn counts a i = r := by
  have copy (n : Node R pos) :
      (List.finRange 3).map (fun j => numbered R pos D bn counts a (.inl (n,j))) =
        copyRows (baseCount D) (uses D) (bn n.1) (chainIndex R pos (uses D) bn counts n) :=
    copyRows_encoding R pos (uses D) bn counts (baseCount D) n
  have test := ordered_tests R pos D bn counts tn a order
  rw [table, List.mem_append]
  constructor
  · rintro (hc | ht)
    · obtain ⟨⟨x,i⟩,hi,hr⟩ := List.mem_flatMap.mp hc
      have hx := List.mk_mem_zipIdx_iff_getElem?.mp hi
      obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hx
      have hdiv : i / 4 < (tests D).length := by rw [use_count] at lt; omega
      obtain ⟨t,et⟩ := tn.surjective ⟨i / 4,hdiv⟩
      let k : Fin 4 := ⟨i % 4,by omega⟩
      let n := a (t,k)
      have ei : chainIndex R pos (uses D) bn counts n = i := by
        unfold n
        rw [order, et]
        simp only [k]
        omega
      have ex := (chainIndex_spec R pos (uses D) bn counts n).1
      rw [ei,hx] at ex
      have h := copy n
      rw [ei, ← Option.some.inj ex] at h
      change r ∈ copyRows _ _ x i at hr
      rw [← h] at hr
      obtain ⟨j,_,hj⟩ := List.mem_map.mp hr
      exact ⟨.inl (n,j),hj⟩
    · obtain ⟨i,hi,hr⟩ := List.mem_flatMap.mp ht
      obtain ⟨t,et⟩ := tn.surjective ⟨i,List.mem_range.mp hi⟩
      have h := test t
      rw [et] at h
      rw [← h] at hr
      obtain ⟨j,_,hj⟩ := List.mem_map.mp hr
      exact ⟨.inr (t,patternAt j),hj⟩
  · rintro ⟨(⟨n,j⟩ | ⟨t,s⟩),rfl⟩
    · left
      refine List.mem_flatMap.mpr ⟨(bn n.1,chainIndex R pos (uses D) bn counts n),
        List.mk_mem_zipIdx_iff_getElem?.mpr (chainIndex_spec R pos _ bn counts n).1, ?_⟩
      change _ ∈ copyRows _ _ _ _
      rw [← copy]
      exact List.mem_map_of_mem (List.mem_finRange j)
    · right
      obtain ⟨j,rfl⟩ := patternAt_bijective.2 s
      refine List.mem_flatMap.mpr ⟨(tn t).val,List.mem_range.mpr (tn t).isLt,?_⟩
      rw [← test]
      exact List.mem_map_of_mem (List.mem_finRange j)

/-- Strict realization of a list of signed rows. Repeated rows can reuse a line. -/
def TableRealizes (rs : List (List Sign)) : Prop :=
  ∃ z : ℕ → Pt, ∀ r ∈ rs, ∃ L : Form, Source.Genuine L ∧
    ∀ i b, (i,b) ∈ r → if b then 0 < L.val (z i) else L.val (z i) < 0

include order in
theorem ordered_table_iff (hb : Function.Injective bn) (bound : ∀ x, bn x < baseCount D)
    (base : ∀ u, (a u).1 = pt R pos u) :
    TableRealizes (table D) ↔ Orig R pos := by
  let f := chainWitness R pos (uses D) bn counts (baseCount D)
  have hf : Function.Injective f := chainWitness_injective R pos D bn counts hb bound
  have mem := table_mem R pos D bn counts tn a order
  have spec := readers_spec R pos a base
  rw [← bounded_iff_with R pos a base]
  constructor
  · rintro ⟨z,h⟩
    have line (i : Bounded.Row R pos) := h _ ((mem _).mpr ⟨i,rfl⟩)
    choose L hL using line
    refine ⟨z ∘ f,L,fun i => ⟨(hL i).1,?_⟩⟩
    intro w b hw
    exact (hL i).2 (f w) b (List.mem_map.mpr ⟨(w,b),(spec i w b).mpr hw,rfl⟩)
  · rintro ⟨z,L,h⟩
    let Z := Function.extend f z (fun _ => (0,0))
    have ext (w) : Z (f w) = z w := hf.extend_apply _ _ _
    refine ⟨Z,?_⟩
    intro r hr
    obtain ⟨i,rfl⟩ := (mem r).mp hr
    refine ⟨L i,(h i).1,?_⟩
    intro j b hj
    obtain ⟨⟨w,c⟩,hw,he⟩ := List.mem_map.mp hj
    change (f w,c) = (j,b) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rw [ext]
    exact (h i).2 w c ((spec i w c).mp hw)

/-- It suffices to enumerate tests and their four uses in input order. -/
theorem table_iff (hb : Function.Injective bn) (bound : ∀ x, bn x < baseCount D)
    (testNo : Bounded.Test R ≃ Fin (tests D).length)
    (useNo : Use R ≃ Fin (uses D).length)
    (labels : ∀ u, (uses D)[(useNo u).val]? = some (bn (pt R pos u)))
    (layout : ∀ t k, (useNo (t,k)).val = 4 * (testNo t).val + k.val) :
    TableRealizes (table D) ↔ Orig R pos := by
  have h := chain_counts R pos (uses D) bn useNo labels hb
  obtain ⟨assign,ha⟩ := ordered_nodes R pos (uses D) bn h useNo labels hb
  exact ordered_table_iff R pos D bn h testNo assign
    (fun t k => (ha (t,k)).2.trans (layout t k)) hb bound (fun u => (ha u).1)

end MRCN.Incidence.Compute
