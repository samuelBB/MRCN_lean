import MRCN.IncidenceCompute

/-! Test rows in compiler order, before and after numbering their witnesses. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Incidence.Compute
open Bounded
open scoped Classical

variable {I V : Type} [Fintype I] [Fintype V] (R : I → Finset V) (pos : I → V → Bool)

def assignedLeaves (a : Use R → Node R pos) (t : Bounded.Test R) (s : Six) : List (Wit R pos × Bool) :=
  (List.finRange 4).flatMap fun k =>
    (List.finRange 3).map fun j => (leaf R pos (a (t,k)) j, s.val k)

theorem assignedLeaves_spec (a : Use R → Node R pos) (base : ∀ u, (a u).1 = pt R pos u)
    (t : Bounded.Test R) (s : Six) (w : Wit R pos) (b : Bool) :
    (w,b) ∈ assignedLeaves R pos a t s ↔ sgnWith R pos a (.inr (t,s)) w = some b := by
  simp only [assignedLeaves, List.mem_flatMap, List.mem_map, List.mem_finRange,
    true_and, Prod.mk.injEq]
  rcases w with x | ⟨n,j,c⟩
  · simp [leaf,sgnWith]
  simp only [leaf, Sum.inr.injEq, Prod.mk.injEq, sgnWith]
  split
  · rename_i h
    constructor
    · rintro ⟨k, l, ⟨hk, _⟩, rfl⟩
      have e := congrArg Sigma.fst (h.2.choose_spec.trans hk.symm)
      rw [base, base] at e
      rw [pt_inj R pos t _ _ e]
    · intro hb
      exact ⟨h.2.choose, j, ⟨h.2.choose_spec, rfl, h.1.symm⟩, Option.some.inj hb⟩
  · rename_i h
    simp only [reduceCtorEq, iff_false]
    rintro ⟨k,l,⟨hk,_,hc⟩,_⟩
    exact h ⟨hc.symm,k,hk⟩

def signedLeaves := assignedLeaves R pos (nodeOf R pos)

theorem signedLeaves_spec (t : Bounded.Test R) (s : Six) (w : Wit R pos) (b : Bool) :
    (w,b) ∈ signedLeaves R pos t s ↔ sgn R pos (.inr (t,s)) w = some b := by
  rw [← sgnWith_nodeOf]
  exact assignedLeaves_spec R pos _ (fun _ => rfl) t s w b

def witnessNumber (B : ℕ) (bn : Base I V → ℕ) (tn : Bounded.Test R → ℕ) : Wit R pos → ℕ
  | .inl x => bn x
  | .inr (n,j,c) =>
    let u := useOf R pos n
    corner B (4 * tn u.1 + u.2.val) c.val j.val

theorem useOf_injective : Function.Injective (useOf R pos) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  let f (z : Base I V) := (Fintype.equivFin {u : Use R // pt R pos u = z}).symm
  change (f x i).val = (f y j).val at h
  have e : x = y := (f x i).property.symm.trans ((congrArg (pt R pos) h).trans (f y j).property)
  subst y
  have hij := (f x).injective (Subtype.ext h)
  rw [hij]

theorem witnessNumber_injective (B : ℕ) (bn : Base I V → ℕ) (tn : Bounded.Test R → ℕ)
    (hb : Function.Injective bn) (bound : ∀ x, bn x < B) (ht : Function.Injective tn) :
    Function.Injective (witnessNumber R pos B bn tn) := by
  rintro (x | ⟨n,j,c⟩) (y | ⟨m,l,d⟩) h <;> simp only [witnessNumber,corner] at h
  · exact congrArg Sum.inl (hb h)
  · have := bound x
    omega
  · have := bound y
    omega
  · have he : useOf R pos n = useOf R pos m := by
      apply Prod.ext
      · apply ht
        omega
      · apply Fin.ext
        omega
    have hj : j = l := Fin.ext (by omega)
    have hc : c = d := Fin.ext (by omega)
    rw [useOf_injective R pos he, hj, hc]

theorem signedLeaves_encoding (B : ℕ) (bn : Base I V → ℕ) (tn : Bounded.Test R → ℕ) (t : Bounded.Test R)
    (s : Six) (code : ℕ) (bits : ∀ k : Fin 4, code.testBit k.val = s.val k) :
    (signedLeaves R pos t s).map (Prod.map (witnessNumber R pos B bn tn) id) =
      (List.range 4).flatMap fun k => triple B (4 * tn t + k) 1 (fun _ => code.testBit k) := by
  simp only [signedLeaves, assignedLeaves, List.map_flatMap, List.map_map, Function.comp_def, Prod.map_apply,
    leaf, witnessNumber, useOf_nodeOf, id_eq, ← bits]
  rfl

def patternAt (i : Fin 6) : Six :=
  ⟨fun k => masks[i.val].testBit k.val, by
    apply (masks_spec (fun k => masks[i.val].testBit k.val)).mp
    exact ⟨⟨masks[i.val], (by decide +kernel : ∀ j : Fin 6, masks[j.val] < 16) i⟩,
      List.getElem_mem _, fun _ => rfl⟩⟩

theorem patternAt_bijective : Function.Bijective patternAt := by
  constructor
  · have unique : ∀ i j : Fin 6, (∀ k : Fin 4,
        masks[i.val].testBit k.val = masks[j.val].testBit k.val) → i = j := by decide +kernel
    exact fun i j e => unique i j (congrFun (congrArg Subtype.val e))
  · intro s
    obtain ⟨c,hc,bits⟩ := (masks_spec s.val).mpr s.property
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hc
    refine ⟨⟨i,hi⟩, Subtype.ext (funext fun k => ?_)⟩
    change masks[i].testBit k.val = s.val k
    rw [he, bits]

theorem testRows_encoding (B : ℕ) (bn : Base I V → ℕ) (tn : Bounded.Test R → ℕ)
    (t : Bounded.Test R) :
    (List.finRange 6).map (fun i =>
      (signedLeaves R pos t (patternAt i)).map (Prod.map (witnessNumber R pos B bn tn) id)) =
      testRows B (tn t) := by
  have e (i : Fin 6) := signedLeaves_encoding R pos B bn tn t (patternAt i)
    masks[i.val] (fun _ => rfl)
  simp only [e]
  rfl

end MRCN.Incidence.Compute
