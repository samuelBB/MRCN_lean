import MRCN.PlanarTurnPair
import MRCN.PlanarFAS

/-! # The transversal supplies a linear order in Theorem 3.7, part ii -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Planar.TurnFan
open Split Finset
open scoped Classical
variable {X : Type} (t : Turns X) (ac : t.Acyclic)

theorem radial_trans {z u a b c : X} (nd : [z,u,a,b,c].Nodup)
    (ab : t.side z u a = t.side z u b) (bc : t.side z u b = t.side z u c)
    (same : t.side z a b = t.side z b c) : t.side z a c = t.side z a b := by
  have gp := t.gp z u a b c nd
  simp at nd
  rw [t.cyc z a b (by simp; grind),t.cyc z b c (by simp; grind),
    t.cyc z c a (by simp; grind),t.last_rev z a c (by simp; grind),ab,bc,same] at gp
  have bits : ∀ p q s : Bool, varied (p == s) (p == s) ((!q) == s) → q = p := by
    unfold varied
    decide
  exact (bits _ _ _ gp).trans same.symm

variable {n : ℕ}

private theorem perm_of_relation (R : Fin n → Fin n → Prop)
    (ir : ∀ i, ¬ R i i) (tr : ∀ i j k, R i j → R j k → R i k)
    (total : ∀ i j, i ≠ j → R i j ∨ R j i) :
    ∃ π : Equiv.Perm (Fin n), ∀ i j, (π i).val < (π j).val ↔ R i j := by
  let pred := fun i => univ.filter fun j => R j i
  let key := fun i => (pred i).card
  have inc (i j) (h : R i j) : key i < key j := by
    apply card_lt_card
    have sub : pred i ⊆ pred j := fun k hk =>
      mem_filter.mpr ⟨mem_univ _,tr k i j (mem_filter.mp hk).2 h⟩
    rw [ssubset_iff_of_subset sub]
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,fun hi => ir i (mem_filter.mp hi).2⟩
  have inj : Function.Injective key := by
    intro i j eq
    by_contra ne
    exact (total i j ne).elim (fun h => (inc i j h).ne eq) (fun h => (inc j i h).ne eq.symm)
  obtain ⟨π,ord⟩ := perm_of_key key inj
  refine ⟨π,fun i j => ⟨fun h => ?_,fun h => ord i j (inc i j h)⟩⟩
  have ne : i ≠ j := fun e => h.ne (congrArg (fun k => (π k).val) e)
  exact (total i j ne).resolve_right (fun x => h.not_gt (ord j i (inc j i x)))

include ac in
/-- Either direction of the radial order, with a single crossing
transversal. Only distinct interiors need to be supplied. -/
theorem transversal {z u v : X} {d : Fin n → X}
    (inj : Function.Injective d) (hits : ∀ i, t.cross (z,d i) (u,v)) (s : Bool) :
    ∃ π : Equiv.Perm (Fin n), ∀ i j, i ≠ j →
      ((π i).val < (π j).val ↔ t.side z (d i) (d j) = s) := by
  have nd (i) : [z,d i,u,v].Nodup := (hits i).1
  have common (i) : t.side z u (d i) = t.side u v z := by
    have h := (signs t ac (hits i)).2.2
    have hi := nd i
    simp at hi
    rw [t.last_rev z (d i) u (by simp; grind)]
    grind
  let R := fun i j => i ≠ j ∧ t.side z (d i) (d j) = s
  have rev (i j) (ne : i ≠ j) : t.side z (d j) (d i) = !t.side z (d i) (d j) := by
    have hi := nd i
    have hj := nd j
    have de := inj.ne ne
    simp at hi hj
    exact t.last_rev _ _ _ (by simp; grind)
  have tr (i j k) (h : R i j) (g : R j k) : R i k := by
    obtain ⟨ij,first⟩ := h
    obtain ⟨jk,second⟩ := g
    have ik : i ≠ k := by
      rintro rfl
      have := rev i j ij
      grind
    have hi := nd i
    have hj := nd j
    have hk := nd k
    have := inj.ne ij
    have := inj.ne jk
    have := inj.ne ik
    simp at hi hj hk
    refine ⟨ik, (radial_trans t (z := z) (u := u) (a := d i) (b := d j) (c := d k)
      (by simp; grind) ((common i).trans (common j).symm) ((common j).trans (common k).symm)
      (first.trans second.symm)).trans first⟩
  have total (i j) (ne : i ≠ j) : R i j ∨ R j i := by
    unfold R
    rw [rev i j ne]
    cases s <;> grind
  obtain ⟨π,h⟩ := perm_of_relation R (fun i a => a.1 rfl) tr total
  exact ⟨π,fun i j ne => (h i j).trans (and_iff_right ne)⟩

include ac in
theorem terminal_side {z d v e w : X} {c : Bool}
    (s : t.side v d z = c) (q : t.side w e z = c) (h : count t z d v e w = 2) :
    t.side v d w = c ↔ t.side z e d = c := by
  obtain ⟨tt,mix⟩ := tight t ac (s.trans q.symm) h
  have ⟨_,a,b⟩ := signs t ac tt
  rcases mix with l|r
  · have ⟨p,k,_⟩ := signs t ac l
    cases c <;> grind
  · have nd : [w,e,z,d].Nodup := r.1
    simp at nd
    have rev := t.last_rev z d e (by simp; grind)
    have ⟨p,k,_⟩ := signs t ac r
    have sep := (sides t tt).2
    cases c <;> grind

include ac in
theorem fan_order {z u v : X} {d w : Fin n → X} {c : Bool}
    (inj : Function.Injective d) (hits : ∀ i, t.cross (z,d i) (u,v))
    (same : ∀ i, t.side (w i) (d i) z = c)
    (sat : ∀ i j, i ≠ j → count t z (d i) (w i) (d j) (w j) = 2) :
    ∃ π : Equiv.Perm (Fin n), ∀ i j, i ≠ j →
      (t.side (w i) (d i) (w j) = c ↔ (π j).val < (π i).val) := by
  obtain ⟨π,h⟩ := transversal t ac inj hits c
  exact ⟨π,fun i j ne => (terminal_side t ac (same i) (same j) (sat i j ne)).trans
    (h j i ne.symm).symm⟩

end MRCN.Planar.TurnFan
