import MRCN.PlanarTurnOrder

/-! # Weighted representative bounds on both abstract fans -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Planar.TurnFan
open Split Finset
open Bundle (limit ceiling)
variable {X : Type} (t : Turns X) (ac : t.Acyclic)

def legs (z d v u e w : X) :=
  tick (t.cross (z,d) (u,e)) + tick (t.cross (z,d) (w,e)) +
  tick (t.cross (v,d) (u,e)) + tick (t.cross (v,d) (w,e))

theorem legs_swap (z d v u e w : X) : legs t z d v u e w = legs t u e w z d v := by
  unfold legs
  rw [t.law.symm (z,d) (u,e),t.law.symm (z,d) (w,e),
    t.law.symm (v,d) (u,e),t.law.symm (v,d) (w,e)]
  ac_rfl

theorem legs_same (z d v e w : X) : legs t z d v z e w = count t z d v e w := by
  have shared : ¬t.cross (z,d) (z,e) := fun h => (t.law.disjoint _ _ h).1 rfl
  rw [legs,no shared,zero_add,t.law.symm (z,d) (w,e),add_comm (tick _),count]

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (w : I → ℕ) (z : X) (d a : I → X)

def fanScore := Bundle.tally w (fun i j => count t z (d i) (a i) (d j) (a j))

include ac in
theorem fan_bound (o : I) (pos : ∀ i, 0 < w i) (heavy : (∑ i, w i) < 2 * w o) :
    fanScore t w z d a ≤ limit w o ∧
    (fanScore t w z d a = limit w o →
      ∀ {n : ℕ} (f : Fin n → I), Function.Injective f → (∀ i, f i ≠ o) →
        Ordinary t z (d ∘ f) (a ∘ f)) := by
  let s := fun i => t.side (a i) (d i) z
  obtain ⟨le,sat⟩ := Bundle.weighted w o pos heavy s
    (fun i j => count t z (d i) (a i) (d j) (a j)) (fun _ _ => pair_le t ac _ _ _ _ _)
  refine ⟨le,fun eq _ f inj away => ?_⟩
  obtain ⟨sep,full⟩ := sat eq
  have h (i) : s (f i) = !s o := by
    have := sep _ (away i)
    grind
  refine ⟨⟨!s o,h⟩,fun i j ne => ?_⟩
  simp only [Function.comp_apply, full _ _ (inj.ne ne),h,bne_self_eq_false,Bool.toNat_false,add_zero]

include ac in
theorem fan_gap (o : I) (pos : ∀ i, 0 < w i) (heavy : (∑ i, w i) < 2 * w o)
    (miss : fanScore t w z d a ≠ limit w o) :
    fanScore t w z d a + 2 ≤ limit w o := by
  have sym (i j) : count t z (d i) (a i) (d j) (a j) = count t z (d j) (a j) (d i) (a i) := by
    rw [← legs_same,legs_swap,legs_same]
  obtain ⟨m,hm⟩ := Bundle.doubled w _ sym
  obtain ⟨n,hn⟩ := Bundle.doubled w (fun _ _ => 2) (fun _ _ => rfl)
  have lt := lt_of_le_of_ne (fan_bound t ac w z d a o pos heavy).1 miss
  unfold fanScore limit at lt ⊢
  rw [hm,hn,mul_assoc] at lt ⊢
  omega

variable (v : J → ℕ) (u : X) (e b : J → X)

def across := ∑ i, ∑ j, w i * v j * legs t z (d i) (a i) u (e j) (b j)

omit [DecidableEq I] [DecidableEq J] in
theorem across_bound (pw : ∀ i, 0 < w i) (pv : ∀ j, 0 < v j) :
    across t w z d a v u e b ≤ (∑ i, w i) * (∑ j, v j) * 4 ∧
    (across t w z d a v u e b = (∑ i, w i) * (∑ j, v j) * 4 →
      ∀ i j, legs t z (d i) (a i) u (e j) (b j) = 4) := by
  have cap (i j) : legs t z (d i) (a i) u (e j) (b j) ≤ 4 :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (unit _) (unit _)) (unit _)) (unit _)
  have h (i : I) (j : J) (_ : j ∈ univ) := Nat.mul_le_mul_left (w i * v j) (cap i j)
  have row (i : I) (_ : i ∈ univ) := sum_le_sum (h i)
  have total : (∑ i, w i) * (∑ j, v j) * 4 = ∑ i, ∑ j, w i * v j * 4 := by
    simp only [sum_mul,mul_sum]
    exact sum_comm
  rw [total]
  refine ⟨sum_le_sum row,fun eq i j => ?_⟩
  have ri := (sum_eq_sum_iff_of_le row).mp eq i (mem_univ _)
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pw i) (pv j))
    ((sum_eq_sum_iff_of_le (h i)).mp ri j (mem_univ _))

theorem four_hits {p q f g : X} (h : legs t z p f u q g = 4) :
    t.cross (z,p) (u,q) ∧ t.cross (z,p) (g,q) ∧ t.cross (f,p) (u,q) ∧ t.cross (f,p) (g,q) := by
  unfold legs tick at h
  split_ifs at h <;> first | omega | exact ⟨by assumption,by assumption,by assumption,by assumption⟩

end MRCN.Planar.TurnFan
