import MRCN.StackBinary
import MRCN.ETRWeighted

/-! Interpret the C.3 bit format at an integer threshold, including odd
doubled cutoffs. The coordinate formula only reads the edge list. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Incidence.Compute.Output
open Finset Arrangement.Serial
open scoped Classical

/-- Each proper crossing contributes its weight product exactly once. -/
theorem integer_score {X : Type} {m : ℕ} (G : Fin m → X × X) (w : Fin m → ℕ) (d : X → Pt) :
    ∃ n : ℕ, Weighted.score G w d = (n : ℝ) := by
  let e := Graph.draw G d
  let f (i j : Fin m) : ℕ := if i < j ∧ Cross (e i).1 (e i).2 (e j).1 (e j).2
    then w i * w j else 0
  have pair (i j : Fin m) :
      (w i : ℝ)*w j*hit (e i) (e j) = (f i j : ℝ) + f j i := by
    rcases lt_trichotomy i j with h | h | h
    · simp [f,h,not_lt_of_ge h.le,hit,cr,mark,mul_ite]
    · subst j; simp [f,hit]
    · unfold hit
      rw [cr_swap,mul_comm (w i : ℝ)]
      simp [f,h,not_lt_of_ge h.le,cr,mark,mul_ite]
  refine ⟨∑ i, ∑ j, f i j, ?_⟩
  rw [Weighted.asSum,Weighted.sumScore]
  change (∑ i, ∑ j, (w i : ℝ)*w j*hit (e i) (e j))/2 = _
  simp only [pair,sum_add_distrib,Nat.cast_sum]
  rw [sum_comm (f := fun i j => (f j i : ℝ))]
  ring

variable (o : Output)

def threshold := (o.twiceCutoff + 1) / 2

theorem integer_iff (h : o.Valid) :
    o.Attains ↔ ∃ d, (o.threshold : ℝ) ≤ Weighted.score (o.ends h) o.weight d := by
  have test (d : o.Vertex → Pt) :
      (o.twiceCutoff : ℝ) ≤ 2 * Weighted.score (o.ends h) o.weight d ↔
      (o.threshold : ℝ) ≤ Weighted.score (o.ends h) o.weight d := by
    obtain ⟨n,hn⟩ := integer_score (o.ends h) o.weight d
    rw [hn]
    norm_cast
    unfold threshold
    omega
  constructor
  · rintro ⟨_,d,_,s⟩
    exact ⟨d,(test d).mp s⟩
  · rintro ⟨d,s⟩
    obtain ⟨d',gp,le⟩ := Weighted.improve (o.ends h) o.weight d
    exact ⟨h,d',gp,(test d').mpr (s.trans le)⟩

def instanceGraph : Split.Encoded.Input :=
  ⟨List.range o.vertices, o.edges.map fun e => (e.1,e.2.1)⟩

def fees := o.edges.map fun e => e.2.2

def certificate := ETR.wformula o.instanceGraph o.fees o.threshold

private theorem wf (h : o.Valid) : Wf o.instanceGraph := by
  intro e he
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
  simpa [instanceGraph] using h x hx

private def vertexMap : o.Vertex ≃ ETR.Vx o.instanceGraph where
  toFun i := ⟨i.val, by simp [instanceGraph,i.isLt]⟩
  invFun i := ⟨i.val, by simpa only [instanceGraph,List.mem_toFinset,List.mem_range] using i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem score_eq (h : o.Valid) (d : ETR.Vx o.instanceGraph → Pt) :
    ETR.wactual (graph o.instanceGraph (o.wf h)) (fun i => (o.fees.getD i 0 : ℝ)) d =
      Weighted.score (o.ends h) o.weight (d ∘ o.vertexMap) := by
  let b : o.Index ≃ Fin o.instanceGraph.edges.length :=
    finCongr (by simp [instanceGraph])
  have ep (i : o.Index) : graph o.instanceGraph (o.wf h) (b i) =
      Prod.map o.vertexMap o.vertexMap (o.ends h i) := by
    apply Prod.ext <;> apply Subtype.ext <;>
      simp [graph,instanceGraph,b,vertexMap,ends]
  have fee (i : o.Index) : o.fees.getD (b i) 0 = o.weight i := by
    simp [fees,b,weight,List.getD_eq_getElem?_getD,i.isLt]
  unfold ETR.wactual Weighted.score
  rw [← Equiv.sum_comp b]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp b]
  simp only [ep,fee,Prod.map_fst,Prod.map_snd,Function.comp_apply]

theorem certificate_iff (h : o.Valid) : ETR.Holds o.certificate ↔ o.Attains := by
  rw [certificate,← ETR.wmember _ (o.wf h),o.integer_iff h]
  constructor
  · rintro ⟨d,le⟩
    rw [o.score_eq h] at le
    exact ⟨_,le⟩
  · rintro ⟨d,le⟩
    refine ⟨d ∘ o.vertexMap.symm, ?_⟩
    rw [o.score_eq h,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]
    exact le

open MRCN.Incidence.Wiring MRCN.Machines.Wire

/-- Bound the formula by the serialized length, even with isolated vertices. -/
theorem certificate_size :
    let m := (outputBits o).length
    o.certificate.size ≤ m*m*(52*(m+2*m+2)+2*m+52) + (m+1) + 6 := by
  let m := (outputBits o).length
  let xs := o.vertices :: o.twiceCutoff :: pack id o.edges
  have small (y : ℕ) (hy : y ∈ xs) : y < 2^m :=
    (lt_pow_bits y).trans_le (Nat.pow_le_pow_right (by decide) (field_small hy))
  have edge (e : Edge) (he : e ∈ o.edges) :
      e.1 < 2^m ∧ e.2.1 < 2^m ∧ e.2.2 < 2^m := by
    have sub (z : ℕ) (hz : z ∈ [e.1,e.2.1,e.2.2]) : z < 2^m :=
      small z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨e,he,hz⟩)))
    exact ⟨sub _ (by simp),sub _ (by simp),sub _ (by simp)⟩
  have n : o.instanceGraph.edges.length ≤ m := by
    have l : xs.length ≤ m := by
      change xs.length ≤ (encodeFields xs).length
      rw [encodeFields_eq]
      exact Split.Encoded.Input.vertexFields_length _
    simp only [xs,List.length_cons,pack_length] at l
    simp only [instanceGraph,List.length_map]
    omega
  have endsSmall : ∀ e ∈ o.instanceGraph.edges, e.1 < 2^m ∧ e.2 < 2^m := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    exact ⟨(edge x hx).1,(edge x hx).2.1⟩
  have feeSmall (i : ℕ) : o.fees.getD i 0 < 2^m := by
    rw [List.getD_eq_getElem?_getD]
    cases he : o.fees[i]? with
    | none => exact Nat.two_pow_pos _
    | some a =>
      have ha := List.mem_of_getElem? he
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      exact (edge x hx).2.2
  have cut : 2*o.threshold < 2^(m+1) := by
    have := small o.twiceCutoff (by simp [xs])
    rw [pow_succ]
    unfold threshold
    omega
  have bound := ETR.wformula_size o.instanceGraph o.fees o.threshold m m m endsSmall
    (n.trans Nat.lt_two_pow_self.le) feeSmall
  have hl := ETR.log_lt_of_lt cut (by omega)
  apply bound.trans
  gcongr

end MRCN.Incidence.Compute.Output
