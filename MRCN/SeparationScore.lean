import MRCN.CapScore

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000
noncomputable section
namespace MRCN.Example
open Split Finset

theorem path_count : Fintype.card Path = 62 := by
  simp [Path,Fintype.card_sigma,num_readers]

theorem avoid_sum (x : Site) : (∑ u : Site, if u = x then 0 else 1 : ℕ) = 71 := by
  have h : (∑ u : Site, if u = x then 0 else 1 : ℕ) + (∑ u : Site, if u = x then 1 else 0 : ℕ)
      = ∑ _ : Site, (1:ℕ) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by split <;> decide
  rw [sum_ite_eq' _ x, if_pos (mem_univ x),sum_const,card_univ,site_count,smul_eq_mul] at h
  omega

namespace CapSigns
variable {t : Turns Node} (h : CapSigns t)
include h

theorem incidence (p : Path) (i : I) :
    (if i = p.1 then 2*72*71 else 72^2) ≤
      ∑ u, ∑ v, ∑ a, tick (t.cross (chord i u v) (leg p a)) := by
  split
  · subst i
    let x : Site := .inl (pol p.1 p.2.val)
    have per (u v : Site) : (if u = x then 0 else 1) + (if v = x then 0 else 1) ≤
        ∑ a, tick (t.cross (chord p.1 u v) (leg p a)) := by
      rw [Fintype.sum_bool]
      apply Nat.add_le_add
      · split
        · exact Nat.zero_le _
        · rename_i ne
          exact le_of_eq (yes (h.own_leg p true u v ne)).symm
      · split
        · exact Nat.zero_le _
        · rename_i ne
          exact le_of_eq (yes (h.own_leg p false u v ne)).symm
    have total := sum_le_sum (s := univ) fun u _ => sum_le_sum (s := univ) fun v _ => per u v
    simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,site_count,← mul_sum,avoid_sum] at total
    exact total
  · rename_i ne
    have per (u v : Site) : 1 ≤ ∑ a, tick (t.cross (chord i u v) (leg p a)) := by
      obtain ⟨a,hit⟩ := h.foreign_leg i p ne u v
      cases a <;> rw [Fintype.sum_bool,yes hit] <;> omega
    have total := sum_le_sum (s := univ) fun u _ => sum_le_sum (s := univ) fun v _ => per u v
    simpa only [sum_const,card_univ,smul_eq_mul,site_count,mul_one,pow_two] using total

theorem path_mixed (p : Path) :
    2*72*71 + 7*72^2 ≤ ∑ a, ∑ e, tick (t.cross (leg p a) (innerEdge e)) := by
  have hsum : ∀ j : I, (∑ i : I, if i = j then 2*72*71 else 72^2) = 2*72*71 + 7*72^2 :=
    by decide +kernel
  have tt := sum_le_sum (s := univ) fun i _ => h.incidence p i
  rw [hsum] at tt
  rw [sum_comm]
  have e : ∀ e a, tick (t.cross (leg p a) e) = tick (t.cross e (leg p a)) :=
    fun e a => congrArg tick (propext (t.law.symm _ _))
  simp only [e]
  rw [core_sum (fun e => ∑ a, tick (t.cross e (leg p a)))]
  exact tt

theorem mixed_lower :
    8*72^2 + 62*(2*72*71 + 7*72^2) ≤ mixed innerEdge outerEdge t.cross := by
  unfold mixed
  rw [Fintype.sum_option]
  apply Nat.add_le_add
  · rw [core_sum (fun e => tick (t.cross (outerEdge none) e))]
    have pm (i u v) := yes ((t.law.symm _ _).mpr (h.poles i u v))
    simp only [pm,sum_const,card_univ,smul_eq_mul,site_count]
    norm_num [I]
  · rw [← Equiv.sum_comp pathLeg
        (fun r => ∑ e, tick (t.cross (outerEdge (some r)) (innerEdge e))),
        Fintype.sum_prod_type]
    have hh := sum_le_sum (s := univ) fun p _ => h.path_mixed p
    rw [sum_const,card_univ,path_count,smul_eq_mul] at hh
    exact hh

theorem base_lower : 807658272 ≤ baseScore t.cross := by
  unfold baseScore
  exact Nat.add_le_add h.internal_lower h.mixed_lower

theorem lower : 807660041 ≤ Split.score (Graph.ends fixed 0 1) t.cross := by
  have r := reader_lower t.law h.witness
  rw [bonuses.1,bonuses.2] at r
  rw [score_split t.law]
  exact Nat.add_le_add h.base_lower r

theorem gap (d : Node → Pt) :
    Graph.properCount fixed 0 1 d + 104 ≤ (Split.score (Graph.ends fixed 0 1) t.cross : ℝ) :=
  gap_of_readers t.law h.witness h.base_lower d

end CapSigns
end MRCN.Example
