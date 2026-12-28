import MRCN.FourArcs
set_option autoImplicit false
noncomputable section
namespace MRCN.Split
open Finset
variable {V I : Type} (G : I → Pair V) (t : ℕ)

def spokes : Fin t → Pair (Nodes V 1 t) := fan (fun _ => 0) id
def star : I ⊕ Fin t → Pair (Nodes V 1 t) := Sum.elim (src G) (spokes t)

theorem star_simple (g : Graph.Simple G) : Graph.Simple (star G t) :=
  simple_merge G (fun _ => 0) id g (fun _ _ e => congrArg Prod.snd e)

theorem no_spokes {R : Test (Nodes V 1 t)} (a : Law R) : score (spokes t) R = 0 := by
  have n (i j) : ¬R (spokes t i) (spokes t j) := fun h => (a.disjoint _ _ h).1 rfl
  simp [score,pairs,tally,no (n _ _)]

variable [Fintype V] [Fintype I] (M : Model (Nodes V 1 t))
theorem star_interval :
    t*mc G ≤ opt M (star G t) ∧ opt M (star G t) ≤ t*mc G + independent G := by
  constructor
  · obtain ⟨R,r,m,_⟩ := four_arcs G (fun _ => 0) (id : Fin t → Fin t) M
    apply le_trans _ (le_opt M (star G t) r)
    rw [star,split_score _ _ (M.laws _ r)]
    change mixed (src G) (spokes t) R = _ at m
    rw [m,Fintype.card_fin]
    omega
  · obtain ⟨R,r,e⟩ := attained M (star G t)
    have l := M.laws _ r
    rw [← e,star,split_score _ _ l,no_spokes _ l,add_zero,add_comm]
    exact add_le_add (by simpa using across G Sum.inl (spokes t) l) (lift_cap G Sum.inl l)

theorem star_recover (e : independent G < t) : opt M (star G t) / t = mc G :=
  Cuts.recover e (star_interval G t M).1 (star_interval G t M).2

/-- A rational-gap reduction with real-valued reports. L, h, l and ρ
are fixed independently of the input graph and the normalization Q. -/
theorem star_report {ρ h l Q v : ℝ} {L : ℕ} (p : 0 < L) (qq : 1 ≤ Q)
    (pos : 0 ≤ ρ) (sz : t = L*(independent G+1))
    (report : ρ*opt M (star G t) ≤ v ∧ v ≤ opt M (star G t)) :
    (h*Q ≤ mc G → ρ*h ≤ v/(t*Q)) ∧ ((mc G:ℝ) ≤ l*Q → v/(t*Q) < l+1/(L:ℝ)) := by
  have pt : 0 < t := sz ▸ Nat.mul_pos p (Nat.succ_pos _)
  have tp : 0 < (t:ℝ)*Q := mul_pos (by positivity) (zero_lt_one.trans_le qq)
  have u : (t:ℝ)*mc G ≤ opt M (star G t) := by exact_mod_cast (star_interval G t M).1
  have w : (opt M (star G t):ℝ) ≤ (t:ℝ)*mc G + independent G := by
    exact_mod_cast (star_interval G t M).2
  constructor
  · intro a
    rw [le_div_iff₀ tp]
    refine le_trans ?_ report.1
    have b := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) t)
    linarith only [mul_le_mul_of_nonneg_left (b.trans u) pos]
  · intro a
    rw [div_lt_iff₀ tp,add_mul,div_mul_eq_mul_div]
    have r : (independent G:ℝ) < 1*((t:ℝ)*Q) / L := by
      rw [lt_div_iff₀ (by positivity),sz]
      push_cast
      have b := mul_le_mul_of_nonneg_left qq (show 0 ≤ (L:ℝ)*(independent G+1:ℝ) by positivity)
      linarith only [b,show 0 < (L:ℝ) by positivity]
    linarith only [report.2,w,r,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) t)]
end MRCN.Split
