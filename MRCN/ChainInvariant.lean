import MRCN.ChainReach
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace MRCN.Split.Chain
open Finset Band
open scoped Classical
variable {V I : Type} (G : I → Pair V)

variable [Fintype I] (p q : V)
structure Ready : Prop where
  simple : Graph.Simple G
  ends : endsOnly G p q
  connected : Same G p q
  distinct : p ≠ q

theorem initial (g : Graph.Simple G) (cub : ∀ v, degree G v = 3) (i : I) :
    Ready (path G i) L R := by
  refine ⟨path_simple G i g,?_,fun P h => (collapse G i h).2.2.1,by simp [L,R]⟩
  rintro (v|b)
  · rw [old_degree G i g,cub];simp [L,R,tick]
  · rw [new_degree]
    cases b <;> simp [L,R,tick]

theorem advance (a : Ready G p q) (i : I) (b : ¬Same G p (G i).1) :
    Ready (grow G i q) (.inl p) R ∧ mc (grow G i q) = mc G + 3 := by
  have s := spread_closed G i (same_closed G p)
  have l : spread G i (Same G p) (.inl q) := a.connected
  have r : ¬spread G i (Same G p) L := b
  refine ⟨⟨link_simple _ _ _ (path_simple G i a.simple) s l r,?_,
    (grow_reach G i p q a.connected).1,by simp [R]⟩,?_⟩
  · intro x
    rw [grow,link_degree _ _ _ (by simp [L])]
    rcases x with v|w
    · rw [old_degree G i a.simple]
      simp only [L,R,Sum.inr_ne_inl,Sum.inl.injEq,off]
      have := a.ends v
      omega
    · rw [new_degree];cases w <;> simp [L,R,tick]
  · rw [grow,link_mc _ _ _ s l r,path_mc]

theorem finished (a : Ready G p q) (h : ∀ i, Same G p (G i).1) : linked G := by
  have all (x : V) : Same G p x := by
    by_contra b
    have z (i : I) : ¬touches x (G i) := by
      rintro (e|e)
      · exact b (e ▸ h i)
      · exact b (e ▸ ((same_closed G p i).mp (h i)))
    have u : degree G x = 0 := sum_eq_zero fun i _ => no (z i)
    have t := a.ends x
    have v := unit (p=x)
    have w := unit (q=x)
    omega
  exact fun P c x y => (all x P c).symm.trans (all y P c)
end MRCN.Split.Chain
