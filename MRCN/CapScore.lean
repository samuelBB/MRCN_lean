import MRCN.CapSigns

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8000
noncomputable section
namespace MRCN.Example
open Split Finset

theorem core_sum (f : Pair Node → ℕ) :
    (∑ e, f (innerEdge e)) = ∑ i, ∑ u, ∑ v, f (chord i u v) := by
  rw [Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => Fintype.sum_prod_type _

theorem site_count : Fintype.card Site = 72 := by simp [Site,Ix]

def inc (u v : Site) : ℕ := if siteRank u < siteRank v then 1 else 0

/-- Keep the sums abstract so the kernel never has to enumerate quadruples of sites. -/
private theorem ordered_count {X : Type} [Fintype X] (f : X → X → ℕ)
    (step : ∀ u v, f u v + f v u = tick (u ≠ v)) :
    2 * (∑ u, ∑ v, f u v) = Fintype.card X * (Fintype.card X - 1) := by
  rw [← Split.all_pairs, two_mul]
  simp only [← step, sum_add_distrib]
  rw [sum_comm (f := fun u v => f v u)]

theorem inc_count : (∑ u, ∑ v, inc u v) = 2556 := by
  have step (u v : Site) : inc u v + inc v u = tick (u ≠ v) := by
    by_cases e : u = v
    · simp [e,inc,Split.no]
    have ne : siteRank u ≠ siteRank v := siteRank_inj.ne e
    rw [Split.yes e]
    unfold inc
    split_ifs <;> omega
  have h := ordered_count inc step
  rw [site_count] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h

private theorem factor {X : Type} [Fintype X] (f g : X → X → ℕ) :
    (∑ u, ∑ v, ∑ x, ∑ y, f u x * g v y) =
    (∑ u, ∑ x, f u x) * (∑ v, ∑ y, g v y) := by
  rw [sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm,sum_mul]
  simp only [mul_sum]

private theorem inversions {X : Type} [Fintype X] (f : X → X → ℕ) (n : ℕ)
    (count : (∑ u, ∑ v, f u v) = n) :
    (∑ u, ∑ v, ∑ x, ∑ y, (f u x * f y v + f x u * f v y)) = 2*n^2 := by
  simp only [sum_add_distrib]
  rw [factor f (fun v y => f y v),factor (fun u x => f x u) f]
  have rev : (∑ v, ∑ y, f y v) = n := by rw [sum_comm,count]
  rw [rev,count,two_mul,pow_two]

theorem internal_count :
    (∑ u, ∑ v, ∑ x, ∑ y, (inc u x * inc y v + inc x u * inc v y)) = 2*2556^2 :=
  inversions inc _ inc_count

namespace CapSigns
variable {t : Turns Node} (h : CapSigns t)
include h

theorem own_internal (i : I) (u v x y : Site) :
    inc u x * inc y v + inc x u * inc v y ≤ tick (t.cross (chord i u v) (chord i x y)) := by
  by_cases ux : u = x
  · simp [inc,ux]
  by_cases vy : v = y
  · simp [inc,vy]
  have pair : decide (siteRank u < siteRank x) ≠ decide (siteRank v < siteRank y) →
      tick (t.cross (chord i u v) (chord i x y)) = 1 := by
    intro diff
    apply Split.yes
    exact t.chord (h.hull _ _ _) (h.hull _ _ _) (by simp [ux,vy])
      (by rw [h.left _ _ _ _ ux,h.right _ _ _ _ vy]; exact diff)
  unfold inc
  by_cases side : decide (siteRank u < siteRank x) ≠ decide (siteRank v < siteRank y)
  · rw [pair side]
    split_ifs <;> omega
  · simp at side
    split_ifs <;> omega

theorem core_pair (i j : I) :
    (if i = j then 2*2556^2 else 72^4) ≤
      ∑ u, ∑ v, ∑ x, ∑ y, tick (t.cross (chord i u v) (chord j x y)) := by
  split
  · subst j
    rw [← internal_count]
    exact sum_le_sum fun u _ => sum_le_sum fun v _ =>
      sum_le_sum fun x _ => sum_le_sum fun y _ => h.own_internal i u v x y
  · rename_i ne
    simp only [yes (h.foreign ne _ _ _ _),sum_const,card_univ,smul_eq_mul,site_count]
    decide

theorem internal_lower :
    8*2556^2 + 28*72^4 ≤ Split.score innerEdge t.cross := by
  apply le_of_mul_le_mul_left _ (by decide : (0:ℕ) < 2)
  rw [Split.double _ t.law]
  have block (e : Pair Node) :
      (∑ f, tick (t.cross e (innerEdge f))) = ∑ j, ∑ x, ∑ y, tick (t.cross e (chord j x y)) :=
    core_sum (fun f => tick (t.cross e f))
  rw [core_sum (fun e => ∑ f, tick (t.cross e (innerEdge f)))]
  simp only [block]
  have count : 2*(8*2556^2 + 28*72^4) =
      ∑ i : I, ∑ j : I, if i = j then 2*2556^2 else 72^4 := by decide +kernel
  rw [count]
  refine sum_le_sum fun i _ => ?_
  calc
    _ ≤ ∑ j, ∑ u, ∑ v, ∑ x, ∑ y, tick (t.cross (chord i u v) (chord j x y)) :=
      sum_le_sum fun j _ => h.core_pair i j
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm

theorem poles (i : I) (u v : Site) :
    t.cross (chord i u v) (outerEdge none) := by
  have pos : ∀ j, (0:V) ∈ used j ∧ pol j 0 = true := by decide +kernel
  have neg : ∀ j, (1:V) ∈ used j ∧ pol j 1 = false := by decide +kernel
  change t.cross (chord i u v) (apex 0,apex 1)
  exact t.chord (h.hull _ _ _) (h.hull _ _ _) (by simp)
    (by rw [h.readers _ _ _ _ (pos i).1,h.readers _ _ _ _ (neg i).1,(pos i).2,(neg i).2]; decide)

theorem own_leg (p : Path) (a : Bool) (u v : Site)
    (apart : (if a then u else v) ≠ Sum.inl (pol p.1 p.2.val)) :
    t.cross (chord p.1 u v) (leg p a) := by
  have order (x : Site) (b : Bool) (ne : x ≠ .inl b) :
      b ≠ decide (siteRank x < siteRank (.inl b)) := by
    cases x with
    | inl z => cases z <;> cases b <;> simp_all [siteRank]
    | inr k => cases b <;> simp [siteRank]
  rw [leg_eq]
  refine t.chord (h.hull _ _ _) (h.hull _ _ _) ?_ ?_
  · cases a <;> simp_all [tip]
  · rw [h.readers _ _ _ _ p.2.property]
    unfold tip
    cases a
    · rw [h.right p.1 u v _ apart]
      exact order v _ apart
    · rw [h.left p.1 u v _ apart]
      exact order u _ apart

theorem foreign_leg (i : I) (p : Path) (ij : i ≠ p.1) (u v : Site) :
    ∃ a, t.cross (chord i u v) (leg p a) := by
  obtain ⟨s,hs⟩ := h.across i p.1 ij u v
  let b := t.side (cap i true u) (cap i false v) (apex p.2.val)
  refine ⟨(s != b),?_⟩
  rw [leg_eq]
  apply t.chord (h.hull _ _ _) (h.hull _ _ _) (by simp [tip,ij])
  unfold tip
  rw [hs]
  change b ≠ (s == (s != b))
  cases b <;> cases s <;> decide

end CapSigns
end MRCN.Example
