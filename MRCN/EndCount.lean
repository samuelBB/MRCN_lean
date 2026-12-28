import MRCN.Edges
import MRCN.ExtremeChord
import MRCN.PairTally

/-! # Counting crossings from the signs of endpoint clusters
For any order type on the vertices of the dense graph in which the core
vertices are extreme and have the intended signs, the graph has at least the
threshold number of crossings. Row sizes may differ. This is the counting step
of 4.5, stated without coordinates.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace MRCN.Dense
open Split Finset Graph
variable {I V : Type} [Fintype I] (W : I → Row V) (p m : V)

/-- The positive port first, then the ordinary sites, then the negative port. -/
def siteRank {k : ℕ} : Ix k → ℕ
  | .inl true => 0
  | .inl false => k + 1
  | .inr j => j.val + 1

theorem siteRank_inj {k : ℕ} : Function.Injective (siteRank (k := k)) := by
  rintro ((_ | _) | u) ((_ | _) | v) h
  · rfl
  · simp [siteRank] at h
  · simp only [siteRank] at h; omega
  · simp [siteRank] at h
  · rfl
  · simp [siteRank] at h
  · simp only [siteRank] at h; omega
  · simp [siteRank] at h
  · simp only [siteRank] at h; exact congrArg _ (Fin.ext (by omega))

theorem siteRank_lt {k : ℕ} (u : Ix k) : siteRank u < k + 2 := by
  rcases u with (_ | _) | u <;> simp only [siteRank] <;> omega

variable {W} in
abbrev cap (i : I) (a : Bool) (u : Ix (W i).k) : Vertex W := .inr ⟨i, a, u⟩
variable {W} in
abbrev apex (v : V) : Vertex W := .inl v
variable {W} in
abbrev chord (i : I) (u v : Ix (W i).k) : Pair (Vertex W) := (cap i true u, cap i false v)
variable {W} in
abbrev leg (i : I) (v : V) (a : Bool) : Pair (Vertex W) := (apex v, cap i a (port (W i) v))

/-- Signs at the ends of the rows. The row orientation s is free. -/
structure EndSigns (t : Turns (Vertex W)) (s : I → Bool) : Prop where
  hull : ∀ i a u, t.extreme (cap i a u)
  readers : ∀ i u v z, z ∈ (W i).R →
    t.side (cap i true u) (cap i false v) (apex z) = ((W i).pos z == s i)
  left : ∀ i u v x, u ≠ x →
    t.side (cap i true u) (cap i false v) (cap i true x) = (decide (siteRank u < siteRank x) == s i)
  right : ∀ i u v y, v ≠ y →
    t.side (cap i true u) (cap i false v) (cap i false y) = (decide (siteRank v < siteRank y) == s i)
  across : ∀ i j, i ≠ j → ∀ u v, ∃ e : Bool, ∀ a x,
    t.side (cap i true u) (cap i false v) (cap j a x) = (e == a)

def inc {k : ℕ} (u v : Ix k) : ℕ := if siteRank u < siteRank v then 1 else 0

private theorem ordered_count {X : Type} [Fintype X] (f : X → X → ℕ)
    (step : ∀ u v, f u v + f v u = tick (u ≠ v)) :
    2 * (∑ u, ∑ v, f u v) = Fintype.card X * (Fintype.card X - 1) := by
  rw [← Split.all_pairs, two_mul]
  simp only [← step, sum_add_distrib]
  rw [sum_comm (f := fun u v => f v u)]

theorem site_count (k : ℕ) : Fintype.card (Ix k) = k + 2 := by simp [Ix, Nat.add_comm]

theorem inc_count (k : ℕ) : 2 * (∑ u : Ix k, ∑ v, inc u v) = (k+2)*(k+1) := by
  have h := ordered_count (inc (k := k)) fun u v => by
    by_cases e : u = v
    · simp [e, inc, Split.no]
    have ne : siteRank u ≠ siteRank v := siteRank_inj.ne e
    rw [Split.yes e]
    unfold inc
    split_ifs <;> omega
  rw [h, site_count]
  rfl

private theorem factor {X : Type} [Fintype X] (f g : X → X → ℕ) :
    (∑ u, ∑ v, ∑ x, ∑ y, f u x * g v y) =
    (∑ u, ∑ x, f u x) * (∑ v, ∑ y, g v y) := by
  rw [sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm, sum_mul]
  simp only [mul_sum]

/-- Pairs in opposite order on the two sides, counted twice. -/
def turned (k : ℕ) : ℕ := ∑ u : Ix k, ∑ v : Ix k, ∑ x, ∑ y, (inc u x * inc y v + inc x u * inc v y)

theorem four_turned (k : ℕ) : 2 * turned k = ((k+2)*(k+1))^2 := by
  have e : turned k = 2 * (∑ u : Ix k, ∑ v, inc u v)^2 := by
    unfold turned
    simp only [sum_add_distrib]
    rw [factor inc (fun v y => inc y v), factor (fun u x => inc x u) inc]
    have rev : (∑ v : Ix k, ∑ y, inc y v) = ∑ u : Ix k, ∑ v, inc u v := sum_comm
    rw [rev, two_mul, pow_two]
  rw [e, ← inc_count k]
  ring

namespace EndSigns
variable {W} {p m} {t : Turns (Vertex W)} {s : I → Bool} (h : EndSigns W t s)
include h

omit [Fintype I]

theorem foreign {i j : I} (ij : i ≠ j) (u v : Ix (W i).k) (x y : Ix (W j).k) :
    t.cross (chord i u v) (chord j x y) := by
  obtain ⟨e, he⟩ := h.across i j ij u v
  exact t.chord (h.hull _ _ _) (h.hull _ _ _) (by simp [ij])
    (by rw [he, he]; cases e <;> decide)

theorem own_internal (i : I) (u v x y : Ix (W i).k) :
    inc u x * inc y v + inc x u * inc v y ≤ tick (t.cross (chord i u v) (chord i x y)) := by
  by_cases ux : u = x
  · simp [inc, ux]
  by_cases vy : v = y
  · simp [inc, vy]
  have pair : decide (siteRank u < siteRank x) ≠ decide (siteRank v < siteRank y) →
      tick (t.cross (chord i u v) (chord i x y)) = 1 := by
    intro diff
    apply Split.yes
    refine t.chord (h.hull _ _ _) (h.hull _ _ _) (by simp [ux, vy]) ?_
    rw [h.left _ _ _ _ ux, h.right _ _ _ _ vy]
    revert diff
    generalize decide (siteRank u < siteRank x) = b
    generalize decide (siteRank v < siteRank y) = c
    generalize s i = e
    revert b c e; decide
  unfold inc
  by_cases side : decide (siteRank u < siteRank x) ≠ decide (siteRank v < siteRank y)
  · rw [pair side]
    split_ifs <;> omega
  · simp at side
    split_ifs <;> omega

theorem poles (i : I) (hp : p ∈ (W i).R) (hm : m ∈ (W i).R) (pp : (W i).pos p = true)
    (pm : (W i).pos m = false) (u v : Ix (W i).k) : t.cross (chord i u v) (apex p, apex m) := by
  have ne : p ≠ m := by rintro rfl; rw [pp] at pm; cases pm
  exact t.chord (h.hull _ _ _) (h.hull _ _ _) (by simp [ne])
    (by rw [h.readers _ _ _ _ hp, h.readers _ _ _ _ hm, pp, pm]; cases s i <;> decide)

theorem own_leg (i : I) (z : V) (hz : z ∈ (W i).R) (a : Bool) (u v : Ix (W i).k)
    (apart : (if a then u else v) ≠ port (W i) z) : t.cross (chord i u v) (leg i z a) := by
  have order (x : Ix (W i).k) (b : Bool) (ne : x ≠ .inl b) :
      b ≠ decide (siteRank x < siteRank (.inl b : Ix (W i).k)) := by
    rcases x with (_ | _) | j <;> cases b <;> simp_all [siteRank]
  have twist : ∀ b c e : Bool, b ≠ c → (b == e) ≠ (c == e) := by decide
  refine t.chord (h.hull _ _ _) (h.hull _ _ _) ?_ ?_
  · cases a <;> simp_all
  · rw [h.readers _ _ _ _ hz]
    cases a
    · rw [h.right i u v _ apart]
      exact twist _ _ _ (order v _ apart)
    · rw [h.left i u v _ apart]
      exact twist _ _ _ (order u _ apart)

theorem foreign_leg (i j : I) (z : V) (ij : i ≠ j) (u v : Ix (W i).k) :
    ∃ a, t.cross (chord i u v) (leg j z a) := by
  obtain ⟨e, he⟩ := h.across i j ij u v
  let b := t.side (cap i true u) (cap i false v) (apex z)
  refine ⟨(e != b), ?_⟩
  apply t.chord (h.hull _ _ _) (h.hull _ _ _) (by simp [ij])
  rw [he]
  change b ≠ (e == (e != b))
  cases b <;> cases e <;> decide

/-- Crossings of two cores, counted over ordered pairs. -/
theorem core_pair [DecidableEq I] (i j : I) :
    (if i = j then turned (W i).k else ((W i).k+2)^2*((W j).k+2)^2) ≤
      ∑ u, ∑ v, ∑ x, ∑ y, tick (t.cross (chord i u v) (chord j x y)) := by
  split
  · subst j
    exact sum_le_sum fun u _ => sum_le_sum fun v _ =>
      sum_le_sum fun x _ => sum_le_sum fun y _ => h.own_internal i u v x y
  · rename_i ne
    simp only [Split.yes (h.foreign ne _ _ _ _), sum_const, card_univ, smul_eq_mul, site_count]
    exact le_of_eq (by ring)

omit h in
theorem avoid_sum {k : ℕ} (x : Ix k) : (∑ u : Ix k, if u = x then 0 else 1 : ℕ) = k + 1 := by
  have e : (∑ u : Ix k, if u = x then 0 else 1 : ℕ) + (∑ u : Ix k, if u = x then 1 else 0 : ℕ)
      = ∑ _ : Ix k, (1:ℕ) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by split <;> decide
  rw [sum_ite_eq' _ x, if_pos (mem_univ x), sum_const, card_univ, site_count, smul_eq_mul] at e
  omega

/-- Crossings of one reader pair with one core. -/
theorem incidence [DecidableEq I] (i j : I) (z : V) (hz : z ∈ (W j).R) :
    (if i = j then 2*(((W i).k+2)*((W i).k+1)) else ((W i).k+2)^2) ≤
      ∑ u, ∑ v, ∑ a, tick (t.cross (chord i u v) (leg j z a)) := by
  split
  · subst j
    let x : Ix (W i).k := port (W i) z
    have per (u v : Ix (W i).k) : (if u = x then 0 else 1) + (if v = x then 0 else 1) ≤
        ∑ a, tick (t.cross (chord i u v) (leg i z a)) := by
      rw [Fintype.sum_bool]
      apply Nat.add_le_add
      · split
        · exact Nat.zero_le _
        · rename_i ne
          exact le_of_eq (Split.yes (h.own_leg i z hz true u v ne)).symm
      · split
        · exact Nat.zero_le _
        · rename_i ne
          exact le_of_eq (Split.yes (h.own_leg i z hz false u v ne)).symm
    have total := sum_le_sum (s := univ) fun u _ => sum_le_sum (s := univ) fun v _ => per u v
    simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, site_count, ← mul_sum, avoid_sum] at total
    exact le_trans (le_of_eq (by ring)) total
  · rename_i ne
    have per (u v : Ix (W i).k) : 1 ≤ ∑ a, tick (t.cross (chord i u v) (leg j z a)) := by
      obtain ⟨a, hit⟩ := h.foreign_leg i j z ne u v
      cases a <;> rw [Fintype.sum_bool, Split.yes hit] <;> omega
    have total := sum_le_sum (s := univ) fun u _ => sum_le_sum (s := univ) fun v _ => per u v
    simpa only [sum_const, card_univ, smul_eq_mul, site_count, mul_one, pow_two] using total

end EndSigns

/-- Twice the threshold, as a natural number. -/
def twice [DecidableEq I] : ℕ :=
  (∑ i, ∑ j, if i = j then turned (W i).k else ((W i).k+2)^2*((W j).k+2)^2) +
  2*((∑ i, ((W i).k+2)^2) +
    ∑ j, (W j).R.card * ∑ i, if i = j then 2*(((W i).k+2)*((W i).k+1)) else ((W i).k+2)^2)

theorem core_sum (f : Core W → ℕ) : (∑ e, f e) = ∑ i, ∑ u, ∑ v, f ⟨i, u, v⟩ := by
  rw [Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => Fintype.sum_prod_type _

theorem twice_le [DecidableEq I] {t : Turns (Vertex W)} {s : I → Bool} (h : EndSigns W t s)
    (valid : ∀ i, Valid (W i) p m) : twice W ≤ 2 * Split.score (ends W p m) t.cross := by
  let C : Core W → Pair (Vertex W) := fun e => chord e.1 e.2.1 e.2.2
  let D : Residual W → Pair (Vertex W) := fun r => ends W p m (.inr r)
  have split : ends W p m = Sum.elim C D := by
    funext x; rcases x with ⟨i, u, v⟩ | r <;> rfl
  rw [split, split_score C D t.law, Nat.mul_add, Nat.mul_add, Split.double C t.law]
  unfold twice
  have cores : (∑ i, ∑ j, if i = j then turned (W i).k else ((W i).k+2)^2*((W j).k+2)^2) ≤
      ∑ e, ∑ f, tick (t.cross (C e) (C f)) := by
    rw [core_sum W]
    refine sum_le_sum fun i _ => ?_
    calc
      _ ≤ ∑ j, ∑ u, ∑ v, ∑ x, ∑ y, tick (t.cross (chord i u v) (chord j x y)) :=
        sum_le_sum fun j _ => h.core_pair i j
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun u _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun v _ => ?_
        rw [core_sum W]
  have mix : (∑ i, ((W i).k+2)^2) +
      (∑ j, (W j).R.card * ∑ i, if i = j then 2*(((W i).k+2)*((W i).k+1)) else ((W i).k+2)^2) ≤
      Split.mixed C D t.cross := by
    unfold Split.mixed
    rw [Fintype.sum_option]
    apply Nat.add_le_add
    · rw [core_sum W]
      refine sum_le_sum fun i _ => ?_
      have pm (u v) : tick (t.cross (D none) (C ⟨i, u, v⟩)) = 1 := Split.yes ((t.law.symm _ _).mpr
        (h.poles i (valid i).1 (valid i).2.1 (valid i).2.2.1 (valid i).2.2.2 u v))
      simp only [pm, sum_const, card_univ, smul_eq_mul, site_count, mul_one, pow_two, le_refl]
    · rw [Fintype.sum_sigma]
      refine sum_le_sum fun j _ => ?_
      rw [Fintype.sum_prod_type]
      have each (z : ↥(W j).R) : (∑ i, if i = j then 2*(((W i).k+2)*((W i).k+1)) else ((W i).k+2)^2) ≤
          ∑ a, ∑ e, tick (t.cross (D (some ⟨j, z, a⟩)) (C e)) := by
        rw [sum_comm]
        have flip (e a) : tick (t.cross (D (some ⟨j, z, a⟩)) (C e)) = tick (t.cross (C e) (leg j z.val a)) :=
          congrArg tick (propext (t.law.symm _ _))
        simp only [flip]
        rw [core_sum W]
        exact sum_le_sum fun i _ => h.incidence i j z.val z.property
      have all := sum_le_sum (s := univ) fun z _ => each z
      rwa [sum_const, card_univ, Fintype.card_coe, smul_eq_mul] at all
  omega

theorem twice_eq [DecidableEq I] : (twice W : ℝ) = 2 * target W := by
  have tw (k : ℕ) : (turned k : ℝ) = 2 * (q k * (q k - 1)/2)^2 := by
    have e : ((2 * turned k : ℕ) : ℝ) = ((((k+2)*(k+1))^2 : ℕ) : ℝ) := congrArg _ (four_turned k)
    push_cast at e
    unfold q
    linarith [show ((k:ℝ)+2)*((k:ℝ)+2-1) = ((k:ℝ)+2)*((k:ℝ)+1) by ring,
      show 2*(2 * (((k:ℝ)+2)*((k:ℝ)+2-1)/2)^2) = (((k:ℝ)+2)*((k:ℝ)+1))^2 by ring]
  let c : I → ℝ := fun i => q (W i).k
  let r : I → ℝ := fun i => (W i).R.card
  have left : (twice W : ℝ) = (∑ i, ∑ j, if i = j then 2*(c i*(c i-1)/2)^2 else c i^2*c j^2) +
      2*((∑ i, c i^2) + ∑ j, r j * ∑ i, if i = j then 2*(c i*(c i-1)) else c i^2) := by
    unfold twice
    push_cast
    have one (k : ℕ) : ((k:ℝ)+1) = q k - 1 := by unfold q; ring
    have two (k : ℕ) : ((k:ℝ)+2) = q k := rfl
    simp only [tw, one, two, c, r]
  rw [left]
  have d1 : (∑ i, ∑ j, if i = j then 2*(c i*(c i-1)/2)^2 else c i^2*c j^2) =
      (∑ i, 2*(c i*(c i-1)/2)^2) + ∑ i, ∑ j, if i = j then 0 else c i^2*c j^2 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have e : (∑ j, if i = j then 2*(c i*(c i-1)/2)^2 else (0:ℝ)) = 2*(c i*(c i-1)/2)^2 := by simp
    rw [← e, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by split <;> simp
  have d2 : (∑ j, r j * ∑ i, if i = j then 2*(c i*(c i-1)) else c i^2) =
      (∑ j, 2*r j*(c j*(c j-1))) + ∑ i, ∑ j, if i = j then 0 else r j*c i^2 := by
    rw [sum_comm (f := fun i j => if i = j then 0 else r j*c i^2), ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have e : (∑ i, if i = j then 2*r j*(c j*(c j-1)) else (0:ℝ)) = 2*r j*(c j*(c j-1)) := by simp
    rw [← e, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    split
    · rename_i h; subst h; ring
    · ring
  have d3 : (∑ i, ∑ j, if i = j then 0 else r i*c j^2) = ∑ i, ∑ j, if i = j then 0 else r j*c i^2 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      by_cases h : i = j
      · subst h; rfl
      · rw [if_neg h, if_neg (Ne.symm h)]
  have d4 : (∑ i, ∑ j, if i = j then 0 else betweenMax (W i) (W j)) =
      (∑ i, ∑ j, if i = j then 0 else c i^2*c j^2) + (∑ i, ∑ j, if i = j then 0 else r i*c j^2) +
      ∑ i, ∑ j, if i = j then 0 else r j*c i^2 := by
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      split
      · simp
      · rfl
  have d5 : (∑ i, (withinMax (W i) + ownMax (W i))) =
      (∑ i, (c i*(c i-1)/2)^2) + (∑ i, c i^2) + ∑ i, 2*r i*(c i*(c i-1)) := by
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by simp only [withinMax, ownMax, c, r]; ring
  have d6 : (∑ i, 2*(c i*(c i-1)/2)^2) = 2*∑ i, (c i*(c i-1)/2)^2 := by rw [mul_sum]
  have dt : target W = (∑ i, (withinMax (W i) + ownMax (W i))) +
      (∑ i, ∑ j, if i = j then 0 else betweenMax (W i) (W j)) / 2 := by
    unfold target
    congr 2
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split <;> rfl
  rw [dt, d1, d2, d4, d5, d3, d6]
  ring

/-- The counting step of 4.5 for any order type with these signs. -/
theorem target_le {t : Turns (Vertex W)} {s : I → Bool} (h : EndSigns W t s)
    (valid : ∀ i, Valid (W i) p m) : target W ≤ (Split.score (ends W p m) t.cross : ℝ) := by
  classical
  have a : ((twice W : ℕ) : ℝ) ≤ ((2 * Split.score (ends W p m) t.cross : ℕ) : ℝ) :=
    Nat.cast_le.2 (twice_le W p m h valid)
  rw [twice_eq] at a
  push_cast at a
  linarith

end MRCN.Dense
