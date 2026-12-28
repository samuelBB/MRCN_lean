import MRCN.PlanarBundle

/-!
# Weighted representatives of one fan (Theorem 3.7)

Choose one path per bundle, including the dummy o. The score counts
ordered pairs of distinct bundles, with the common K² factored out.
-/
set_option autoImplicit false
namespace MRCN.Planar.Bundle
open Split Finset
variable {I : Type} [Fintype I] [DecidableEq I]

def tally (w : I → ℕ) (f : I → I → ℕ) : ℕ :=
  ∑ i, ∑ j, if i = j then 0 else w i * w j * f i j

def limit (w : I → ℕ) (o : I) : ℕ :=
  tally w (fun _ _ => 2) + 2 * w o * ((∑ i, w i) - w o)

private theorem tally_bound {w : I → ℕ} {f g : I → I → ℕ}
    (pos : ∀ i, 0 < w i) (le : ∀ i j, f i j ≤ g i j) :
    tally w f ≤ tally w g ∧
    (tally w f = tally w g → ∀ i j, i ≠ j → f i j = g i j) := by
  have h (i j : I) (_ : j ∈ (univ : Finset I)) :
      (if i = j then 0 else w i * w j * f i j) ≤
      (if i = j then 0 else w i * w j * g i j) := by
    split
    · exact le_rfl
    · exact Nat.mul_le_mul_left _ (le i j)
  have row (i : I) (_ : i ∈ (univ : Finset I)) := sum_le_sum (h i)
  refine ⟨sum_le_sum row, ?_⟩
  intro eq i j ne
  have a := (sum_eq_sum_iff_of_le row).mp eq i (mem_univ _)
  have b := (sum_eq_sum_iff_of_le (h i)).mp a j (mem_univ _)
  rw [if_neg ne, if_neg ne] at b
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pos i) (pos j)) b

def sideWeight (w : I → ℕ) (s : I → Bool) (c : Bool) (i : I) : ℕ :=
  if s i = c then w i else 0

private theorem split_cap (w : I → ℕ) (s : I → Bool) (c : Bool) :
    tally w (fun i j => 2 + (s i != s j).toNat) =
      tally w (fun _ _ => 2) +
        2 * (∑ i, sideWeight w s c i) * (∑ i, sideWeight w s (!c) i) := by
  let a := sideWeight w s c
  let b := sideWeight w s (!c)
  have step (i j : I) :
      (if i = j then 0 else w i * w j * (2 + (s i != s j).toNat)) =
        (if i = j then 0 else w i * w j * 2) + a i * b j + b i * a j := by
    by_cases e : i = j
    · subst j
      cases c <;> cases h : s i <;> simp [a,b,sideWeight,h]
    · cases c <;> cases h : s i <;> cases k : s j <;>
        simp [a,b,sideWeight,e,h,k] <;> ring
  unfold tally
  simp only [step, sum_add_distrib, ← mul_sum, ← sum_mul]
  change _ + (∑ i, a i) * (∑ i, b i) + (∑ i, b i) * (∑ i, a i) =
    _ + 2 * (∑ i, a i) * (∑ i, b i)
  ring

private theorem dominant {a b d : ℕ} (hd : a + b < 2 * d) (ha : d ≤ a) :
    2 * a * b ≤ 2 * d * (a + b - d) ∧
    (2 * a * b = 2 * d * (a + b - d) → a = d) := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [show d + x + b - d = x + b by omega]
  have db : b < d := by omega
  constructor
  · nlinarith [Nat.mul_le_mul_left x db.le]
  · intro eq
    by_contra ne
    have xp : 0 < x := by omega
    nlinarith [Nat.mul_lt_mul_of_pos_left db xp]

def score (w : I → ℕ) (z : ℕ) (d v : I → ℕ) : ℕ :=
  tally w (fun i j => count z (d i) (v i) (d j) (v j))

/-- Weight argument shared by convex ranks and abstract order types. -/
theorem weighted (w : I → ℕ) (o : I) (pos : ∀ i, 0 < w i)
    (heavy : (∑ i, w i) < 2 * w o) (s : I → Bool) (f : I → I → ℕ)
    (bound : ∀ i j, f i j ≤ 2 + (s i != s j).toNat) :
    tally w f ≤ limit w o ∧
    (tally w f = limit w o →
      (∀ i, i ≠ o → s i ≠ s o) ∧ ∀ i j, i ≠ j → f i j = 2 + (s i != s j).toNat) := by
  let a := sideWeight w s (s o)
  let b := sideWeight w s (!(s o))
  have total : (∑ i, a i) + (∑ i, b i) = ∑ i, w i := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [a,b,sideWeight]
    cases s i <;> cases s o <;> simp
  have sub (i : I) (_ : i ∈ univ) : (if i = o then w o else 0) ≤ a i := by
    by_cases h : i = o
    · subst i
      simp [a,sideWeight]
    · simp [h]
  have low := sum_le_sum sub
  simp only [sum_ite_eq', mem_univ, if_true] at low
  have dom := dominant (total.symm ▸ heavy : (∑ i, a i) + (∑ i, b i) < 2 * w o) low
  rw [total] at dom
  have tb := tally_bound (f := f) (g := fun i j => 2 + (s i != s j).toNat) pos bound
  rw [split_cap w s (s o)] at tb
  have upper := Nat.add_le_add_left dom.1 (tally w (fun _ _ => 2))
  refine ⟨tb.1.trans upper, ?_⟩
  intro eq
  have sat := le_antisymm tb.1 (upper.trans eq.ge)
  refine ⟨?_, tb.2 sat⟩
  have full := dom.2 (Nat.add_left_cancel (sat.symm.trans eq))
  have same : (∑ i, if i = o then w o else 0) = ∑ i, a i := by simp [full]
  intro i ne h
  have term := (sum_eq_sum_iff_of_le sub).mp same i (mem_univ _)
  simp [ne,a,sideWeight,h] at term
  exact (pos i).ne term

/-- Equality isolates the dummy and saturates every pair. The hypotheses
on multipliers do not require the specific sequence used in the reduction. -/
theorem fan (w : I → ℕ) (o : I) (pos : ∀ i, 0 < w i)
    (heavy : (∑ i, w i) < 2 * w o) (z : ℕ) (d v : I → ℕ) :
    score w z d v ≤ limit w o ∧
    (score w z d v = limit w o →
      (∀ i, i ≠ o → ccwRanks (v i) (d i) z ≠ ccwRanks (v o) (d o) z) ∧
      ∀ i j, i ≠ j → count z (d i) (v i) (d j) (v j) =
        2 + (ccwRanks (v i) (d i) z != ccwRanks (v j) (d j) z).toNat) :=
  weighted w o pos heavy (fun i => ccwRanks (v i) (d i) z)
    (fun i j => count z (d i) (v i) (d j) (v j)) (fun _ _ => pair_le _ _ _ _ _)

/-- For representatives at the fan bound the ordinary terminals carry
the order of part (ii). The dummy is excluded by the subtype. -/
theorem forced_order {w : I → ℕ} {o : I} (pos : ∀ i, 0 < w i)
    (heavy : (∑ i, w i) < 2 * w o) {z : ℕ} {d v : I → ℕ}
    (inj : Function.Injective d) (away : ∀ i, z ≠ d i)
    (eq : score w z d v = limit w o) :
    ∃ lt : {i // i ≠ o} → {i // i ≠ o} → Prop, IsStrictTotalOrder _ lt ∧
      ∀ i j, i ≠ j → (ccwRanks (v i.val) (d i.val) (v j.val) =
        ccwRanks (v i.val) (d i.val) z ↔ lt j i) := by
  obtain ⟨sep, sat⟩ := (fan w o pos heavy z d v).2 eq
  have common (i : {i // i ≠ o}) :
      ccwRanks (v i.val) (d i.val) z = !(ccwRanks (v o) (d o) z) := by
    have := sep i.val i.property
    cases h : ccwRanks (v o) (d o) z <;> grind
  have pairs (i j : {i // i ≠ o}) (ne : i ≠ j) :
      count z (d i.val) (v i.val) (d j.val) (v j.val) = 2 := by
    rw [sat _ _ (Subtype.val_injective.ne ne), common i, common j]
    simp
  obtain ⟨lt,sto,side⟩ := order (d := fun i : {i // i ≠ o} => d i.val)
    (v := fun i => v i.val) (inj.comp Subtype.val_injective) (fun i => away i.val) common pairs
  exact ⟨lt, sto, fun i j ne => by rw [common i]; exact side i j ne⟩

theorem doubled (w : I → ℕ) (f : I → I → ℕ) (sym : ∀ i j, f i j = f j i) :
    ∃ n, tally w f = n + n := by
  let r := Fintype.equivFin I
  let p := fun i j => if r i < r j then w i * w j * f i j else 0
  have splitPair (i j : I) :
      (if i = j then 0 else w i * w j * f i j) = p i j + p j i := by
    rcases lt_trichotomy (r i) (r j) with h|h|h
    · have ne : i ≠ j := fun e => h.ne (congrArg r e)
      simp [p,ne,h,h.not_gt]
    · simp [p,r.injective h]
    · have ne : i ≠ j := fun e => h.ne (congrArg r e.symm)
      simp [p,ne,h,h.not_gt,sym i j,mul_comm (w i)]
  refine ⟨∑ i, ∑ j, p i j, ?_⟩
  simp only [tally,splitPair,sum_add_distrib]
  rw [sum_comm (f := fun i j => p j i)]

/-- Losing a single unordered unit costs two in the ordered score. -/
theorem gap {w : I → ℕ} {o : I} (pos : ∀ i, 0 < w i)
    (heavy : (∑ i, w i) < 2 * w o) {z : ℕ} {d v : I → ℕ}
    (miss : score w z d v ≠ limit w o) : score w z d v + 2 ≤ limit w o := by
  have sym (i j : I) : count z (d i) (v i) (d j) (v j) =
      count z (d j) (v j) (d i) (v i) := by
    have flip : crossRanks (v i) (d i) (v j) (d j) = crossRanks (v j) (d j) (v i) (d i) :=
      Bool.and_comm _ _
    unfold count
    rw [flip, Nat.add_comm (crossRanks (v i) (d i) z (d j)).toNat]
  obtain ⟨a,ha⟩ := doubled w _ sym
  obtain ⟨b,hb⟩ := doubled w (fun _ _ => 2) (fun _ _ => rfl)
  have lt := lt_of_le_of_ne (fan w o pos heavy z d v).1 miss
  unfold score limit at lt ⊢
  rw [ha,hb,mul_assoc] at lt ⊢
  omega

/-- A fan deficit alone outweighs the entire ordered source budget.
Here S is the sum of multipliers across both fans. -/
theorem source_gap {w : I → ℕ} {o : I} (pos : ∀ i, 0 < w i)
    (heavy : (∑ i, w i) < 2 * w o) {z : ℕ} {d v : I → ℕ}
    (miss : score w z d v ≠ limit w o) (L S K : ℕ)
    (large : 2 * L * S + L.choose 2 < K) :
    K^2 * score w z d v + 2 * (2 * K * L * S + L.choose 2) < K^2 * limit w o := by
  have kp : 1 ≤ K := by omega
  have room := Nat.mul_lt_mul_of_pos_left large kp
  have lift := Nat.mul_le_mul_right (L.choose 2) kp
  have loss := Nat.mul_le_mul_left (K^2) (gap pos heavy miss)
  nlinarith only [room,lift,loss]

end MRCN.Planar.Bundle
