import MRCN.PlanarReduction

/-!
# The planar reduction: explicit constants (Theorem 3.9)

Here the σ-independent part `Const` of `Red.ordered_eq` is evaluated for the
multipliers of `PlanarReduction`.

For a block map `b`:
- `cnt b c` counts the ranks with `b ≤ c`;
- `sz b c` counts the ranks with `b = c`;
- `TT_fiber` gives `TT + Σ sz² = n²`.

For the `y`-fan:
- `cntA` gives `cnt = th i` for `i ≤ Ln`;
- the bundle sizes are `K(S+1)` (the dummy) and `K(Ln − i)` for bundle `i+1`.

For the `x`-fan, `cntB` gives `cnt = K(c+1)` for `c < r`; the sizes are `K`
and, for the dummy, `K(r+1)`.

`const_eq` states `Const` additively: `Const` plus the squared bundle sizes
plus `4h·Σ_p K(p+1)` equals an explicit expression in `K`, `r`, `h`, `S`,
`Ln`, `na`, `nb` and the bundle starts `th i`.
-/

set_option autoImplicit false
noncomputable section
namespace MRCN.Planar
open Finset

section
variable {n : ℕ} (b : Fin n → ℕ)

def cnt (c : ℕ) : ℕ := ∑ m, if b m ≤ c then 1 else 0
def sz (c : ℕ) : ℕ := ∑ m, if b m = c then 1 else 0

theorem sum_fiber (top : ℕ) (hb : ∀ m, b m ≤ top) (f : ℕ → ℕ) :
    ∑ m, f (b m) = ∑ c ∈ range (top + 1), sz b c * f c := by
  have h : ∀ m, f (b m) = ∑ c ∈ range (top + 1), if b m = c then f c else 0 := by
    intro m
    rw [sum_ite_eq, if_pos (mem_range.mpr (Nat.lt_succ_of_le (hb m)))]
  rw [sum_congr rfl fun m _ => h m, sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sz, sum_mul]
  refine sum_congr rfl fun m _ => ?_
  split_ifs <;> simp

theorem TT_fiber (top : ℕ) (hb : ∀ m, b m ≤ top) :
    (∑ m, ∑ m', if b m ≠ b m' then 1 else 0) + ∑ c ∈ range (top + 1), sz b c * sz b c =
      n * n := by
  have e : ∀ m, (∑ m', if b m ≠ b m' then 1 else 0) + sz b (b m) = n := by
    intro m
    rw [sz, ← sum_add_distrib]
    rw [sum_congr rfl fun m' _ => show (if b m ≠ b m' then 1 else 0) +
        (if b m' = b m then 1 else 0) = 1 by split_ifs <;> omega]
    simp
  rw [← sum_fiber b top hb (sz b), ← sum_add_distrib, sum_congr rfl fun m _ => e m]
  simp

theorem cnt_succ (c : ℕ) : cnt b (c + 1) = cnt b c + sz b (c + 1) := by
  rw [cnt, cnt, sz, ← sum_add_distrib]
  exact sum_congr rfl fun m _ => by split_ifs <;> omega

theorem cnt_zero : cnt b 0 = sz b 0 :=
  sum_congr rfl fun m _ => by split_ifs <;> omega

theorem lt_add_cnt (c : ℕ) : (∑ m, if c < b m then 1 else 0) + cnt b c = n := by
  rw [cnt, ← sum_add_distrib, sum_congr rfl fun m _ => show (if c < b m then 1 else 0) +
      (if b m ≤ c then 1 else 0) = 1 by split_ifs <;> omega]
  simp

theorem cnt_top (top : ℕ) (hb : ∀ m, b m ≤ top) : cnt b top = n := by
  rw [cnt, sum_congr rfl fun m _ => if_pos (hb m)]
  simp

end

theorem count_lt (n t : ℕ) (ht : t ≤ n) : (∑ m : Fin n, if m.val < t then 1 else 0) = t := by
  refine (Fin.sum_univ_eq_sum_range (fun m => if m < t then 1 else 0) n).trans ?_
  rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one,
    show (range n).filter (fun m => m < t) = range t by
      ext m
      simp only [mem_filter, mem_range]
      omega,
    card_range]

namespace Red
variable {r : ℕ} (K : ℕ) (arcs : List (Fin r × Fin r))

theorem th_succ (i : ℕ) : th K arcs (i + 1) = th K arcs i + K * (Ln arcs - i) := by
  unfold th
  rw [sum_range_succ]
  ring

theorem th_Ln : th K arcs (Ln arcs) = na K arcs := rfl

theorem bA_le_top (m : Fin (na K arcs)) : bA K arcs m ≤ Ln arcs :=
  (card_filter_le _ _).trans (card_range _).le

theorem bA_le (i : ℕ) (hi : i < Ln arcs) (m : Fin (na K arcs)) :
    bA K arcs m ≤ i ↔ m.val < th K arcs i := by
  unfold bA
  constructor
  · intro h
    by_contra g
    push_neg at g
    have sub : range (i + 1) ⊆ (range (Ln arcs)).filter fun j => th K arcs j ≤ m.val := by
      intro j hj
      rw [mem_range] at hj
      rw [mem_filter, mem_range]
      exact ⟨by omega, (th_mono K arcs (by omega : j ≤ i)).trans g⟩
    have := card_le_card sub
    rw [card_range] at this
    omega
  · intro h
    have sub : ((range (Ln arcs)).filter fun j => th K arcs j ≤ m.val) ⊆ range i := by
      intro j hj
      rw [mem_filter, mem_range] at hj
      rw [mem_range]
      by_contra g
      push_neg at g
      exact absurd (lt_of_lt_of_le h (th_mono K arcs g)) (not_lt.mpr hj.2)
    have := card_le_card sub
    rw [card_range] at this
    exact this

theorem cntA (i : ℕ) (hi : i ≤ Ln arcs) : cnt (bA K arcs) i = th K arcs i := by
  rcases lt_or_eq_of_le hi with hi | rfl
  · rw [cnt, sum_congr rfl fun m _ => if_congr (bA_le K arcs i hi m) rfl rfl]
    exact count_lt _ _ ((th_mono K arcs hi.le).trans (th_Ln K arcs).le)
  · rw [cnt_top _ _ (bA_le_top K arcs), th_Ln]

theorem szA_zero : sz (bA K arcs) 0 = K * (S arcs + 1) := by
  rw [← cnt_zero, cntA K arcs 0 (Nat.zero_le _), th_zero]

theorem szA_succ (i : ℕ) (hi : i < Ln arcs) : sz (bA K arcs) (i + 1) = K * (Ln arcs - i) := by
  have := cnt_succ (bA K arcs) i
  rw [cntA K arcs (i + 1) hi, cntA K arcs i hi.le, th_succ] at this
  omega

theorem TTA_eq :
    TTA (bA K arcs) + (K * (S arcs + 1) * (K * (S arcs + 1)) +
      ∑ i ∈ range (Ln arcs), K * (Ln arcs - i) * (K * (Ln arcs - i))) =
        na K arcs * na K arcs := by
  have hs : ∑ i ∈ range (Ln arcs), sz (bA K arcs) (i + 1) * sz (bA K arcs) (i + 1) =
      ∑ i ∈ range (Ln arcs), K * (Ln arcs - i) * (K * (Ln arcs - i)) :=
    sum_congr rfl fun i hi => by rw [szA_succ K arcs i (mem_range.mp hi)]
  rw [← TT_fiber (bA K arcs) (Ln arcs) (bA_le_top K arcs), sum_range_succ', szA_zero, hs]
  unfold TTA
  ring

theorem PA_eq (loop : ∀ a ∈ arcs, a.1 ≠ a.2) :
    PA (L := (McGarvey.word r arcs).length) (bA K arcs) = ∑ i ∈ range (Ln arcs), th K arcs i := by
  have hl : (McGarvey.word r arcs).length = Ln arcs := (word_sum (fun _ => 0) arcs loop).2
  refine (Fin.sum_univ_eq_sum_range (fun i => cnt (bA K arcs) i) _).trans ?_
  rw [hl]
  exact sum_congr rfl fun i hi => cntA K arcs i (mem_range.mp hi).le

theorem bB_le_iff (hK : 0 < K) (c : ℕ) (hc : c < r) (m : Fin (nb r K)) :
    bB r K m ≤ c ↔ m.val < K * (c + 1) := by
  have key : m.val / K ≤ c ↔ m.val < K * (c + 1) := by
    rw [← Nat.lt_add_one_iff, Nat.div_lt_iff_lt_mul hK, mul_comm]
  unfold bB
  rw [min_le_iff, key]
  constructor
  · rintro (h | h)
    · exact h
    · omega
  · exact Or.inl

theorem cntB (hK : 0 < K) (c : ℕ) (hc : c < r) : cnt (bB r K) c = K * (c + 1) := by
  rw [cnt, sum_congr rfl fun m _ => if_congr (bB_le_iff K hK c hc m) rfl rfl]
  exact count_lt _ _ ((Nat.mul_le_mul_left K hc).trans (Nat.le_add_right _ _))

theorem szB_lt (hK : 0 < K) (c : ℕ) (hc : c < r) : sz (bB r K) c = K := by
  cases c with
  | zero => rw [← cnt_zero, cntB K hK 0 hc, zero_add, mul_one]
  | succ c =>
    have := cnt_succ (bB r K) c
    rw [cntB K hK c (by omega), cntB K hK (c + 1) hc] at this
    linarith

theorem szB_top (hK : 0 < K) : sz (bB r K) r = K * (r + 1) := by
  have top := cnt_top (bB r K) r (bB_le r K)
  cases r with
  | zero =>
    rw [cnt_zero] at top
    rw [top]
    unfold nb
    ring
  | succ r =>
    have := cnt_succ (bB (r + 1) K) r
    rw [top, cntB K hK r (by omega)] at this
    unfold nb at this
    linarith

theorem TTB_eq (hK : 0 < K) :
    TTB (bB r K) + (r * (K * K) + K * (r + 1) * (K * (r + 1))) = nb r K * nb r K := by
  have hs : ∑ c ∈ range r, sz (bB r K) c * sz (bB r K) c = r * (K * K) := by
    rw [sum_congr rfl fun c hc => by rw [szB_lt K hK c (mem_range.mp hc)]]
    simp only [sum_const, card_range, smul_eq_mul]
  rw [← TT_fiber (bB r K) r (bB_le r K), sum_range_succ, szB_top K hK, hs]
  unfold TTB
  ring

theorem PB_part (hK : 0 < K) :
    (∑ p : Fin r, ∑ n, if p.val < bB r K n then 1 else 0) + ∑ p : Fin r, K * (p.val + 1) =
      r * nb r K := by
  have e : ∀ p : Fin r,
      (∑ n, if p.val < bB r K n then 1 else 0) + K * (p.val + 1) = nb r K := fun p => by
    have := lt_add_cnt (bB r K) p.val
    rwa [cntB K hK p.val p.isLt] at this
  rw [← sum_add_distrib, sum_congr rfl fun p _ => e p]
  simp

/-- **The constant, explicitly.** `Const` plus the squared bundle sizes and
`4h·Σ_p K(p+1)` is an explicit polynomial expression. -/
theorem const_eq (hK : 0 < K) (loop : ∀ a ∈ arcs, a.1 ≠ a.2) :
    Const K arcs +
        (K * (S arcs + 1) * (K * (S arcs + 1)) +
          ∑ i ∈ range (Ln arcs), K * (Ln arcs - i) * (K * (Ln arcs - i))) +
        (r * (K * K) + K * (r + 1) * (K * (r + 1))) +
        4 * arcs.length * ∑ p : Fin r, K * (p.val + 1) =
      2 * ((na K arcs).choose 2 + K * (S arcs + 1) * (K * S arcs)) + na K arcs * na K arcs +
        2 * ((nb r K).choose 2 + K * (r + 1) * (K * r)) + nb r K * nb r K +
        8 * (na K arcs * nb r K) + 2 * (Ln arcs * na K arcs) + 2 * (Ln arcs * nb r K) +
        2 * ∑ i ∈ range (Ln arcs), th K arcs i + 4 * arcs.length * (r * nb r K) +
        2 * ((2 * arcs.length).choose 2 * r.choose 2 + arcs.length * r.choose 2) := by
  have hl : (McGarvey.word r arcs).length = Ln arcs := (word_sum (fun _ => 0) arcs loop).2
  have hA : K * (S arcs + 1) ≤ na K arcs := Nat.le_add_right _ _
  have ga := GA_eq (bA K arcs) (K * (S arcs + 1)) hA (bA_zero K arcs)
  have gb := GB_eq r (bB r K) (K * (r + 1)) (Nat.le_add_left _ _) (bB_dummy r K hK)
  have e1 : na K arcs - K * (S arcs + 1) = K * S arcs := by unfold na; omega
  have e2 : nb r K - K * (r + 1) = K * r := by unfold nb; omega
  rw [e1] at ga
  rw [e2] at gb
  have ta := TTA_eq K arcs
  have tb := TTB_eq K hK (r := r)
  have pa := PA_eq K arcs loop
  have pb := PB_part K hK (r := r)
  have pb2 : 2 * (2 * arcs.length * ∑ p : Fin r, ∑ n, if p.val < bB r K n then 1 else 0) +
      4 * arcs.length * ∑ p : Fin r, K * (p.val + 1) = 4 * arcs.length * (r * nb r K) := by
    rw [← pb]
    ring
  unfold Const
  rw [ga, gb, pa, hl]
  linarith

end Red
end MRCN.Planar
