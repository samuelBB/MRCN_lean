import MRCN.PlanarClosed

/-!
# The planar reduction on McGarvey's word (Theorem 3.7)

The source edges are now set by McGarvey's word `word r arcs`, and the symbol
blocks by a display ranking `σ`. Position `i` gets the block `σ (word[i])`.

The lemmas:
- `AG_agree`: the agreement term `AG` of `convex_total` is `McGarvey.agree`.
- `word_sum`: every symbol occurs `2·|arcs|` times in the word, which has
  length `2·|arcs|·r`.
- `PB_word`: so the source–terminal term `PB` does not depend on `σ`.
- `total_word`: combining these with `convex_total` and
  `McGarvey.agree_word`, the ordered crossing pairs of the convex drawing,
  plus `2·|arcs|`, are a constant plus `4·forward(σ)`. The constant is the
  same for every `σ`. `forward(σ)` counts the arcs `u → v` with `σ u < σ v`.
-/

set_option autoImplicit false
noncomputable section
namespace MRCN.Planar
open Finset

theorem countP_ofFn {α : Type} (p : α → Bool) : ∀ {n : ℕ} (v : Fin n → α),
    (List.ofFn v).countP p = ∑ j : Fin n, if p (v j) then 1 else 0
  | 0, v => by simp
  | n + 1, v => by
    rw [List.ofFn_succ, List.countP_cons, countP_ofFn p (fun i => v i.succ), Fin.sum_univ_succ,
      add_comm]

theorem sum_map_ofFn {α : Type} (F : α → ℕ) : ∀ {n : ℕ} (v : Fin n → α),
    ((List.ofFn v).map F).sum = ∑ j : Fin n, F (v j)
  | 0, v => by simp
  | n + 1, v => by
    rw [List.ofFn_succ, List.map_cons, List.sum_cons, sum_map_ofFn F (fun i => v i.succ),
      Fin.sum_univ_succ]

theorem agree_ofFn {α : Type} (f : α → ℕ) : ∀ {n : ℕ} (v : Fin n → α),
    McGarvey.agree f (List.ofFn v) =
      ∑ i : Fin n, ∑ i' : Fin n, if i.val < i'.val ∧ f (v i) < f (v i') then 1 else 0
  | 0, v => by simp [McGarvey.agree]
  | n + 1, v => by
    rw [List.ofFn_succ, McGarvey.agree, agree_ofFn f (fun i => v i.succ), countP_ofFn]
    simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, false_and,
      if_false, zero_add, Nat.zero_lt_succ, true_and, Nat.not_lt_zero, add_lt_add_iff_right,
      decide_eq_true_eq]

/-- The agreement term of the convex count is McGarvey's agreement. -/
theorem AG_agree {α : Type} (g : α → ℕ) (xs : List α) :
    AG (fun i : Fin xs.length => g (xs.get i)) = McGarvey.agree g xs := by
  conv_rhs => rw [← List.ofFn_get xs]
  rw [agree_ofFn]
  rfl

theorem word_sum {r : ℕ} (F : Fin r → ℕ) : ∀ arcs : List (Fin r × Fin r),
    (∀ a ∈ arcs, a.1 ≠ a.2) →
      ((McGarvey.word r arcs).map F).sum = 2 * arcs.length * ∑ s, F s ∧
        (McGarvey.word r arcs).length = 2 * arcs.length * r
  | [], _ => by simp [McGarvey.word]
  | a :: as, h => by
    obtain ⟨i1, i2⟩ := word_sum F as fun b hb => h b (List.mem_cons_of_mem _ hb)
    have ne := h a List.mem_cons_self
    have e : McGarvey.word r (a :: as) =
        McGarvey.block1 r a.1 a.2 ++ McGarvey.block2 r a.1 a.2 ++ McGarvey.word r as := by
      simp [McGarvey.word]
    have p1 := McGarvey.block1_perm ne
    have p2 := McGarvey.block2_perm ne
    have s : ((List.finRange r).map F).sum = ∑ s, F s := by
      exact (Fin.sum_univ_def F).symm
    rw [e, List.map_append, List.map_append, List.sum_append, List.sum_append,
      (p1.map F).sum_eq, (p2.map F).sum_eq, s, i1, List.length_append, List.length_append,
      p1.length_eq, p2.length_eq, List.length_finRange, i2, List.length_cons]
    constructor <;> ring

/-- With McGarvey's word, the source–terminal term on the `x` side does not depend on `σ`. -/
theorem PB_word {r nB : ℕ} (blkB : Fin nB → ℕ) (σ : Equiv.Perm (Fin r))
    (arcs : List (Fin r × Fin r)) (loop : ∀ a ∈ arcs, a.1 ≠ a.2) :
    PB blkB (fun i : Fin (McGarvey.word r arcs).length => (σ ((McGarvey.word r arcs).get i)).val) =
      2 * arcs.length * ∑ p : Fin r, ∑ n, if p.val < blkB n then 1 else 0 := by
  have h1 := (word_sum (fun s => ∑ n, if (σ s).val < blkB n then 1 else 0) arcs loop).1
  rw [← List.ofFn_get (McGarvey.word r arcs), sum_map_ofFn] at h1
  unfold PB
  refine h1.trans ?_
  congr 1
  exact Equiv.sum_comp σ (fun p : Fin r => ∑ n, if p.val < blkB n then 1 else 0)

/-- **The convex count on McGarvey's word.** For every display ranking `σ`, the
ordered crossing pairs plus `2·|arcs|` are a constant plus `4·forward(σ)`. -/
theorem total_word {r : ℕ} (σ : Equiv.Perm (Fin r)) (arcs : List (Fin r × Fin r))
    (loop : ∀ a ∈ arcs, a.1 ≠ a.2) {nA nB : ℕ} {blkA : Fin nA → ℕ} {blkB : Fin nB → ℕ}
    (hmA : Monotone blkA) (hmB : Monotone blkB) (hB : ∀ m, blkB m ≤ r) :
    (∑ e, ∑ f, cr r blkA blkB
        (fun i : Fin (McGarvey.word r arcs).length => (σ ((McGarvey.word r arcs).get i)).val) e f) +
        2 * arcs.length =
      2 * GA blkA + TTA blkA + 2 * GB r blkB + TTB blkB + 8 * (nA * nB) +
        2 * ((McGarvey.word r arcs).length * nA) + 2 * ((McGarvey.word r arcs).length * nB) +
        2 * PA (L := (McGarvey.word r arcs).length) blkA +
        2 * (2 * arcs.length * ∑ p : Fin r, ∑ n, if p.val < blkB n then 1 else 0) +
        2 * ((2 * arcs.length).choose 2 * r.choose 2 + arcs.length * r.choose 2) +
        4 * arcs.countP (fun a => (σ a.1).val < (σ a.2).val) := by
  have hw : ∀ i : Fin (McGarvey.word r arcs).length,
      (σ ((McGarvey.word r arcs).get i)).val < r := fun i => (σ _).isLt
  have tot := convex_total r hmA hmB hB hw
  have ag := AG_agree (fun s => (σ s).val) (McGarvey.word r arcs)
  have aw := McGarvey.agree_word (fun s => (σ s).val) (Fin.val_injective.comp σ.injective)
    arcs loop
  have pb := PB_word blkB σ arcs loop
  beta_reduce at ag aw
  rw [tot, pb, ag]
  linarith [aw]

end MRCN.Planar
