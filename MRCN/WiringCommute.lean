import MRCN.WiringTable
import MRCN.WiringStretch
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Relation

/-!
# Reordering independent crossings

Two consecutive letters at positions at least two apart exchange disjoint
pairs of positions, so they commute (`step_comm`). Exchanging them in the word
permutes the computed table rows (`farSwap_perm`), hence preserves the set of
snapshot cells (`patterns_eq`). A straight drawing of any diagram reachable by
such exchanges, from the same initial ranks, therefore gives the crossing
threshold for the original diagram (`threshold_of_equiv`). This removes the
dependence of `Stretch` on the particular order of independent crossings.
-/

set_option autoImplicit false
namespace MRCN.Arrangement.Sweep.Raw
open Finset

variable {n : ℕ}

/-- Letters at positions at least two apart. -/
def Far (a b : Pos n) : Prop := a.1 + 2 ≤ b.1 ∨ b.1 + 2 ≤ a.1

theorem far_symm {a b : Pos n} (h : Far a b) : Far b a := h.symm

theorem swapNat_comm {a b : ℕ} (h : a + 2 ≤ b ∨ b + 2 ≤ a) (p : ℕ) :
    swapNat a (swapNat b p) = swapNat b (swapNat a p) := by
  unfold swapNat
  split_ifs <;> omega

theorem swapNat_cut {a b : ℕ} (h : a + 2 ≤ b ∨ b + 2 ≤ a) (p : ℕ) :
    swapNat b p ≤ a ↔ p ≤ a := by
  unfold swapNat
  split_ifs <;> omega

theorem step_comm (σ : Fin n ≃ Fin n) {a b : Pos n} (h : Far a b) :
    step (step σ a) b = step (step σ b) a := by
  apply Equiv.ext
  intro i
  apply Fin.ext
  rw [step_swapNat, step_swapNat, step_swapNat, step_swapNat]
  exact (swapNat_comm h _).symm

/-- One exchange of adjacent independent letters. -/
inductive FarSwap : List (Pos n) → List (Pos n) → Prop
  | mk (pre post : List (Pos n)) (a b : Pos n) (h : Far a b) :
      FarSwap (pre ++ a :: b :: post) (pre ++ b :: a :: post)

theorem run_farSwap {ks ks' : List (Pos n)} (h : FarSwap ks ks') (σ : Fin n ≃ Fin n) :
    run σ ks = run σ ks' := by
  rcases h with ⟨pre, post, a, b, h⟩
  rw [run_append, run_append, run_cons, run_cons, run_cons, run_cons, step_comm _ h]

theorem emitL_cons (σ : Fin n ≃ Fin n) (k : Pos n) (ks : List (Pos n)) :
    (emitL (ranks σ) (k :: ks)).1 =
      (ranks (step σ k)).map (fun p => decide (p ≤ k.1)) :: (emitL (ranks (step σ k)) ks).1 := by
  show ((ranks σ).map (swapNat k.1)).map (fun p => decide (p ≤ k.1)) ::
    (emitL ((ranks σ).map (swapNat k.1)) ks).1 = _
  rw [ranks_step]

theorem emitL_append : ∀ (σ : Fin n ≃ Fin n) (l₁ l₂ : List (Pos n)),
    (emitL (ranks σ) (l₁ ++ l₂)).1 = (emitL (ranks σ) l₁).1 ++ (emitL (ranks (run σ l₁)) l₂).1
  | σ, [], l₂ => rfl
  | σ, k :: l₁, l₂ => by
    rw [List.cons_append, emitL_cons, emitL_cons, emitL_append (step σ k) l₁ l₂, run_cons,
      List.cons_append]

/-- The row cut at `a` is unchanged by a prior independent exchange. -/
theorem cut_comm (τ : Fin n ≃ Fin n) {a b : Pos n} (h : Far a b) :
    (ranks (step (step τ b) a)).map (fun p => decide (p ≤ a.1)) =
      (ranks (step τ a)).map (fun p => decide (p ≤ a.1)) := by
  rw [← step_comm _ h, ← ranks_step, List.map_map]
  congr 1
  funext p
  simp only [Function.comp, swapNat_cut h]

theorem farSwap_perm {ks ks' : List (Pos n)} (h : FarSwap ks ks') (σ : Fin n ≃ Fin n) :
    (emitL (ranks σ) ks).1.Perm (emitL (ranks σ) ks').1 := by
  rcases h with ⟨pre, post, a, b, h⟩
  rw [emitL_append, emitL_append]
  apply List.Perm.append_left
  rw [emitL_cons, emitL_cons, emitL_cons, emitL_cons, cut_comm _ h, cut_comm _ (far_symm h),
    step_comm _ h]
  exact List.Perm.swap _ _ _

theorem words_perm {ks ks' : List (Pos n)} (h : Relation.ReflTransGen FarSwap ks ks')
    (σ : Fin n ≃ Fin n) : (emitL (ranks σ) ks).1.Perm (emitL (ranks σ) ks').1 := by
  induction h with
  | refl => exact List.Perm.refl _
  | tail _ h ih => exact ih.trans (farSwap_perm h σ)

theorem row_mem (D : Diagram n) (top : Fin n → Bool) (v : Cell n) :
    List.ofFn (below (D.wiring top) v) ∈ (tableL D).1 := by
  obtain ⟨hk, he⟩ := tableL_rows D top
  cases v with
  | inl k => exact List.mem_of_getElem? (hk k)
  | inr e => exact List.mem_of_getElem? (he e)

theorem mem_rows (D : Diagram n) (top : Fin n → Bool) {r : List Bool} (h : r ∈ (tableL D).1) :
    ∃ v, r = List.ofFn (below (D.wiring top) v) := by
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem h
  obtain ⟨hk, he⟩ := tableL_rows D top
  have len := tableL_length D
  by_cases small : idx < n + 1
  · exact ⟨.inl ⟨idx, small⟩,
      Option.some.inj ((List.getElem?_eq_getElem hidx).symm.trans (hk ⟨idx, small⟩))⟩
  · obtain ⟨e, rfl⟩ : ∃ e, idx = n + 1 + e := ⟨idx - (n + 1), by omega⟩
    have e_lt : e < n.choose 2 := by
      rw [len, count] at hidx
      omega
    exact ⟨.inr ⟨e, e_lt⟩,
      Option.some.inj ((List.getElem?_eq_getElem hidx).symm.trans (he ⟨e, e_lt⟩))⟩

/-- Diagrams with permuted table rows have the same marked cells. -/
theorem patterns_eq {D D' : Diagram n} (p : (tableL D).1.Perm (tableL D').1)
    (top : Fin n → Bool) :
    patterns (table (D.wiring top)) = patterns (table (D'.wiring top)) := by
  have side : ∀ {A B : Diagram n}, (tableL A).1.Perm (tableL B).1 →
      patterns (table (A.wiring top)) ⊆ patterns (table (B.wiring top)) := by
    intro A B q r hr
    obtain ⟨v, -, rfl⟩ := mem_image.1 hr
    obtain ⟨v', e⟩ := mem_rows B top (q.mem_iff.1 (row_mem A top v))
    have eq : below (A.wiring top) v = below (B.wiring top) v' := List.ofFn_injective e
    refine mem_image.2 ⟨v', mem_univ _, ?_⟩
    funext i
    show (below (B.wiring top) v' i == top i) = (below (A.wiring top) v i == top i)
    rw [eq]
  exact Subset.antisymm (side p) (side p.symm)

/-- A straight drawing of a diagram obtained by reordering independent
crossings gives the crossing threshold for the original diagram. -/
theorem threshold_of_equiv [NeZero n] {D D' : Diagram n} (hi : D.initial = D'.initial)
    (hw : Relation.ReflTransGen FarSwap D.word D'.word) (S : Stretch D') (top : Fin n → Bool) :
    let W := rows (table (D.wiring top)) (upper n)
    target W ≤ (Split.opt Split.straight (Graph.ends W (.inr true) (.inr false)) : ℝ) := by
  have p : (tableL D).1.Perm (tableL D').1 := by
    show (initialRows (ranks D.initial) n ++ (emitL (ranks D.initial) D.word).1).Perm
      (initialRows (ranks D'.initial) n ++ (emitL (ranks D'.initial) D'.word).1)
    rw [← hi]
    exact (words_perm hw _).append_left _
  exact (maximum_iff (D.wiring top)).1 ⟨S.form top, (S.topes_eq top).trans (by rw [patterns_eq p])⟩

end MRCN.Arrangement.Sweep.Raw
