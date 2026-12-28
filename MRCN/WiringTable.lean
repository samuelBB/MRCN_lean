import MRCN.WiringSnap

/-!
# Computing the snapshot sign table of a raw diagram

`tableL` computes, from a raw diagram, all `count n = 1 + n + n choose 2`
rows of the snapshot table `Sweep.below`: the `n + 1` initial cuts, then one
row per event. It keeps the positions of all wires as a list of naturals below
`n`, updates them by one pass per letter, and emits each row by one more pass.

The cost counts one unit per list entry visited. Every entry is a natural
below `n`, so each unit is one comparison or update of `O(log n)`-bit numbers.
The total is exactly `n(n+1) + 2n·(n choose 2) ≤ 2n·count n` (`tableL_cost`).
This is a unit-cost list model, not a bit-level machine refinement.
-/

set_option autoImplicit false
namespace MRCN.Arrangement.Sweep.Raw

variable {n : ℕ}

/-- Exchange the position numbers `k` and `k+1`. -/
def swapNat (k p : ℕ) : ℕ := if p = k then k + 1 else if p = k + 1 then k else p

theorem step_swapNat (σ : Fin n ≃ Fin n) (k : Pos n) (i : Fin n) :
    (step σ k i).val = swapNat k.1 (σ i).val := by
  unfold swapNat
  rcases step_val σ k i with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, c⟩
  · rw [a, if_pos b]
  · rw [a, if_neg (by omega), if_pos b]
  · rw [a, if_neg b, if_neg c]

/-- Positions of all wires, listed by wire label. -/
def ranks (σ : Fin n ≃ Fin n) : List ℕ := List.ofFn fun i => (σ i).val

theorem ranks_length (σ : Fin n ≃ Fin n) : (ranks σ).length = n := List.length_ofFn

theorem ranks_step (σ : Fin n ≃ Fin n) (k : Pos n) :
    (ranks σ).map (swapNat k.1) = ranks (step σ k) := by
  unfold ranks
  rw [List.map_ofFn]
  congr 1
  funext i
  exact (step_swapNat σ k i).symm

/-- One pass per letter to update positions, one more to emit the new row:
wires at or below the new lower position of the exchanged pair. -/
def emitL (r : List ℕ) : List (Pos n) → List (List Bool) × ℕ
  | [] => ([], 0)
  | k :: ks =>
    ((r.map (swapNat k.1)).map (fun p => decide (p ≤ k.1)) :: (emitL (r.map (swapNat k.1)) ks).1,
     (emitL (r.map (swapNat k.1)) ks).2 + 2 * r.length)

def initialRows (r : List ℕ) (n : ℕ) : List (List Bool) :=
  (List.range (n + 1)).map fun c => r.map fun p => decide (p < c)

/-- All rows of the snapshot table with the unit cost of computing them. -/
def tableL (D : Diagram n) : List (List Bool) × ℕ :=
  (initialRows (ranks D.initial) n ++ (emitL (ranks D.initial) D.word).1,
   (n + 1) * (ranks D.initial).length + (emitL (ranks D.initial) D.word).2)

theorem emitL_cost : ∀ (σ : Fin n ≃ Fin n) (ks : List (Pos n)),
    (emitL (ranks σ) ks).2 = 2 * n * ks.length
  | σ, [] => rfl
  | σ, k :: ks => by
    show (emitL ((ranks σ).map (swapNat k.1)) ks).2 + 2 * (ranks σ).length = _
    rw [ranks_step, emitL_cost (step σ k) ks, ranks_length, List.length_cons]
    ring

theorem emitL_length : ∀ (r : List ℕ) (ks : List (Pos n)), (emitL r ks).1.length = ks.length
  | r, [] => rfl
  | r, k :: ks => by
    show ((emitL (r.map (swapNat k.1)) ks).1).length + 1 = ks.length + 1
    rw [emitL_length]

theorem emitL_rows : ∀ (σ : Fin n ≃ Fin n) (ks : List (Pos n)) (e : ℕ),
    (emitL (ranks σ) ks).1[e]? = ks[e]?.map fun k =>
      List.ofFn fun i => decide ((run σ (ks.take (e + 1)) i).val ≤ k.1)
  | σ, [], e => rfl
  | σ, k :: ks, 0 => by
    show some ((ranks σ).map (swapNat k.1) |>.map fun p => decide (p ≤ k.1)) = _
    rw [ranks_step]
    simp only [List.getElem?_cons_zero, Option.map_some, List.take_succ_cons, List.take_zero,
      run_cons, run_nil, ranks, List.map_ofFn]
    rfl
  | σ, k :: ks, e + 1 => by
    show (emitL ((ranks σ).map (swapNat k.1)) ks).1[e]? = _
    rw [ranks_step, emitL_rows (step σ k) ks e]
    simp only [List.getElem?_cons_succ, List.take_succ_cons, run_cons]

namespace Diagram
variable (D : Diagram n)

theorem hi_after (e : Event n) : (D.after e (D.hi e)).val = (D.letter e).1 := by
  rw [after_eq, (step_hit (D.hit e)).2]
  exact (D.hit e).1

end Diagram

theorem tableL_length (D : Diagram n) : (tableL D).1.length = count n := by
  show (initialRows _ n ++ _).length = _
  rw [List.length_append, emitL_length, initialRows, List.length_map, List.length_range,
    D.length, count]
  ring

theorem tableL_cost (D : Diagram n) :
    (tableL D).2 = n * (n + 1) + 2 * n * n.choose 2 ∧ (tableL D).2 ≤ 2 * n * count n := by
  have e : (tableL D).2 = n * (n + 1) + 2 * n * n.choose 2 := by
    show (n + 1) * (ranks D.initial).length + (emitL (ranks D.initial) D.word).2 = _
    rw [ranks_length, emitL_cost, D.length]
    ring
  refine ⟨e, ?_⟩
  rw [e, count]
  nlinarith [Nat.zero_le n, Nat.zero_le (n.choose 2)]

/-- The computed rows are the initial cuts, then the event rows, of `Sweep.below`. -/
theorem tableL_rows (D : Diagram n) (top : Fin n → Bool) :
    (∀ k : Fin (n + 1), (tableL D).1[k.val]? = some (List.ofFn (below (D.wiring top) (.inl k)))) ∧
    (∀ e : Event n,
      (tableL D).1[n + 1 + e.val]? = some (List.ofFn (below (D.wiring top) (.inr e)))) := by
  have len : (initialRows (ranks D.initial) n).length = n + 1 := by
    rw [initialRows, List.length_map, List.length_range]
  constructor
  · intro k
    show (initialRows _ n ++ _)[k.val]? = _
    rw [List.getElem?_append_left (by rw [len]; exact k.isLt), initialRows, List.getElem?_map,
      List.getElem?_range k.isLt, Option.map_some, ranks, List.map_ofFn]
    rfl
  · intro e
    show (initialRows _ n ++ _)[n + 1 + e.val]? = _
    rw [List.getElem?_append_right (by rw [len]; omega), len, Nat.add_sub_cancel_left,
      emitL_rows, List.getElem?_eq_getElem (D.idx_lt e), Option.map_some]
    congr 1
    congr 1
    funext i
    show decide _ = decide (D.after e i ≤ D.after e (D.hi e))
    rw [decide_eq_decide, Fin.le_def, D.hi_after]
    rfl

end MRCN.Arrangement.Sweep.Raw
