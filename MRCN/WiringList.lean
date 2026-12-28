import MRCN.RankCheck
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.List.Range

/-! The diagram conditions on plain lists of naturals. A header n and a
list ys spell a diagram exactly when the first n entries contain every
number below n, the remaining entries are positions k with k + 1 < n and
number n choose 2, and replaying them sends each initial rank p to
n − 1 − p. The snapshot table is also read off the same lists. -/
set_option autoImplicit false
namespace MRCN.Incidence.Wiring
open Arrangement.Sweep.Raw Header

variable {n : ℕ}

/-- Ranks after a word of swaps, on lists. -/
def replay (ps ks : List ℕ) : List ℕ := ks.foldl (fun r k => r.map (swapNat k)) ps

theorem replay_ranks (σ : Fin n ≃ Fin n) (ks : List (Pos n)) :
    replay (ranks σ) (ks.map Subtype.val) = ranks (run σ ks) := by
  induction ks generalizing σ with
  | nil => rfl
  | cons k ks ih =>
    show replay ((ranks σ).map (swapNat k.1)) (ks.map Subtype.val) = _
    rw [ranks_step, ih, run_cons]

theorem replay_length (ps ks : List ℕ) : (replay ps ks).length = ps.length := by
  induction ks generalizing ps with
  | nil => rfl
  | cons k ks ih => show (replay (ps.map (swapNat k)) ks).length = _; rw [ih, List.length_map]

/-- Reversing every pair pins the final rank. -/
theorem mirror {σ τ : Fin n ≃ Fin n} :
    (∀ i j, i ≠ j → (τ i < τ j ↔ σ j < σ i)) ↔ ∀ i, (σ i).val + (τ i).val + 1 = n := by
  constructor
  · intro h i
    have a : (Finset.univ.filter fun j => τ j < τ i).card = (τ i).val := by
      rw [← Fin.card_Iio (τ i), ← Finset.card_map τ.toEmbedding]
      congr 1
      ext j
      simp [Finset.mem_map_equiv]
    have b : (Finset.univ.filter fun j => σ i < σ j).card = n - 1 - (σ i).val := by
      rw [← Fin.card_Ioi (σ i), ← Finset.card_map σ.toEmbedding]
      congr 1
      ext j
      simp [Finset.mem_map_equiv]
    have c : (Finset.univ.filter fun j => τ j < τ i) = Finset.univ.filter fun j => σ i < σ j := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases e : j = i
      · subst e; simp
      · exact h j i e
    rw [c, b] at a
    have := (σ i).isLt
    omega
  · intro h i j _
    have a := h i
    have b := h j
    rw [Fin.lt_def, Fin.lt_def]
    omega

/-- The list conditions, in the order they are checked. -/
structure Spells (n : ℕ) (ys : List ℕ) : Prop where
  enough : n ≤ ys.length
  covers : ∀ c < n, c ∈ ys.take n
  range : ∀ k ∈ ys.drop n, k + 1 < n
  count : (ys.drop n).length = n.choose 2
  turned : ∀ z ∈ (ys.take n).zip (replay (ys.take n) (ys.drop n)), z.1 + z.2 + 1 = n

theorem covers_isPerm {ps : List ℕ} (len : ps.length = n) (h : ∀ c < n, c ∈ ps) : IsPerm n ps := by
  have sub : (List.range n).Subperm ps :=
    List.subperm_of_subset List.nodup_range fun c hc => h c (List.mem_range.mp hc)
  have p : (List.range n).Perm ps := sub.perm_of_length_le (by rw [len, List.length_range])
  exact ⟨len, p.nodup_iff.mp List.nodup_range, fun y hy => List.mem_range.mp (p.mem_iff.mpr hy)⟩

private theorem zip_ranks (σ τ : Fin n ≃ Fin n) :
    (∀ z ∈ (ranks σ).zip (ranks τ), z.1 + z.2 + 1 = n) ↔ ∀ i, (σ i).val + (τ i).val + 1 = n := by
  have e : (ranks σ).zip (ranks τ) = List.ofFn fun i => ((σ i).val, (τ i).val) := by
    apply List.ext_getElem
    · simp [ranks]
    · intro i h1 h2; simp [ranks]
  rw [e]
  simp [List.mem_ofFn]

theorem spells_iff (ys : List ℕ) :
    Spells n ys ↔ ∃ D : Diagram n, ranks D.initial ++ D.word.map Subtype.val = ys := by
  constructor
  · rintro ⟨a, b, c, d, e⟩
    have len : (ys.take n).length = n := by simp [a]
    obtain ⟨σ, -, r⟩ := perm_readRanks (covers_isPerm len b)
    let ks : List (Pos n) := (ys.drop n).attachWith (fun k => k + 1 < n) c
    have ek : ks.map Subtype.val = ys.drop n := List.attachWith_map_subtype_val _
    rw [← r, ← ek, replay_ranks, zip_ranks] at e
    refine ⟨⟨σ, ks, ?_, mirror.mpr e⟩, ?_⟩
    · rw [← d, ← ek, List.length_map]
    · show ranks σ ++ ks.map Subtype.val = ys
      rw [r, ek, List.take_append_drop]
  · rintro ⟨D, rfl⟩
    have len := ranks_length D.initial
    have t : (ranks D.initial ++ D.word.map Subtype.val).take n = ranks D.initial := by
      rw [List.take_left' len]
    have d : (ranks D.initial ++ D.word.map Subtype.val).drop n = D.word.map Subtype.val := by
      rw [List.drop_left' len]
    refine ⟨by simp [len], ?_, ?_, ?_, ?_⟩
    · intro c hc
      rw [t, ranks, List.mem_ofFn]
      exact ⟨D.initial.symm ⟨c, hc⟩, by simp⟩
    · intro k hk
      rw [d] at hk
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hk
      exact a.property
    · rw [d, List.length_map, D.length]
    · rw [t, d, replay_ranks, zip_ranks]
      exact mirror.mp D.reverses

/-! The table on lists. -/

def cutRow (ps : List ℕ) (c : ℕ) : List Bool := ps.map fun p => decide (p < c)

/-- Event rows, with the current ranks threaded through. -/
def eventRows (ps : List ℕ) : List ℕ → List (List Bool)
  | [] => []
  | k :: ks => (ps.map (swapNat k)).map (fun p => decide (p ≤ k)) :: eventRows (ps.map (swapNat k)) ks

theorem eventRows_append (ps ks : List ℕ) (k : ℕ) :
    eventRows ps (ks ++ [k]) =
      eventRows ps ks ++ [((replay ps ks).map (swapNat k)).map fun p => decide (p ≤ k)] := by
  induction ks generalizing ps with
  | nil => rfl
  | cons j ks ih => rw [List.cons_append, eventRows, ih, eventRows, List.cons_append]; rfl

theorem replay_append (ps ks : List ℕ) (k : ℕ) :
    replay ps (ks ++ [k]) = (replay ps ks).map (swapNat k) := by simp [replay]

def tableRows (n : ℕ) (ys : List ℕ) : List (List Bool) :=
  (List.range (n+1)).map (cutRow (ys.take n)) ++ eventRows (ys.take n) (ys.drop n)

theorem emitL_events (ps : List ℕ) (ks : List (Pos n)) :
    (emitL ps ks).1 = eventRows ps (ks.map Subtype.val) := by
  induction ks generalizing ps with
  | nil => rfl
  | cons k ks ih =>
    show _ :: (emitL (ps.map (swapNat k.1)) ks).1 = _
    rw [ih]; rfl

theorem tableRows_eq (D : Diagram n) :
    tableRows n (ranks D.initial ++ D.word.map Subtype.val) = (tableL D).1 := by
  have len := ranks_length D.initial
  rw [tableRows, List.take_left' len, List.drop_left' len]
  show _ = initialRows (ranks D.initial) n ++ (emitL (ranks D.initial) D.word).1
  rw [emitL_events]
  rfl

end MRCN.Incidence.Wiring
