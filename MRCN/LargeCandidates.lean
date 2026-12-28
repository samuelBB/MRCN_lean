import MRCN.InputParser

set_option autoImplicit false
namespace MRCN.Split.LargeCandidates

open Block

section Geometry

variable {α : Type} [DecidableEq α] [Fintype α]

theorem idxOf_lt_iff {α : Type} [DecidableEq α] (xs : List α) (r : α → ℕ)
    (h : xs.Pairwise fun x y => r x < r y) {x y : α} (hx : x ∈ xs) (hy : y ∈ xs) :
    xs.idxOf x < xs.idxOf y ↔ r x < r y := by
  have rank_lt {u v : α} (hu : u ∈ xs) (hv : v ∈ xs) (hidx : xs.idxOf u < xs.idxOf v) :
      r u < r v := by
    have p := List.pairwise_iff_getElem.mp h _ _
      (List.idxOf_lt_length_of_mem hu) (List.idxOf_lt_length_of_mem hv) hidx
    simpa [List.getElem_idxOf] using p
  refine ⟨rank_lt hx hy,fun hr => ?_⟩
  rcases lt_trichotomy (xs.idxOf x) (xs.idxOf y) with hlt | heq | hgt
  · exact hlt
  · have ex := List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)
    have ey := List.getElem_idxOf (List.idxOf_lt_length_of_mem hy)
    have eq : x = y := by rw [← ex, ← ey]; congr
    subst y
    exact (lt_irrefl _ hr).elim
  · exact (lt_asymm hr (rank_lt hy hx hgt)).elim

  end Geometry

private theorem idxOf_map {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (inj : Function.Injective f) (xs : List α) (x : α) :
    (xs.map f).idxOf (f x) = xs.idxOf x := by
  induction xs with
  | nil => rfl
  | cons y ys ih => simp [List.idxOf_cons, Bool.cond_eq_ite, inj.eq_iff, ih]

theorem listScore_map {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (inj : Function.Injective f) (edges : List (Pair α)) (order : List α) :
    SmallSearch.listScore (edges.map (fun e => (f e.1,f e.2))) (order.map f) =
      SmallSearch.listScore edges order := by
  have r : SmallSearch.rankEdges (edges.map (fun e => (f e.1,f e.2))) (order.map f) =
      SmallSearch.rankEdges edges order := by simp [SmallSearch.rankEdges, List.map_map, idxOf_map f inj]
  simp only [SmallSearch.listScore, r]

theorem crossings_eq_cast_score {α ι : Type} [Fintype ι] (G : ι → Pair α) (d : α → Pt) :
    Precision.crossings G d = (score G (geom d) : ℝ) := by
  classical
  have h := congrArg (fun n : ℕ => (n:ℝ)) (double G (geom_law d))
  push_cast at h
  calc
    Precision.crossings G d = (∑ i, ∑ j, (tick (geom d (G i) (G j)) : ℝ)) / 2 := by
      unfold Precision.crossings
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [Graph.proper_iff]
      change mark (geom d (G i) (G j)) = (tick (geom d (G i) (G j)):ℝ)
      simp [mark,tick]
    _ = _ := by rw [← h]; ring

end MRCN.Split.LargeCandidates
