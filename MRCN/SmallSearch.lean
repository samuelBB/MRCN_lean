import MRCN.SmallOrders
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.MinMax
set_option autoImplicit false
namespace MRCN.Split.SmallSearch
open Finset

variable {X : Type} [DecidableEq X]

def vertexList (edges : List (Pair X)) : List X :=
  (edges.flatMap fun e => [e.1,e.2]).dedup

def orders (edges : List (Pair X)) : List (List X) := (vertexList edges).permutations

def rankEdges (edges : List (Pair X)) (order : List X) : List (ℕ × ℕ) :=
  edges.map fun e => (order.idxOf e.1,order.idxOf e.2)

def crossingFlags (edges : List (ℕ × ℕ)) : List Bool :=
  edges.flatMap fun e => edges.map fun f => crossRanks e.1 e.2 f.1 f.2

def listScore (edges : List (Pair X)) (order : List X) : ℕ :=
  let ranked := rankEdges edges order
  (ranked.map fun e => (ranked.map fun f => (crossRanks e.1 e.2 f.1 f.2).toNat).sum).sum / 2

def scoredOrders (edges : List (Pair X)) : List (List X × ℕ) :=
  (orders edges).map fun order => (order,listScore edges order)

def search (edges : List (Pair X)) : List X :=
  (((scoredOrders edges).argmax Prod.snd).map Prod.fst).getD (vertexList edges)

def edgeGraph (edges : List (Pair X)) (i : Fin edges.length) : Pair X := edges.get i

theorem mem_vertexList (edges : List (Pair X)) (x : X) :
    x ∈ vertexList edges ↔ x ∈ endpoints (edgeGraph edges) := by
  classical
  rw [vertexList,List.mem_dedup,List.mem_flatMap]
  simp only [List.mem_iff_get,endpoints,mem_union,mem_image,mem_univ,true_and,edgeGraph]
  aesop

theorem vertexList_length (edges : List (Pair X)) :
    (vertexList edges).length = (endpoints (edgeGraph edges)).card := by
  have e : (vertexList edges).toFinset = endpoints (edgeGraph edges) := by
    ext x
    rw [List.mem_toFinset,mem_vertexList]
  rw [← e]
  exact (List.toFinset_card_of_nodup (List.nodup_dedup _)).symm

theorem orders_length (edges : List (Pair X)) :
    (orders edges).length ≤ (2 * edges.length).factorial := by
  rw [orders,List.length_permutations,vertexList_length]
  exact Nat.factorial_le (by simpa using endpoints_card (edgeGraph edges))

theorem crossingFlags_length (edges : List (ℕ × ℕ)) :
    (crossingFlags edges).length = edges.length ^ 2 := by
  simp [crossingFlags,List.length_flatMap,pow_two]

theorem pair_work (edges : List (Pair X)) :
    ((orders edges).map fun order => (crossingFlags (rankEdges edges order)).length).sum ≤
      (2 * edges.length).factorial * edges.length ^ 2 := by
  simp only [crossingFlags_length,rankEdges,List.length_map,List.map_const',List.sum_replicate,
    nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ (orders_length edges)

theorem pair_work_under_cap (edges : List (Pair X)) {cap : ℕ} (h : edges.length ≤ cap) :
    ((orders edges).map fun order => (crossingFlags (rankEdges edges order)).length).sum ≤
      (2 * cap).factorial * edges.length ^ 2 :=
  (pair_work edges).trans (Nat.mul_le_mul_right _ (Nat.factorial_le (Nat.mul_le_mul_left 2 h)))

private theorem sum_map_get {α : Type} (l : List α) (f : α → ℕ) :
    (l.map f).sum = ∑ i : Fin l.length, f (l.get i) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change f a + (l.map f).sum = ∑ i : Fin (l.length+1), f ((a :: l).get i)
    rw [Fin.sum_univ_succ,ih]
    rfl

theorem listScore_sum (edges : List (Pair X)) (order : List X) :
    listScore edges order = (∑ i : Fin edges.length, ∑ j : Fin edges.length,
      (crossRanks (order.idxOf (edgeGraph edges i).1) (order.idxOf (edgeGraph edges i).2)
        (order.idxOf (edgeGraph edges j).1) (order.idxOf (edgeGraph edges j).2)).toNat)/2 := by
  simp only [listScore,rankEdges,List.map_map,Function.comp_def]
  rw [sum_map_get]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [sum_map_get]
  rfl

private theorem search_entry (edges : List (Pair X)) :
    (search edges,listScore edges (search edges)) ∈ (scoredOrders edges).argmax Prod.snd := by
  cases e : (scoredOrders edges).argmax Prod.snd with
  | none =>
    have h : (vertexList edges,listScore edges (vertexList edges)) ∈ scoredOrders edges :=
      List.mem_map_of_mem (f:=fun l => (l,listScore edges l))
        (List.mem_permutations.mpr (List.Perm.refl _))
    rw [List.argmax_eq_none.mp e] at h
    exact (List.not_mem_nil h).elim
  | some p =>
    have h : p ∈ (scoredOrders edges).argmax Prod.snd := by simp [e]
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp (List.argmax_mem h)
    simp [search,e]

theorem search_mem (edges : List (Pair X)) : search edges ∈ orders edges := by
  obtain ⟨l,h,e⟩ := List.mem_map.mp (List.argmax_mem (search_entry edges))
  have t : l = search edges := congrArg Prod.fst e
  rwa [← t]

theorem search_best (edges : List (Pair X)) (order : List X) (h : order ∈ orders edges) :
    listScore edges order ≤ listScore edges (search edges) := by
  have p : (order,listScore edges order) ∈ scoredOrders edges :=
    List.mem_map_of_mem (f:=fun l => (l,listScore edges l)) h
  exact List.le_of_mem_argmax (f:=Prod.snd) p (search_entry edges)

/-- Complete an endpoint order with the input vertices that do not occur in it. -/
def appendIsolates (edges : List (Pair X)) (vertices : List X) : List X :=
  search edges ++ vertices.filter fun v => decide (v ∉ search edges)

theorem appendIsolates_perm (edges : List (Pair X)) (vertices : List X)
    (nd : vertices.Nodup) (cover : ∀ v ∈ vertexList edges, v ∈ vertices) :
    List.Perm (appendIsolates edges vertices) vertices := by
  have p := List.mem_permutations.mp (search_mem edges)
  have present (v : X) (h : v ∈ search edges) : v ∈ vertices := cover v (p.mem_iff.mp h)
  have d := p.nodup_iff.mpr (List.nodup_dedup _)
  apply List.perm_of_nodup_nodup_toFinset_eq _ nd
  · ext v
    simp only [List.mem_toFinset,appendIsolates,List.mem_append,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro (h | ⟨h,_⟩)
      · exact present v h
      · exact h
    · intro h
      by_cases e : v ∈ search edges
      · exact Or.inl e
      · exact Or.inr ⟨h,e⟩
  · apply d.append (nd.filter _)
    rw [List.disjoint_left]
    intro v hv hf
    exact (of_decide_eq_true (List.mem_filter.mp hf).2) hv

theorem appendIsolates_score (edges : List (Pair X)) (vertices : List X) :
    listScore edges (appendIsolates edges vertices) = listScore edges (search edges) := by
  have h (x : X) (hx : x ∈ endpoints (edgeGraph edges)) :
      (appendIsolates edges vertices).idxOf x = (search edges).idxOf x := by
    apply List.idxOf_append_of_mem
    exact (List.mem_permutations.mp (search_mem edges)).mem_iff.mpr ((mem_vertexList edges x).mpr hx)
  simp only [listScore_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [h (edgeGraph edges i).1 (endpointGraph (edgeGraph edges) i).1.property,
    h (edgeGraph edges i).2 (endpointGraph (edgeGraph edges) i).2.property,
    h (edgeGraph edges j).1 (endpointGraph (edgeGraph edges) j).1.property,
    h (edgeGraph edges j).2 (endpointGraph (edgeGraph edges) j).2.property]

noncomputable section
open scoped Classical

private theorem order_ranks (edges : List (Pair X)) {order : List X}
    (h : order ∈ orders edges) : ∃ σ : Equiv.Perm (endpoints (edgeGraph edges)),
      ∀ v, order.idxOf v.val = rank (σ v) := by
  have p := List.mem_permutations.mp h
  have nd := p.nodup_iff.mpr (List.nodup_dedup _)
  have sz := p.length_eq.trans (vertexList_length edges)
  let e := (nd.getEquiv order).trans
    (Equiv.subtypeEquivRight fun x => p.mem_iff.trans (mem_vertexList edges x))
  let σ : Equiv.Perm (endpoints (edgeGraph edges)) :=
    e.symm.trans ((finCongr (by simpa using sz)).trans (Fintype.equivFin _).symm)
  exact ⟨σ,fun v => by simp [σ,rank,e,List.Nodup.getEquiv]⟩

private theorem list_of_order (edges : List (Pair X)) (σ : Equiv.Perm (endpoints (edgeGraph edges))) :
    ∃ l ∈ orders edges, ∀ v, l.idxOf v.val = rank (σ v) := by
  let e := (Fintype.equivFin (endpoints (edgeGraph edges))).symm.trans σ.symm
  let l := List.ofFn fun i => (e i).val
  have nd : l.Nodup := List.nodup_ofFn.mpr (Subtype.val_injective.comp e.injective)
  refine ⟨l,List.mem_permutations.mpr (List.perm_of_nodup_nodup_toFinset_eq nd
    (List.nodup_dedup _) ?_),?_⟩
  · ext x
    simp only [List.mem_toFinset,mem_vertexList,l,List.mem_ofFn]
    exact ⟨fun ⟨i,h⟩ => h ▸ (e i).property,fun h => ⟨e.symm ⟨x,h⟩,by simp⟩⟩
  · intro v
    have h := List.idxOf_getElem nd (rank (σ v)) (by
      simpa [l] using rank_lt (σ v))
    simpa [l,e,rank] using h

private theorem listScore_eq (edges : List (Pair X)) (order : List X)
    (σ : Equiv.Perm (endpoints (edgeGraph edges))) (h : ∀ v, order.idxOf v.val = rank (σ v)) :
    listScore edges order = orderScore (edgeGraph edges) σ := by
  rw [listScore_sum,orderScore_rank]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [← h,← h,← h,← h]
  rfl

theorem search_correct [Fintype X] (edges : List (Pair X)) :
    listScore edges (search edges) = opt convex (edgeGraph edges) := by
  obtain ⟨σ,h⟩ := order_ranks edges (search_mem edges)
  apply le_antisymm
  · rw [listScore_eq edges _ σ h]
    exact orderScore_le_opt (edgeGraph edges) σ
  · rw [← smallScore_eq_opt (edgeGraph edges)]
    unfold smallScore
    apply Finset.sup_le
    intro τ _
    obtain ⟨l,m,e⟩ := list_of_order edges τ
    rw [← listScore_eq edges l τ e]
    exact search_best edges l m

end
end MRCN.Split.SmallSearch
