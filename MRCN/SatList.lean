import MRCN.SatOrder
import MRCN.SatEntry
import MRCN.CubicList

/-! # The cubic graph of a 3SAT formula as an edge list

`edges ks` lists the 96 edges of each clause of a list of literal codes.
`listed` shows that it is a simple cubic graph whose maximum cut is that of
`Formula.graph`. `out_flat` writes the list with elementary arithmetic, which
the counted program follows. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Split.Sat
open Finset Chain.Lists StarOut DenseOut PlanarOut

/-! ## The template of one clause -/

def slots : List Slot := (List.finRange 84).map .inl ++ tail12.map .inr

theorem slots_nodup : slots.Nodup := by
  refine List.Nodup.append ((List.nodup_finRange _).map Sum.inl_injective) (tail12_nodup.map Sum.inr_injective) ?_
  intro x hx hy
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
  obtain ⟨b, -, h⟩ := List.mem_map.mp hy
  cases h
theorem slots_mem (e : Slot) : e ∈ slots := by
  rcases e with e | e
  · exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange e))
  · exact List.mem_append_right _ (List.mem_map_of_mem (tail12_mem e.1 e.2))
theorem slots_length : slots.length = 96 := by
  rw [slots, List.length_append, List.length_map, List.length_map, List.length_finRange]; rfl

/-! ## Vertex numbers -/

def spot {m : ℕ} (x : Fin m × Fin 64) : ℕ := 64*x.1.val + x.2.val
theorem spot_inj {m : ℕ} : Function.Injective (spot (m := m)) := by
  intro x y h
  have := x.2.isLt; have := y.2.isLt
  unfold spot at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
theorem spot_lt {m : ℕ} (x : Fin m × Fin 64) : spot x < 64*m := by
  have := x.1.isLt; have := x.2.isLt; unfold spot; omega

section
variable (ks : List ℕ)
def edges : List (ℕ × ℕ) := (Chain.Lists.order (size ks) slots).map fun e => pair spot ((formula ks).graph e)

theorem edges_lt : ∀ e ∈ edges ks, e.1 < 64*size ks ∧ e.2 < 64*size ks := pair_lt _ _ spot_lt _

theorem edges_length : (edges ks).length = 96*size ks := by
  unfold edges
  rw [List.length_map, order_length, slots_length, Nat.mul_comm]

def numbering : Numbering (formula ks).graph (table (64*size ks) (edges ks) (edges_lt ks)) :=
  tabled _ spot spot_inj spot_lt (by simp [Nat.mul_comm]) _ (order_nodup _ slots_nodup) (order_mem slots_mem) _

theorem edges_plain : Plain (64*size ks) (edges ks) :=
  plain_of_simple (edges_lt ks) ((numbering ks).simple (formula ks).simple)

theorem edges_cubic (v) : degree (table (64*size ks) (edges ks) (edges_plain ks).1) v = 3 := by
  obtain ⟨x, rfl⟩ := (numbering ks).vertex.surjective v
  exact (same_degree (numbering ks) x).trans ((formula ks).cubic x)
end

/-- Numbered graphs have equal maximum cuts. -/
theorem same_mc {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J] {G : I → Pair X} {H : J → Pair Y}
    (M : Numbering G H) : mc H = mc G := by
  have pull (u : Y → Bool) : cut H u = cut G (u ∘ M.vertex) := by
    unfold cut
    refine (Fintype.sum_equiv M.edge _ _ fun i => ?_).symm
    rw [M.ends]; rfl
  apply le_antisymm
  · obtain ⟨u, e⟩ := best H
    rw [← e, pull]; exact le_mc _ _
  · obtain ⟨u, e⟩ := best G
    rw [← e, show u = (u ∘ M.vertex.symm) ∘ M.vertex from by funext x; simp, ← pull]
    exact le_mc _ _

theorem edges_mc (ks : List ℕ) : mc (table (64*size ks) (edges ks) (edges_plain ks).1) = mc (formula ks).graph :=
  same_mc (numbering ks)

/-! ## The list in numbers -/

def sgn (o : ℕ) (ks : List ℕ) : ℕ := code ks o - 2*(code ks o/2)
def goal (ks : List ℕ) (o : ℕ) : ℕ := nxt (name ks) (3*size ks) o

/-- The numbers of clause j. -/
def row (ks : List ℕ) (j : ℕ) : List ℕ :=
  (List.range 168).map (fun i => 64*j + entry (sgn (3*j+0) ks) (sgn (3*j+1) ks) (sgn (3*j+2) ks) i) ++
  tail12.flatMap fun p => [64*j + outN p.1 p.2,
    64*(goal ks (3*j+p.1.val)/3) + (shift p.2 + 4*(goal ks (3*j+p.1.val) - 3*(goal ks (3*j+p.1.val)/3)))]

theorem flat_of_map {α : Type} (l : List α) (f : α → ℕ × ℕ) : flat (l.map f) = l.flatMap fun x => [(f x).1, (f x).2] := by
  unfold flat; rw [List.flatMap_map]
theorem flat_of_flatMap {α : Type} (l : List α) (f : α → List (ℕ × ℕ)) : flat (l.flatMap f) = l.flatMap fun x => flat (f x) := by
  unfold flat; rw [List.flatMap_assoc]

theorem finRange_flatMap {β : Type} (n : ℕ) (f : ℕ → List β) :
    (List.finRange n).flatMap (fun i => f i.val) = (List.range n).flatMap f := by
  rw [show List.range n = (List.finRange n).map Fin.val from List.ext_getElem (by simp) (by intros; simp), List.flatMap_map]

theorem inner_list (s : Fin 3 → Bool) : (List.finRange 84).map (inner s) = pairs s := by
  apply List.ext_getElem
  · simp [len s]
  · intro i h1 h2
    simp [inner_eq]

theorem bit_mod (n : ℕ) : bit (decide (n % 2 = 1)) = n - 2*(n/2) := by
  unfold bit
  by_cases h : n % 2 = 1
  · rw [decide_eq_true h, if_pos rfl]; omega
  · rw [decide_eq_false h, if_neg Bool.false_ne_true]; omega

theorem inner_row (ks : List ℕ) (j : Fin (size ks)) :
    flat ((List.finRange 84).map fun e => pair spot ((formula ks).graph (j, .inl e))) =
      (List.range 168).map fun i => 64*j.val + entry (sgn (3*j.val+0) ks) (sgn (3*j.val+1) ks) (sgn (3*j.val+2) ks) i := by
  have step (e : Fin 84) : pair spot ((formula ks).graph (j, .inl e)) =
      (fun p : ℕ × ℕ => (64*j.val + p.1, 64*j.val + p.2)) (inner ((formula ks).sign j) e) := by
    have h := small (inner_mem ((formula ks).sign j) e)
    simp only [Formula.graph, pair, spot, slot_val h.1, slot_val h.2]
  have shiftAll (l : List (ℕ × ℕ)) : flat (l.map fun p => (64*j.val + p.1, 64*j.val + p.2)) = (flat l).map (64*j.val + ·) := by
    unfold flat; rw [List.flatMap_map, List.map_flatMap]; rfl
  rw [List.map_congr_left fun e _ => step e, show (fun e => (fun p : ℕ × ℕ => (64*j.val + p.1, 64*j.val + p.2)) (inner ((formula ks).sign j) e)) =
      (fun p : ℕ × ℕ => (64*j.val + p.1, 64*j.val + p.2)) ∘ inner ((formula ks).sign j) from rfl, ← List.map_map, inner_list,
    shiftAll, signs ((formula ks).sign j)]
  change ((pairs _).flatMap fun e => [e.1, e.2]).map _ = _
  rw [entries, List.map_map]
  simp only [formula, bit_mod]
  rfl

theorem outer_row (ks : List ℕ) (j : Fin (size ks)) (p : Fin 3 × Fin 4) :
    pair spot ((formula ks).graph (j, .inr p)) = (64*j.val + outN p.1 p.2,
      64*(goal ks (3*j.val+p.1.val)/3) + (shift p.2 + 4*(goal ks (3*j.val+p.1.val) - 3*(goal ks (3*j.val+p.1.val)/3)))) := by
  have t := at_turn ks (size ks) (j, p.1)
  change at' ((formula ks).next (j, p.1)) = goal ks (3*j.val+p.1.val) at t
  have r := ((formula ks).next (j, p.1)).2.isLt
  have z := slot_val (into_lt ((formula ks).next (j, p.1)).2 p.2)
  simp only [Formula.graph, pair, spot, slot_val (out_lt _ _), z, ← t, at']
  simp only [intoN]
  refine Prod.ext rfl ?_
  dsimp only
  omega

theorem out_flat (ks : List ℕ) : flat (edges ks) = (List.range (size ks)).flatMap (row ks) := by
  unfold edges Chain.Lists.order
  rw [List.map_flatMap, flat_of_flatMap, ← finRange_flatMap]
  refine List.flatMap_congr fun j _ => ?_
  rw [List.map_map, slots, List.map_append, flat_append, List.map_map, List.map_map]
  refine congrArg₂ (· ++ ·) (inner_row ks j) ?_
  rw [flat_of_map]
  refine List.flatMap_congr fun p _ => ?_
  have h := outer_row ks j p
  simp only [Function.comp]
  rw [h]

end MRCN.Split.Sat
