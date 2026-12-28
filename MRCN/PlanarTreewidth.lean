import MRCN.PlanarGraph
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Sum

/-!
# The planar reduction: treewidth at most 2 (Theorem 3.7)

The pinned Mathlib build has no graph library, so trees and tree
decompositions are written directly:

* `RTree ι`: a rooted tree on `ι`, given by parent pointers with depths
  (each depth one more than the parent's) and exactly one root. The tree
  edges join each node to its parent.
* `TreeDec A k`: a tree decomposition of width at most `k`.
  - The tree is finite.
  - Bags are finite vertex sets of size at most `k + 1`.
  - Every vertex and every edge lies in some bag.
  - For each vertex, the nodes whose bags contain it induce a connected
    subtree: any two of them are joined by a tree path through such nodes.
* `TreewidthLE A k := Nonempty (TreeDec A k)`.

`Red.treewidth_le`: the output graph of the reduction has treewidth at most 2.
The decomposition has these bags:
- the root `{x, y}`;
- `{x, y, b_q}` under the root;
- `{y, a_0}` under the root;
- `{y, b_{w i}, a_{i+1}}` under `b_{w i}`'s bag;
- `{y, a_k, D_m}` under `a_k`'s bag;
- `{x, b_q, E_m}` under `b_q`'s bag.

`climb` reduces the connectivity condition to one local check: every node
containing `v`, other than `v`'s top node, has a parent that also contains `v`.
-/

set_option autoImplicit false
noncomputable section
namespace MRCN.Planar
open Finset

/-- A rooted tree: parent pointers with depths and a unique root. -/
structure RTree (ι : Type) where
  par : ι → Option ι
  dep : ι → ℕ
  dep_par : ∀ i j, par i = some j → dep i = dep j + 1
  root : ι
  root_par : par root = none
  unique_root : ∀ i, par i = none → i = root

/-- A tree decomposition of width at most `k`. -/
structure TreeDec {W : Type} (A : W → W → Prop) (k : ℕ) where
  ι : Type
  fin : Finite ι
  T : RTree ι
  bag : ι → Finset W
  cover_v : ∀ v, ∃ i, v ∈ bag i
  cover_e : ∀ u v, A u v → ∃ i, u ∈ bag i ∧ v ∈ bag i
  running : ∀ v i j, v ∈ bag i → v ∈ bag j →
    Relation.ReflTransGen
      (fun a b => (T.par a = some b ∨ T.par b = some a) ∧ v ∈ bag a ∧ v ∈ bag b) i j
  width : ∀ i, (bag i).card ≤ k + 1

/-- Treewidth at most `k`. -/
def TreewidthLE {W : Type} (A : W → W → Prop) (k : ℕ) : Prop := Nonempty (TreeDec A k)

/-- If every node of `S` other than `t` has its parent in `S`, then every node of `S`
reaches `t` by a tree path inside `S`. -/
theorem climb {ι : Type} (T : RTree ι) (S : ι → Prop) (t : ι)
    (h : ∀ i, S i → i = t ∨ ∃ j, T.par i = some j ∧ S j) :
    ∀ i, S i → Relation.ReflTransGen
      (fun a b => (T.par a = some b ∨ T.par b = some a) ∧ S a ∧ S b) i t := by
  suffices ∀ n i, T.dep i = n → S i → Relation.ReflTransGen
      (fun a b => (T.par a = some b ∨ T.par b = some a) ∧ S a ∧ S b) i t from
    fun i => this _ i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i hi hS
    rcases h i hS with rfl | ⟨j, hj, hSj⟩
    · exact .refl
    · exact .head ⟨Or.inl hj, hS, hSj⟩
        (ih (T.dep j) (by have := T.dep_par i j hj; omega) j rfl hSj)

/-- The nodes of the reduction's decomposition. -/
inductive Node (r na nb len : ℕ)
  | R
  | B (q : Fin (r + 1))
  | A0
  | Ai (i : Fin len)
  | Dn (m : Fin na)
  | En (m : Fin nb)

namespace Node
variable {r na nb len : ℕ}

def code : Node r na nb len → Unit ⊕ Fin (r + 1) ⊕ Unit ⊕ Fin len ⊕ Fin na ⊕ Fin nb
  | .R => .inl ()
  | .B q => .inr (.inl q)
  | .A0 => .inr (.inr (.inl ()))
  | .Ai i => .inr (.inr (.inr (.inl i)))
  | .Dn m => .inr (.inr (.inr (.inr (.inl m))))
  | .En m => .inr (.inr (.inr (.inr (.inr m))))

theorem code_inj : Function.Injective (code : Node r na nb len → _) := by
  intro a b h
  cases a <;> cases b <;> simp_all [code]

instance : Finite (Node r na nb len) := Finite.of_injective _ code_inj

end Node

namespace Red
variable {r : ℕ} (K : ℕ) (arcs : List (Fin r × Fin r)) (loop : ∀ a ∈ arcs, a.1 ≠ a.2)

abbrev N := Node r (na K arcs) (nb r K) (len arcs)

instance : DecidablePred (Valid K arcs) := fun v => by
  cases v <;> dsimp only [Valid] <;> infer_instance

include loop in
theorem bA_pred_lt (m : Fin (na K arcs)) (hb : bA K arcs m ≠ 0) : bA K arcs m - 1 < len arcs := by
  have := bA_le_top K arcs m
  rw [len_eq arcs loop]
  omega

def npar : N K arcs → Option (N K arcs)
  | .R => none
  | .B _ => some .R
  | .A0 => some .R
  | .Ai i => some (.B ⟨sym arcs i, Nat.lt_succ_of_lt ((McGarvey.word r arcs).get i).isLt⟩)
  | .Dn m => if h : bA K arcs m = 0 then some .A0
      else some (.Ai ⟨bA K arcs m - 1, bA_pred_lt K arcs loop m h⟩)
  | .En m => some (.B ⟨bB r K m, Nat.lt_succ_of_le (bB_le r K m)⟩)

def ndep : N K arcs → ℕ
  | .R => 0
  | .B _ => 1
  | .A0 => 1
  | .Ai _ => 2
  | .Dn m => if bA K arcs m = 0 then 2 else 3
  | .En _ => 2

def tree : RTree (N K arcs) where
  par := npar K arcs loop
  dep := ndep K arcs
  dep_par := by
    intro i j h
    rcases i with _ | q | _ | i | m | m
    · simp [npar] at h
    · simp only [npar] at h
      cases h
      rfl
    · simp only [npar] at h
      cases h
      rfl
    · simp only [npar] at h
      cases h
      rfl
    · simp only [npar] at h
      split_ifs at h with hb
      · cases h
        simp [ndep, hb]
      · cases h
        simp [ndep, hb]
    · simp only [npar] at h
      cases h
      rfl
  root := .R
  root_par := rfl
  unique_root := by
    intro i h
    rcases i with _ | q | _ | i | m | m
    · rfl
    all_goals simp [npar] at h
    split_ifs at h

def bagV : N K arcs → Finset V
  | .R => {V.x, V.y}
  | .B q => {V.x, V.y, V.b q.val}
  | .A0 => {V.y, V.a 0}
  | .Ai i => {V.y, V.b (sym arcs i), V.a (i.val + 1)}
  | .Dn m => {V.y, V.a (bA K arcs m), V.D m.val}
  | .En m => {V.x, V.b (bB r K m), V.E m.val}

def bag (i : N K arcs) : Finset (Vx K arcs) := (bagV K arcs i).subtype (Valid K arcs)

theorem mem_bag (v : Vx K arcs) (i : N K arcs) : v ∈ bag K arcs i ↔ v.1 ∈ bagV K arcs i :=
  Finset.mem_subtype

theorem bag_card (i : N K arcs) : (bag K arcs i).card ≤ 3 := by
  rw [bag, Finset.card_subtype]
  refine (card_filter_le _ _).trans ?_
  rcases i with _ | q | _ | i | m | m <;> simp only [bagV]
  · exact card_le_two.trans (by norm_num)
  · exact card_le_three
  · exact card_le_two.trans (by norm_num)
  all_goals exact card_le_three

/-- The top node of each vertex. -/
def top : Vx K arcs → N K arcs
  | ⟨.y, _⟩ => .R
  | ⟨.x, _⟩ => .R
  | ⟨.b q, h⟩ => .B ⟨q, Nat.lt_succ_of_le h⟩
  | ⟨.a 0, _⟩ => .A0
  | ⟨.a (k + 1), h⟩ => .Ai ⟨k, by
      have h' : k + 1 ≤ Ln arcs := h
      rw [len_eq arcs loop]
      omega⟩
  | ⟨.D m, h⟩ => .Dn ⟨m, h⟩
  | ⟨.E m, h⟩ => .En ⟨m, h⟩

theorem top_mem (v : Vx K arcs) : v.1 ∈ bagV K arcs (top K arcs loop v) := by
  obtain ⟨w, hw⟩ := v
  rcases w with m | m | k | q | _ | _
  · simp [top, bagV]
  · simp [top, bagV]
  · rcases k with _ | k <;> simp [top, bagV]
  · simp [top, bagV]
  · simp [top, bagV]
  · simp [top, bagV]

theorem up (v : Vx K arcs) (i : N K arcs) (hv : v.1 ∈ bagV K arcs i) :
    i = top K arcs loop v ∨ ∃ j, npar K arcs loop i = some j ∧ v.1 ∈ bagV K arcs j := by
  obtain ⟨w, hw⟩ := v
  simp only at hv ⊢
  rcases i with _ | q | _ | i | m | m <;>
    simp only [bagV, Finset.mem_insert, Finset.mem_singleton] at hv
  · rcases hv with rfl | rfl <;> exact Or.inl rfl
  · rcases hv with rfl | rfl | rfl
    · exact Or.inr ⟨.R, rfl, by simp [bagV]⟩
    · exact Or.inr ⟨.R, rfl, by simp [bagV]⟩
    · exact Or.inl rfl
  · rcases hv with rfl | rfl
    · exact Or.inr ⟨.R, rfl, by simp [bagV]⟩
    · exact Or.inl rfl
  · rcases hv with rfl | rfl | rfl
    · exact Or.inr ⟨_, rfl, by simp [bagV]⟩
    · exact Or.inr ⟨_, rfl, by simp [bagV]⟩
    · exact Or.inl rfl
  · by_cases hb : bA K arcs m = 0
    · rcases hv with rfl | rfl | rfl
      · exact Or.inr ⟨.A0, by simp [npar, hb], by simp [bagV]⟩
      · exact Or.inr ⟨.A0, by simp [npar, hb], by simp [bagV, hb]⟩
      · exact Or.inl rfl
    · have e : bA K arcs m - 1 + 1 = bA K arcs m := Nat.sub_add_cancel (Nat.pos_of_ne_zero hb)
      rcases hv with rfl | rfl | rfl
      · exact Or.inr ⟨.Ai ⟨bA K arcs m - 1, bA_pred_lt K arcs loop m hb⟩, by simp [npar, hb],
          by simp [bagV]⟩
      · exact Or.inr ⟨.Ai ⟨bA K arcs m - 1, bA_pred_lt K arcs loop m hb⟩, by simp [npar, hb],
          by simp [bagV, e]⟩
      · exact Or.inl rfl
  · rcases hv with rfl | rfl | rfl
    · exact Or.inr ⟨_, rfl, by simp [bagV]⟩
    · exact Or.inr ⟨_, rfl, by simp [bagV]⟩
    · exact Or.inl rfl

def enode : Edge (na K arcs) (nb r K) (len arcs) → N K arcs
  | .inl m => .Dn m
  | .inr (.inl m) => .Dn m
  | .inr (.inr (.inl m)) => .En m
  | .inr (.inr (.inr (.inl m))) => .En m
  | .inr (.inr (.inr (.inr i))) => .Ai i

theorem eds_mem (e : Edge (na K arcs) (nb r K) (len arcs)) :
    (eds K arcs e).1 ∈ bagV K arcs (enode K arcs e) ∧
      (eds K arcs e).2 ∈ bagV K arcs (enode K arcs e) := by
  rcases e with m | m | m | m | i <;> simp [eds, ends, enode, bagV]

include loop in
/-- **Treewidth at most 2.** -/
theorem treewidth_le : TreewidthLE (Adj K arcs) 2 := by
  refine ⟨⟨N K arcs, inferInstance, tree K arcs loop, bag K arcs, ?_, ?_, ?_, bag_card K arcs⟩⟩
  · intro v
    exact ⟨top K arcs loop v, (mem_bag K arcs _ _).mpr (top_mem K arcs loop v)⟩
  · intro u v h
    obtain ⟨-, e, he | he⟩ := h
    · have := eds_mem K arcs e
      rw [he] at this
      exact ⟨_, (mem_bag K arcs _ _).mpr this.1, (mem_bag K arcs _ _).mpr this.2⟩
    · have := eds_mem K arcs e
      rw [he] at this
      exact ⟨_, (mem_bag K arcs _ _).mpr this.2, (mem_bag K arcs _ _).mpr this.1⟩
  · intro v i j hi hj
    have step : ∀ a, v ∈ bag K arcs a → a = top K arcs loop v ∨
        ∃ b, (tree K arcs loop).par a = some b ∧ v ∈ bag K arcs b := by
      intro a ha
      rcases up K arcs loop v a ((mem_bag K arcs _ _).mp ha) with h | ⟨b, hb, hm⟩
      · exact Or.inl h
      · exact Or.inr ⟨b, hb, (mem_bag K arcs _ _).mpr hm⟩
    have ci := climb (tree K arcs loop) (fun a => v ∈ bag K arcs a) _ step i hi
    have cj := climb (tree K arcs loop) (fun a => v ∈ bag K arcs a) _ step j hj
    have symm : Symmetric (fun a b => ((tree K arcs loop).par a = some b ∨
        (tree K arcs loop).par b = some a) ∧ v ∈ bag K arcs a ∧ v ∈ bag K arcs b) :=
      fun _ _ ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩
    exact ci.trans (Relation.ReflTransGen.symmetric symm cj)

end Red
end MRCN.Planar
