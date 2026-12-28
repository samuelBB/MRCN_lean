import MRCN.PlanarOutput

/-! # The planar output as an explicit list

The edge list of the reduction in the order in which the program writes it:
two lists for each fan and one edge for each letter of the word. Labels are
closed formulas, and the word is read block by block. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.PlanarOut
open Finset Split Planar Planar.Red Planar.Numbered
open scoped Classical

theorem ofFn_sum {β : Type} {n m : ℕ} (g : Fin n ⊕ Fin m → β) :
    List.ofFn (fun j => g (finSumFinEquiv.symm j)) = List.ofFn (fun i => g (.inl i)) ++ List.ofFn (fun i => g (.inr i)) := by
  rw [← List.ofFn_fin_append]
  congr 1
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp

theorem ofFn_glue {β A : Type} {n m : ℕ} (e : A ≃ Fin m) (g : Fin n ⊕ A → β) :
    List.ofFn (fun j => g ((glue e).symm j)) =
      List.ofFn (fun i => g (.inl i)) ++ List.ofFn (fun i => g (.inr (e.symm i))) := by
  have := ofFn_sum (fun x : Fin n ⊕ Fin m => g (((Equiv.refl _).sumCongr e).symm x))
  simpa [glue] using this

theorem ofFn_range {β : Type} (n : ℕ) (f : ℕ → β) : List.ofFn (fun i : Fin n => f i.val) = (List.range n).map f := by
  apply List.ext_getElem <;> simp

variable {r : ℕ}

/-- Label of the interior vertex m of the first fan. -/
def nameD (L r m : ℕ) : ℕ := 2 + (L+1 + (r+1 + m))
def nameB (L q : ℕ) : ℕ := 2 + (L+1 + q)

/-- The bundle of path m in the first fan. -/
def bundleA (K : ℕ) (arcs : List (Fin r × Fin r)) (m : ℕ) : ℕ :=
  ∑ j ∈ range (Ln arcs), if th K arcs j < m+1 then 1 else 0
def bundleB (r K m : ℕ) : ℕ := ∑ p ∈ range r, if K*(p+1) < m+1 then 1 else 0

theorem bundleA_eq (K : ℕ) (arcs : List (Fin r × Fin r)) (m : Fin (na K arcs)) :
    bA K arcs m = bundleA K arcs m.val := by
  unfold bA bundleA
  rw [card_filter]
  exact sum_congr rfl fun j _ => by simp only [Nat.lt_succ_iff]

theorem bundleB_eq (r : ℕ) {K : ℕ} (pos : 0 < K) (m : Fin (nb r K)) : bB r K m = bundleB r K m.val := by
  unfold bB bundleB
  rw [← card_filter]
  have e : (range r).filter (fun p => K*(p+1) < m.val+1) = range (min (m.val / K) r) := by
    ext p
    simp only [mem_filter, mem_range, lt_min_iff, Nat.lt_succ_iff]
    rw [Nat.mul_comm K, ← Nat.le_div_iff_mul_le pos, Nat.succ_le_iff]
    exact and_comm
  rw [e, card_range]

/-- The letters of the word as numbers. -/
def letters (arcs : List (Fin r × Fin r)) : List ℕ := (McGarvey.word r arcs).map Fin.val

def edgeList (K : ℕ) (arcs : List (Fin r × Fin r)) : List (ℕ × ℕ) :=
  let L := Ln arcs
  (List.range (na K arcs)).map (fun m => (nameD L r m, 1)) ++
  ((List.range (na K arcs)).map (fun m => (nameD L r m, 2 + bundleA K arcs m)) ++
  ((List.range (nb r K)).map (fun m => (nameD L r (na K arcs + m), 0)) ++
  ((List.range (nb r K)).map (fun m => (nameD L r (na K arcs + m), nameB L (bundleB r K m))) ++
  (List.range (len arcs)).map (fun i => (2 + (i+1), nameB L ((letters arcs).getD i 0))))))

theorem listing_output {K : ℕ} (pos : 0 < K) (arcs : List (Fin r × Fin r)) (loop : ∀ a ∈ arcs, a.1 ≠ a.2) :
    listing (output K arcs loop) = edgeList K arcs := by
  let g : Planar.Edge (na K arcs) (nb r K) (len arcs) → ℕ × ℕ := fun e =>
    ((label K arcs (Bundle.graph K arcs loop e).1).val, (label K arcs (Bundle.graph K arcs loop e).2).val)
  have a : listing (output K arcs loop) = List.ofFn (fun j => g ((number K arcs).symm j)) := rfl
  have b := ofFn_glue (glue (glue finSumFinEquiv)) g
  have c := ofFn_glue (glue finSumFinEquiv) fun x => g (.inr x)
  have d := ofFn_glue finSumFinEquiv fun x => g (.inr (.inr x))
  have e := ofFn_sum fun x => g (.inr (.inr (.inr x)))
  refine (a.trans b).trans ?_
  rw [c, d, e]
  unfold edgeList
  dsimp only
  simp only [← ofFn_range]
  have s (i : Fin (len arcs)) : (letters arcs).getD i.val 0 = sym arcs i := by
    simp [letters, sym, List.getD_eq_getElem?_getD]
  simp only [s, ← bundleA_eq, ← bundleB_eq r pos]
  rfl

end MRCN.PlanarOut
