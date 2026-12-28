import MRCN.IncidenceCompute

/-! Number chain nodes by the ordered positions of their base label.
This does not identify the use attached to a leaf by Bounded.nodeOf. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Incidence.Compute
open Bounded

variable {I V : Type} [Fintype I] [Fintype V] (R : I → Finset V) (pos : I → V → Bool)
    (xs : List ℕ) (bn : Base I V → ℕ)
    (counts : ∀ x, cnt R pos x = (fiber xs (bn x)).length)

include counts in
theorem chain_index_lt (n : Node R pos) :
    n.2.val < (fiber xs (bn n.1)).length := by
  rw [← counts]
  exact n.2.isLt

def chainIndex (n : Node R pos) : ℕ :=
  (fiber xs (bn n.1))[n.2.val]'(chain_index_lt R pos xs bn counts n)

theorem chainIndex_spec (n : Node R pos) :
    xs[chainIndex R pos xs bn counts n]? = some (bn n.1) ∧
    rank xs (bn n.1) (chainIndex R pos xs bn counts n) = n.2.val :=
  ⟨(mem_fiber xs _ _).mp (List.getElem_mem _),
    select_rank xs _ ⟨_, chain_index_lt R pos xs bn counts n⟩⟩

theorem chainIndex_injective (hb : Function.Injective bn) :
    Function.Injective (chainIndex R pos xs bn counts) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ e
  obtain ⟨hx,hi⟩ := chainIndex_spec R pos xs bn counts ⟨x,i⟩
  obtain ⟨hy,hj⟩ := chainIndex_spec R pos xs bn counts ⟨y,j⟩
  rw [e] at hx hi
  have h : x = y := hb (Option.some.inj (hx.symm.trans hy))
  subst y
  rw [show i = j from Fin.ext (hi.symm.trans hj)]

theorem chainIndex_covers (x : Base I V) (i : ℕ) (h : xs[i]? = some (bn x)) :
    ∃ k : Fin (cnt R pos x), chainIndex R pos xs bn counts ⟨x,k⟩ = i := by
  obtain ⟨lt,eq⟩ := rank_valid xs h
  rw [List.getElem?_eq_getElem lt] at eq
  exact ⟨⟨rank xs (bn x) i, by rw [counts]; exact lt⟩, Option.some.inj eq⟩

theorem chain_neighbors (n : Node R pos) :
    neighbors xs (bn n.1) (chainIndex R pos xs bn counts n) =
      (n.2.val == 0, (Bounded.next R pos n).map (chainIndex R pos xs bn counts)) := by
  change (rank xs _ _ == 0, (fiber xs (bn n.1))[rank xs (bn n.1)
    (chainIndex R pos xs bn counts n) + 1]?) = _
  rw [(chainIndex_spec R pos xs bn counts n).2]
  unfold Bounded.next
  split
  · rename_i h
    rw [List.getElem?_eq_getElem (by rw [← counts]; exact h)]
    rfl
  · rename_i h
    rw [List.getElem?_eq_none (by rw [← counts]; omega)]
    rfl

variable (e : Use R ≃ Fin xs.length)
    (labels : ∀ u, xs[(e u).val]? = some (bn (pt R pos u)))

include labels in
theorem chain_counts (hb : Function.Injective bn) (x : Base I V) :
    cnt R pos x = (fiber xs (bn x)).length := by
  classical
  let f : {u : Use R // pt R pos u = x} ≃ {i : ℕ // xs[i]? = some (bn x)} :=
    { toFun := fun u => ⟨(e u.val).val, by rw [labels, u.property]⟩
      invFun := fun i =>
        let k : Fin xs.length := ⟨i.val, (List.getElem?_eq_some_iff.mp i.property).choose⟩
        ⟨e.symm k, by
          have h := labels (e.symm k)
          rw [e.apply_symm_apply] at h
          exact hb (Option.some.inj (h.symm.trans i.property))⟩
      left_inv := fun u => Subtype.ext (e.symm_apply_apply u.val)
      right_inv := fun i => by
        apply Subtype.ext
        simp only [e.apply_symm_apply] }
  exact (Fintype.card_congr (f.trans (fiberNumber xs (bn x)))).trans (Fintype.card_fin _)

include labels in
theorem ordered_nodes (hb : Function.Injective bn) :
    ∃ a : Use R ≃ Node R pos, ∀ u,
      (a u).1 = pt R pos u ∧ chainIndex R pos xs bn counts (a u) = (e u).val := by
  classical
  choose k hk using fun u => chainIndex_covers R pos xs bn counts (pt R pos u) _ (labels u)
  let a : Use R → Node R pos := fun u => ⟨pt R pos u,k u⟩
  have ha (u) : chainIndex R pos xs bn counts (a u) = (e u).val := hk u
  have inj : Function.Injective a := by
    intro u v h
    apply e.injective
    apply Fin.ext
    rw [← ha, ← ha, h]
  have surj : Function.Surjective a := by
    intro n
    have h := (chainIndex_spec R pos xs bn counts n).1
    let j : Fin xs.length := ⟨_, (List.getElem?_eq_some_iff.mp h).choose⟩
    refine ⟨e.symm j, chainIndex_injective R pos xs bn counts hb ?_⟩
    rw [ha, e.apply_symm_apply]
  exact ⟨Equiv.ofBijective a ⟨inj,surj⟩, fun u => ⟨rfl,ha u⟩⟩

def signedTriple (n : Node R pos) (c : Fin 3) (f : Fin 3 → Bool) :
    List (Wit R pos × Bool) :=
  (List.finRange 3).map fun j => (.inr (n,j,c),f j)

def signedCopy (n : Node R pos) (r : Fin 3) : List (Wit R pos × Bool) :=
  (if n.2.val = 0 then [(.inl n.1,false)] else signedTriple R pos n 0 (fun _ => false)) ++
  ((Bounded.next R pos n).toList.flatMap fun m => signedTriple R pos m 0 (fun j => r != j)) ++
  signedTriple R pos n 1 (fun j => r != j) ++ signedTriple R pos n 2 (fun j => r == j)

theorem signedCopy_spec (n : Node R pos) (r : Fin 3) (w : Wit R pos) (b : Bool) :
    (w,b) ∈ signedCopy R pos n r ↔ sgn R pos (.inl (n,r)) w = some b := by
  classical
  rcases w with x | ⟨m,j,c⟩
  · by_cases h : n.2.val = 0 <;> simp [signedCopy, signedTriple, sgn, h, eq_comm]
  have noSelf : m = n → ¬ (m.1 = n.1 ∧ m.2.val = n.2.val + 1) := by
    rintro rfl h
    omega
  have aux : ((Sum.inr (m,j,c) : Wit R pos),b) ∈
      ((Bounded.next R pos n).toList.flatMap fun q =>
        signedTriple R pos q 0 (fun l => r != l)) ↔
      (m.1 = n.1 ∧ m.2.val = n.2.val+1) ∧ 0 = c ∧ (r != j) = b := by
    rw [Bounded.next_iff]
    cases Bounded.next R pos n <;> simp [signedTriple]
    tauto
  simp only [signedCopy,List.mem_append,aux]
  have e : (r != j) = decide (r ≠ j) := by by_cases h : r = j <;> simp [h]
  have f : (r == j) = decide (r = j) := by by_cases h : r = j <;> simp [h]
  fin_cases c <;> by_cases h : n.2.val = 0 <;>
    simp [signedTriple, sgn, h, e, f]
  all_goals (try split_ifs) <;> grind

def chainWitness (B : ℕ) : Wit R pos → ℕ
  | .inl x => bn x
  | .inr (n,j,c) => corner B (chainIndex R pos xs bn counts n) c.val j.val

theorem copyRows_encoding (B : ℕ) (n : Node R pos) :
    (List.finRange 3).map (fun r =>
      (signedCopy R pos n r).map (Prod.map (chainWitness R pos xs bn counts B) id)) =
      copyRows B xs (bn n.1) (chainIndex R pos xs bn counts n) := by
  rw [copyRows, chain_neighbors]
  unfold copyRowsFrom signedCopy
  cases Bounded.next R pos n <;> by_cases h : n.2.val = 0 <;>
    simp only [h, beq_iff_eq, if_true, if_false, Option.map_none, Option.map_some,
      Option.toList_none, Option.toList_some, List.flatMap_nil, List.flatMap_cons,
      List.map_append, List.append_nil] <;> rfl

end MRCN.Incidence.Compute
