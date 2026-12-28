import MRCN.WiringShared

/-! Exact visit count of the two lookups and the rank walk for every use.
The final successor lookup fails and includes one visit to the empty list. -/
set_option autoImplicit false
namespace MRCN.Incidence.Compute
open Arrangement.Serial

private theorem lookup_cost (xs : List ℕ) (i : ℕ) (hi : i ≤ xs.length) :
    (getC xs i).2 = i + 1 := by
  rw [← getShared_eq, getShared_spec, min_eq_left hi]

private theorem candidates_cost (xs : List ℕ) (x : ℕ) (cs : List ℕ)
    (h : ∀ i ∈ cs, i < xs.length) :
    (fiberScan xs x cs).2 = (cs.map fun i => i+3).sum := by
  induction cs with
  | nil => rfl
  | cons i cs ih =>
    have a := lookup_cost xs i (h i List.mem_cons_self).le
    have b := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
    simp only [fiberScan, a, b, List.map_cons, List.sum_cons]

def passCharge (u : ℕ) := u*(u+1)/2 + 2*u

theorem passCharge_eq (u : ℕ) :
    ((List.range u).map fun i => i+3).sum = passCharge u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [passCharge, List.map_singleton, List.sum_singleton]
    rw [show (u+1)*(u+1+1) = u*(u+1) + 2*(u+1) by ring]
    omega

private theorem rank_cost (i : ℕ) (ids : List ℕ) (h : i ∈ ids) :
    (rankScan i ids).2 = ids.idxOf i + 1 := by
  induction ids with
  | nil => simp at h
  | cons j ids ih =>
    by_cases e : j = i
    · subst j
      simp [rankScan]
    · have t := ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))
      simp [rankScan, e, t]

theorem neighbor_charge (xs : List ℕ) {x i : ℕ} (h : xs[i]? = some x) :
    (neighborsWithCost xs x i).2 = passCharge xs.length + (2*rank xs x i + 4) := by
  have a : (fiberScan xs x (List.range xs.length)).1 = fiber xs x := fiberScan_spec _ _ _
  have b := candidates_cost xs x (List.range xs.length) (fun _ => List.mem_range.mp)
  have c := rank_cost i (fiber xs x) ((mem_fiber xs x i).mpr h)
  have d := lookup_cost (fiber xs x) (rank xs x i + 1) (rank_valid xs h).1
  unfold rank at d ⊢
  simp only [neighborsWithCost, a, b, passCharge_eq, (rankScan_spec _ _).1, c, d]
  omega

private theorem rank_sum (u : ℕ) :
    ((List.range u).map fun j => 2*j+4).sum = u*(u+3) := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_singleton, List.sum_singleton]
    ring

theorem fiber_charge (xs : List ℕ) (x : ℕ) :
    let f := (fiber xs x).length
    ((fiber xs x).map fun i => 2*rank xs x i+4).sum = f*(f+3) := by
  have e : (fiber xs x).map (rank xs x) = List.range (fiber xs x).length := by
    apply List.ext_getElem
    · simp
    · intro j hj hl
      simp only [List.length_map] at hj
      rw [List.getElem_map, List.getElem_range]
      exact select_rank xs x ⟨j,hj⟩
  have t := rank_sum (fiber xs x).length
  rw [← e, List.map_map] at t
  exact t

private def atCost (xs : List ℕ) (i : ℕ) :=
  (neighborsWithCost xs (xs[i]?.getD 0) i).2

private def extra (xs cs : List ℕ) (x : ℕ) :=
  ((cs.filter fun i => xs[i]? == some x).map fun i => 2*rank xs x i+4).sum

private theorem split_charge (xs cs : List ℕ) (h : ∀ i ∈ cs, i < xs.length) :
    (cs.map (atCost xs)).sum = cs.length * passCharge xs.length +
      ∑ x ∈ xs.toFinset, extra xs cs x := by
  induction cs with
  | nil => simp [extra]
  | cons i cs ih =>
    have hi := h i List.mem_cons_self
    have mem : xs[i] ∈ xs.toFinset := List.mem_toFinset.mpr (List.getElem_mem hi)
    have hit : xs[i]? = some xs[i] := List.getElem?_eq_getElem hi
    have part (x : ℕ) : extra xs (i :: cs) x =
        (if xs[i] = x then 2*rank xs xs[i] i+4 else 0) + extra xs cs x := by
      by_cases e : xs[i] = x
      · subst x
        simp [extra, hit]
      · simp [extra, hit, e]
    have cost : atCost xs i = passCharge xs.length + (2*rank xs xs[i] i+4) := by
      unfold atCost
      rw [hit]
      exact neighbor_charge xs hit
    simp only [List.map_cons, List.sum_cons, cost, List.length_cons, Nat.succ_mul,
      ih (fun j hj => h j (List.mem_cons_of_mem i hj)), part, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq, if_pos mem]
    omega

/-- Exact scan component, with one triangular pass per use and an additional
f(f+3) for each distinct base label used f times. -/
theorem scanSteps_exact (D : Input) :
    let xs := uses D
    scanSteps D = xs.length * passCharge xs.length +
      ∑ x ∈ xs.toFinset, (fiber xs x).length * ((fiber xs x).length + 3) := by
  let xs := uses D
  have mapped : (xs.zipIdx.map fun (x,i) => (neighborsWithCost xs x i).2) =
      (List.range xs.length).map (atCost xs) := by
    rw [List.range_eq_range', ← List.zipIdx_map_snd, List.map_map]
    apply List.map_congr_left
    rintro ⟨x,i⟩ h
    have e := List.mk_mem_zipIdx_iff_getElem?.mp h
    simp only [Function.comp_apply, atCost, e, Option.getD_some]
  change (xs.zipIdx.map _).sum = xs.length * passCharge xs.length + _
  rw [mapped, split_charge xs _ (fun _ => List.mem_range.mp), List.length_range]
  apply congrArg (xs.length * passCharge xs.length + ·)
  apply Finset.sum_congr rfl
  intro x _
  exact fiber_charge xs x

end MRCN.Incidence.Compute
