import MRCN.SatCheck
import MRCN.BandDegrees
import MRCN.Reduction
import Mathlib.Algebra.BigOperators.Fin

/-! # From three-literal clauses to exact cut thresholds on cubic graphs

Each clause gives 64 vertices and 96 edges. There are two copies of one
32-vertex gadget, and every vertex of degree two is joined to its twin. All
edges can be cut except one in each of four triangles. The resulting simple
cubic graph has a cut of size 92m exactly when the m clauses are satisfiable.
If each variable has at most b occurrences, then a cut that misses 92m by D
gives an assignment that violates at most 3bD clauses. So one deterministic
construction yields the exact problem and the gap problem.

In one copy, slots 4l+i are a line for the variable of literal l and slots
12+4l+i a line for its reference value. A variable is true when its line
agrees with its reference line. Slots 24, 25, 26 carry the negated literals,
27 and 28 a splitting variable, and 29 the reference value of the clause. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Split.Sat
open Finset

/-! ## The gadget -/

def slot (t : ℕ) : Fin 64 := Fin.ofNat 64 t
def inner (s : Fin 3 → Bool) (e : Fin 84) : ℕ × ℕ := (pairs s).getD e (0, 0)
abbrev Slot := Fin 84 ⊕ (Fin 3 × Fin 4)

theorem signs (s : Fin 3 → Bool) : s = sg (s 0) (s 1) (s 2) := by
  ext l; fin_cases l <;> rfl

theorem len (s : Fin 3 → Bool) : (pairs s).length = 84 := by rw [signs s]; exact pairs_length _ _ _

theorem inner_eq (s : Fin 3 → Bool) (e : Fin 84) : inner s e = (pairs s)[e.val]'(by rw [len]; exact e.isLt) := by
  unfold inner
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [len]; exact e.isLt)]; rfl

theorem inner_mem (s : Fin 3 → Bool) (e : Fin 84) : inner s e ∈ pairs s := by
  rw [inner_eq]; exact List.getElem_mem _

theorem small {s : Fin 3 → Bool} {p : ℕ × ℕ} (h : p ∈ pairs s) : p.1 < 64 ∧ p.2 < 64 := by
  have := pairs_small (s 0) (s 1) (s 2)
  rw [← signs, List.all_eq_true] at this
  simpa using this p h

theorem out_lt : ∀ l k, outN l k < 64 := by decide
theorem into_lt : ∀ l k, intoN l k < 64 := by decide
theorem slot_val {t : ℕ} (h : t < 64) : (slot t).val = t := Nat.mod_eq_of_lt h
theorem slot_inj {t u : ℕ} (ht : t < 64) (hu : u < 64) (h : slot t = slot u) : t = u := by
  rw [← slot_val ht, h, slot_val hu]

/-- No two edges of the gadget and its possible jumps have the same ends. -/
theorem nodup (s : Fin 3 → Bool) : (codes s).Nodup := by
  rw [signs s]; exact (scan_spec _ _ (codes_scan _ _ _)).1

theorem jump_mem : ∀ l k h i, (outN l k, intoN h i) ∈ jumps := by decide

theorem num_inj {p q : ℕ × ℕ} (hp : p.2 < 64) (hq : q.2 < 64) (h : num p = num q) : p = q := by
  unfold num at h
  exact Prod.ext (by omega) (by omega)

theorem no_swap (s : Fin 3 → Bool) {p q : ℕ × ℕ} (hp : p ∈ pairs s ++ jumps) (hq : q ∈ pairs s ++ jumps) : p ≠ q.swap := by
  rintro rfl
  exact (List.nodup_append.mp (nodup s)).2.2 _ (List.mem_map_of_mem hp) _ (List.mem_map_of_mem hq) rfl

theorem no_jump (s : Fin 3 → Bool) {p q : ℕ × ℕ} (hp : p ∈ pairs s) (hq : q ∈ jumps) : p ≠ q := by
  rintro rfl
  have h := (List.nodup_append.mp (nodup s)).1
  rw [List.map_append] at h
  exact (List.nodup_append.mp h).2.2 _ (List.mem_map_of_mem hp) _ (List.mem_map_of_mem hq) rfl

theorem inner_inj (s : Fin 3 → Bool) {e f : Fin 84} (h : inner s e = inner s f) : e = f := by
  have n := (List.nodup_append.mp (nodup s)).1
  rw [List.map_append] at n
  have n := List.Nodup.of_map _ (List.nodup_append.mp n).1
  rw [inner_eq, inner_eq] at h
  exact Fin.ext ((List.Nodup.getElem_inj_iff n).mp h)

theorem out_inj : ∀ l k h i, outN l k = outN h i → l = h ∧ k = i := by decide

/-- Clauses with signs and variables, and a cyclic order of the occurrences of
each variable. -/
structure Formula (m : ℕ) where
  sign : Fin m → Fin 3 → Bool
  var : Fin m × Fin 3 → ℕ
  next : Equiv.Perm (Fin m × Fin 3)
  keep : ∀ o, var (next o) = var o
  reach : ∀ o p, var o = var p → ∃ k : ℕ, next^[k] o = p

namespace Formula
variable {m : ℕ} (F : Formula m)

def graph : Fin m × Slot → Pair (Fin m × Fin 64)
  | (j, .inl e) => ((j, slot (inner (F.sign j) e).1), (j, slot (inner (F.sign j) e).2))
  | (j, .inr p) => ((j, slot (outN p.1 p.2)), ((F.next (j, p.1)).1, slot (intoN (F.next (j, p.1)).2 p.2)))

def Holds (α : ℕ → Bool) (j : Fin m) : Prop := ∃ l, α (F.var (j, l)) ≠ F.sign j l

/-! ## The graph is simple and cubic -/

theorem simple : Graph.Simple F.graph := by
  have sm (j : Fin m) (e : Fin 84) := small (inner_mem (F.sign j) e)
  have L (j : Fin m) (e : Fin 84) : inner (F.sign j) e ∈ pairs (F.sign j) ++ jumps := List.mem_append_left _ (inner_mem _ e)
  have R (s : Fin 3 → Bool) (l k h i) : (outN l k, intoN h i) ∈ pairs s ++ jumps := List.mem_append_right _ (jump_mem l k h i)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨j, e | p⟩ h
    · simp only [graph, Prod.mk.injEq, true_and] at h
      exact no_swap _ (L j e) (L j e) (Prod.ext (slot_inj (sm j e).1 (sm j e).2 h) (slot_inj (sm j e).1 (sm j e).2 h).symm)
    · simp only [graph, Prod.mk.injEq] at h
      have h := slot_inj (out_lt _ _) (into_lt _ _) h.2
      exact no_swap (F.sign j) (R _ p.1 p.2 (F.next (j, p.1)).2 p.2) (R _ p.1 p.2 (F.next (j, p.1)).2 p.2)
        (Prod.ext h h.symm)
  · rintro ⟨j, e | p⟩ ⟨j', f | q⟩ h <;> simp only [graph, Prod.mk.injEq] at h
    · obtain ⟨⟨rfl, a⟩, -, b⟩ := h
      rw [inner_inj _ (Prod.ext (slot_inj (sm j e).1 (sm j f).1 a) (slot_inj (sm j e).2 (sm j f).2 b))]
    · exact absurd (Prod.ext (slot_inj (sm j e).1 (out_lt _ _) h.1.2) (slot_inj (sm j e).2 (into_lt _ _) h.2.2))
        (no_jump _ (inner_mem _ e) (jump_mem _ _ _ _))
    · exact absurd (Prod.ext (slot_inj (sm j' f).1 (out_lt _ _) h.1.2.symm) (slot_inj (sm j' f).2 (into_lt _ _) h.2.2.symm))
        (no_jump _ (inner_mem _ f) (jump_mem _ _ _ _))
    · obtain ⟨a, b⟩ := out_inj _ _ _ _ (slot_inj (out_lt _ _) (out_lt _ _) h.1.2)
      rw [h.1.1, Prod.ext a b]
  · rintro ⟨j, e | p⟩ ⟨j', f | q⟩ h <;> simp only [graph, Prod.swap, Prod.mk.injEq] at h
    · obtain ⟨⟨rfl, a⟩, -, b⟩ := h
      exact no_swap _ (L j e) (L j f) (Prod.ext (slot_inj (sm j e).1 (sm j f).2 a) (slot_inj (sm j e).2 (sm j f).1 b))
    · exact no_swap _ (L j e) (R _ _ _ _ _) (Prod.ext (slot_inj (sm j e).1 (into_lt _ _) h.1.2) (slot_inj (sm j e).2 (out_lt _ _) h.2.2))
    · exact no_swap _ (R (F.sign j') _ _ _ _) (L j' f) (Prod.ext (slot_inj (out_lt _ _) (sm j' f).2 h.1.2) (slot_inj (into_lt _ _) (sm j' f).1 h.2.2))
    · exact no_swap (F.sign j) (R _ _ _ _ _) (R _ _ _ _ _) (Prod.ext (slot_inj (out_lt _ _) (into_lt _ _) h.1.2)
        (slot_inj (into_lt _ _) (out_lt _ _) h.2.2))

theorem sum_inner (s : Fin 3 → Bool) (f : ℕ × ℕ → ℕ) : ∑ e, f (inner s e) = ((pairs s).map f).sum := by
  have g : ∀ (l : List (ℕ × ℕ)) (n : ℕ) (h : l.length = n), ∑ e : Fin n, f (l.getD e (0, 0)) = (l.map f).sum := by
    rintro l _ rfl
    rw [← Fin.sum_univ_fun_getElem]
    refine sum_congr rfl fun e _ => ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem e.isLt]; rfl
  exact g _ _ (len s)

open scoped Classical in
theorem degree_ge (x : Fin m × Fin 64) : 3 ≤ degree F.graph x := by
  obtain ⟨j, t⟩ := x
  have h := degrees (F.sign j 0) (F.sign j 1) (F.sign j 2)
  rw [← signs, List.all_eq_true] at h
  have h := h t.val (List.mem_range.mpr t.isLt)
  rw [decide_eq_true_iff, ← sum_inner] at h
  unfold degree
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type]
  rw [sum_add_distrib]
  have one : ∑ e, meets t.val (inner (F.sign j) e) ≤ ∑ i, ∑ e : Fin 84, tick (touches (j, t) (F.graph (i, .inl e))) := by
    refine le_trans (sum_le_sum fun e _ => ?_)
      (single_le_sum (f := fun i => ∑ e : Fin 84, tick (touches (j, t) (F.graph (i, .inl e)))) (fun _ _ => Nat.zero_le _) (mem_univ j))
    have sm := small (inner_mem (F.sign j) e)
    unfold meets
    by_cases a : (inner (F.sign j) e).1 = t.val
    · rw [yes (show touches (j, t) (F.graph (j, .inl e)) from .inl (Prod.ext rfl (Fin.ext ((slot_val sm.1).trans a))))]
      simp [a]
    · by_cases b : (inner (F.sign j) e).2 = t.val
      · rw [yes (show touches (j, t) (F.graph (j, .inl e)) from .inr (Prod.ext rfl (Fin.ext ((slot_val sm.2).trans b))))]
        simp [b]
      · rw [beq_eq_false_iff_ne.mpr a, beq_eq_false_iff_ne.mpr b]; exact Nat.zero_le _
  have two : (bif jumpAt t.val then 1 else 0) ≤ ∑ i, ∑ p : Fin 3 × Fin 4, tick (touches (j, t) (F.graph (i, .inr p))) := by
    by_cases c : jumpAt t.val = true
    · obtain ⟨i, p, ti⟩ : ∃ i p, touches (j, t) (F.graph (i, .inr p)) := by
        unfold jumpAt at c
        simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.or_eq_true, beq_iff_eq] at c
        obtain ⟨l, k, c | c⟩ := c
        · exact ⟨j, (l, k), .inl (Prod.ext rfl (Fin.ext ((slot_val (out_lt _ _)).trans c)))⟩
        · refine ⟨(F.next.symm (j, l)).1, ((F.next.symm (j, l)).2, k), .inr ?_⟩
          simp only [graph, Prod.mk.eta, Equiv.apply_symm_apply]
          exact Prod.ext rfl (Fin.ext ((slot_val (into_lt _ _)).trans c))
      rw [c, cond_true, ← yes ti]
      exact (single_le_sum (f := fun p => tick (touches (j, t) (F.graph (i, .inr p)))) (fun _ _ => Nat.zero_le _) (mem_univ p)).trans
        (single_le_sum (f := fun i => ∑ p : Fin 3 × Fin 4, tick (touches (j, t) (F.graph (i, .inr p)))) (fun _ _ => Nat.zero_le _) (mem_univ i))
    · rw [Bool.not_eq_true] at c
      rw [c]; exact Nat.zero_le _
  omega

theorem edges_card : Fintype.card (Fin m × Slot) = 96*m := by
  simp [Fintype.card_prod, Fintype.card_sum]; ring

theorem cubic (x : Fin m × Fin 64) : degree F.graph x = 3 := by
  have total : ∑ x, degree F.graph x = 2 * Fintype.card (Fin m × Slot) := by
    unfold degree
    rw [sum_comm]
    have each (i : Fin m × Slot) : ∑ x, tick (touches x (F.graph i)) = 2 := by
      classical
      have ne := F.simple.1 i
      have e (x) : tick (touches x (F.graph i)) = tick (x = (F.graph i).1) + tick (x = (F.graph i).2) := by
        unfold touches tick
        by_cases a : x = (F.graph i).1 <;> by_cases b : x = (F.graph i).2
        · exact absurd (a.symm.trans b) ne
        · rw [if_pos (.inl a.symm), if_pos a, if_neg b]
        · rw [if_pos (.inr b.symm), if_neg a, if_pos b]
        · rw [if_neg (by rintro (h | h); exacts [a h.symm, b h.symm]), if_neg a, if_neg b]
      have point (y : Fin m × Fin 64) : ∑ x, tick (x = y) = 1 := by
        rw [Fintype.sum_eq_single y fun x h => no h]; exact yes rfl
      simp only [e, sum_add_distrib, point]
    simp [each, Nat.mul_comm]
  have s : ∑ _x : Fin m × Fin 64, 3 = ∑ x, degree F.graph x := by
    rw [total, edges_card]; simp; ring
  exact ((sum_eq_sum_iff_of_le fun x _ => F.degree_ge x).mp s x (mem_univ _)).symm

/-! ## Satisfiable clauses give a full cut -/

def threeCut (u : Fin 3 → Bool) : ℕ := ∑ i, tick (u i ≠ u (i+1))

theorem threeCut_eq (u : Fin 3 → Bool) :
    threeCut u = tick (u 0 ≠ u 1) + tick (u 1 ≠ u 2) + tick (u 2 ≠ u 0) := Fin.sum_univ_three _

theorem threeCut_le (u : Fin 3 → Bool) : threeCut u ≤ 2 := by
  rw [threeCut_eq]; unfold tick
  cases u 0 <;> cases u 1 <;> cases u 2 <;> simp

theorem threeCut_flat (u : Fin 3 → Bool) (h : threeCut u = 2) : ¬(u 0 = u 1 ∧ u 1 = u 2) := by
  rintro ⟨a, b⟩
  rw [threeCut_eq, no (not_not.mpr a), no (not_not.mpr b), no (not_not.mpr (a.trans b).symm)] at h
  exact absurd h (by decide)

theorem threeCut_two (u : Fin 3 → Bool) (h : ¬(u 0 = u 1 ∧ u 1 = u 2)) : threeCut u = 2 := by
  rw [threeCut_eq]; unfold tick
  revert h
  cases u 0 <;> cases u 1 <;> cases u 2 <;> simp

theorem color_jump (x s y r : Fin 3 → Bool) (l h : Fin 3) (k : Fin 4) (e : y h = x l) :
    color x s (outN l k) ≠ color y r (intoN h k) := by
  fin_cases l <;> fin_cases h <;> fin_cases k <;> simp [color, outN, intoN, shift] at e ⊢ <;> simp [e]

/-- The cut of one clause: single edges, triangles, and jumps. -/
def part (u : Fin m × Fin 64 → Bool) (j : Fin m) : ℕ :=
  (∑ e : Fin 72, tick (u (j, slot (inner (F.sign j) (e.castAdd 12)).1) ≠ u (j, slot (inner (F.sign j) (e.castAdd 12)).2))) +
  (∑ k, threeCut fun i => u (j, slot (corner k i))) +
    ∑ p : Fin 3 × Fin 4, tick (u (j, slot (outN p.1 p.2)) ≠ u ((F.next (j, p.1)).1, slot (intoN (F.next (j, p.1)).2 p.2)))

theorem inner_corner (s : Fin 3 → Bool) (k : Fin 4) (i : Fin 3) :
    inner s ((finProdFinEquiv (k, i)).natAdd 72) = (corner k i, corner k (i+1)) := by
  have h := corners (s 0) (s 1) (s 2) k i
  rw [← signs] at h
  rw [← h]; unfold inner
  congr 1
  simp [finProdFinEquiv, Nat.add_comm]

theorem sum_split (f : Fin 84 → ℕ) : ∑ e, f e =
    ∑ e : Fin 72, f (e.castAdd 12) + ∑ k : Fin 4, ∑ i : Fin 3, f ((finProdFinEquiv (k, i)).natAdd 72) := by
  rw [← Fintype.sum_prod_type (f := fun p : Fin 4 × Fin 3 => f ((finProdFinEquiv p).natAdd 72)),
    show ∑ p : Fin 4 × Fin 3, f ((finProdFinEquiv p).natAdd 72) = ∑ i : Fin 12, f (i.natAdd 72) from
      Equiv.sum_comp (finProdFinEquiv (m := 4) (n := 3)) (fun i : Fin (4*3) => f (Fin.natAdd 72 i))]
  exact Fin.sum_univ_add (a := 72) (b := 12) f

theorem cut_parts (u : Fin m × Fin 64 → Bool) : cut F.graph u = ∑ j, F.part u j := by
  unfold cut
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_sum_type]
  unfold part
  refine congrArg₂ (· + ·) ((sum_split fun e => tick (u (j, slot (inner (F.sign j) e).1) ≠ u (j, slot (inner (F.sign j) e).2))).trans ?_) rfl
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_)
  rw [inner_corner]

theorem part_le (u : Fin m × Fin 64 → Bool) (j : Fin m) : F.part u j ≤ 92 := by
  have a : ∑ e : Fin 72, tick (u (j, slot (inner (F.sign j) (e.castAdd 12)).1) ≠ u (j, slot (inner (F.sign j) (e.castAdd 12)).2)) ≤ 72 :=
    (sum_le_sum fun e _ => unit _).trans (by simp)
  have b : ∑ k, threeCut (fun i => u (j, slot (corner k i))) ≤ 8 :=
    (sum_le_sum fun k _ => threeCut_le _).trans (by simp)
  have c : ∑ p : Fin 3 × Fin 4, tick (u (j, slot (outN p.1 p.2)) ≠ u ((F.next (j, p.1)).1, slot (intoN (F.next (j, p.1)).2 p.2))) ≤ 12 :=
    (sum_le_sum fun e _ => unit _).trans (by simp)
  unfold part; omega

theorem full_cut (α : ℕ → Bool) (h : ∀ j, F.Holds α j) : 92*m ≤ mc F.graph := by
  let x : Fin m → Fin 3 → Bool := fun j l => α (F.var (j, l))
  let u : Fin m × Fin 64 → Bool := fun p => color (x p.1) (F.sign p.1) p.2.val
  refine le_trans ?_ (le_mc F.graph u)
  rw [cut_parts]
  have at_slot (j : Fin m) {t : ℕ} (ht : t < 64) : u (j, slot t) = color (x j) (F.sign j) t := by
    show color _ _ (slot t).val = _
    rw [slot_val ht]
  have each (j : Fin m) : F.part u j = 92 := by
    have a (e : Fin 72) : u (j, slot (inner (F.sign j) (e.castAdd 12)).1) ≠ u (j, slot (inner (F.sign j) (e.castAdd 12)).2) := by
      have sm := small (inner_mem (F.sign j) (e.castAdd 12))
      rw [at_slot j sm.1, at_slot j sm.2]
      have c := color_pairs (x j 0) (x j 1) (x j 2) (F.sign j 0) (F.sign j 1) (F.sign j 2)
      rw [← signs, ← signs, List.all_eq_true] at c
      have mem : inner (F.sign j) (e.castAdd 12) ∈ (pairs (F.sign j)).take 72 := by
        rw [inner_eq, List.mem_take_iff_getElem]
        exact ⟨e.val, by rw [len]; exact lt_min e.isLt (e.isLt.trans (by decide)), rfl⟩
      simpa using c _ mem
    have b (k) : threeCut (fun i => u (j, slot (corner k i))) = 2 := by
      refine threeCut_two _ ?_
      have lt : ∀ k i, corner k i < 64 := by decide
      rw [at_slot j (lt _ _), at_slot j (lt _ _), at_slot j (lt _ _), signs (x j), signs (F.sign j)]
      refine Sat.color_corner _ _ _ _ _ _ ?_ k
      obtain ⟨l, hl⟩ := h j
      fin_cases l
      · exact .inl hl
      · exact .inr (.inl hl)
      · exact .inr (.inr hl)
    have c (p : Fin 3 × Fin 4) : u (j, slot (outN p.1 p.2)) ≠ u ((F.next (j, p.1)).1, slot (intoN (F.next (j, p.1)).2 p.2)) := by
      rw [at_slot _ (out_lt _ _), at_slot _ (into_lt _ _)]
      exact color_jump _ _ _ _ _ _ _ (congrArg α (F.keep (j, p.1)))
    unfold part
    simp only [yes (a _), b, yes (c _)]
    simp
  simp [each, Nat.mul_comm]

/-! ## Large cuts give assignments -/

variable {F}
theorem part_full {u : Fin m × Fin 64 → Bool} {j : Fin m} (h : F.part u j = 92) :
    (∀ e < 72, u (j, slot ((pairs (F.sign j)).getD e (0, 0)).1) ≠ u (j, slot ((pairs (F.sign j)).getD e (0, 0)).2)) ∧
    (∀ k, ¬(u (j, slot (corner k 0)) = u (j, slot (corner k 1)) ∧ u (j, slot (corner k 1)) = u (j, slot (corner k 2)))) ∧
    ∀ l k, u (j, slot (outN l k)) ≠ u ((F.next (j, l)).1, slot (intoN (F.next (j, l)).2 k)) := by
  have a : ∑ e : Fin 72, tick (u (j, slot (inner (F.sign j) (e.castAdd 12)).1) ≠ u (j, slot (inner (F.sign j) (e.castAdd 12)).2)) ≤ ∑ _e : Fin 72, 1 :=
    sum_le_sum fun e _ => unit _
  have b : ∑ k, threeCut (fun i => u (j, slot (corner k i))) ≤ ∑ _k : Fin 4, 2 :=
    sum_le_sum fun k _ => threeCut_le _
  have c : ∑ p : Fin 3 × Fin 4, tick (u (j, slot (outN p.1 p.2)) ≠ u ((F.next (j, p.1)).1, slot (intoN (F.next (j, p.1)).2 p.2))) ≤
      ∑ _p : Fin 3 × Fin 4, 1 := sum_le_sum fun e _ => unit _
  have a' : ∑ _e : Fin 72, 1 = 72 := by simp
  have b' : ∑ _k : Fin 4, 2 = 8 := by simp
  have c' : ∑ _p : Fin 3 × Fin 4, 1 = 12 := by simp
  unfold part at h
  have pos {p : Prop} (e : tick p = 1) : p := by by_contra q; rw [no q] at e; omega
  refine ⟨fun e he => pos ?_, fun k => threeCut_flat (fun i => u (j, slot (corner k i))) ?_, fun l k => pos ?_⟩
  · exact (sum_eq_sum_iff_of_le fun e _ => unit _).mp (le_antisymm a (by omega)) (⟨e, he⟩ : Fin 72) (mem_univ _)
  · exact (sum_eq_sum_iff_of_le fun k _ => threeCut_le _).mp (le_antisymm b (by omega)) k (mem_univ _)
  · exact (sum_eq_sum_iff_of_le fun e _ => unit _).mp (le_antisymm c (by omega)) (l, k) (mem_univ _)

/-- A line keeps its value along a full clause and into the next occurrence. -/
theorem line_step {u : Fin m × Fin 64 → Bool} {j : Fin m} (h : F.part u j = 92) (l : Fin 3) (k : Fin 4) :
    u ((F.next (j, l)).1, slot (intoN (F.next (j, l)).2 k)) = u (j, slot (intoN l k)) := by
  obtain ⟨w, -, t⟩ := part_full h
  have t := t l k
  have H := line_places (F.sign j 0) (F.sign j 1) (F.sign j 2) l k
  rw [← signs] at H
  obtain ⟨h1, h2, h3⟩ := H
  have lt : 27*(k.val/2) + 7*l.val + 3*(k.val%2) + 2 < 72 := by omega
  have w1 := w (27*(k.val/2) + 7*l.val + 3*(k.val%2)) (by omega)
  have w2 := w (27*(k.val/2) + 7*l.val + 3*(k.val%2) + 1) (by omega)
  have w3 := w (27*(k.val/2) + 7*l.val + 3*(k.val%2) + 2) lt
  rw [h1] at w1; rw [h2] at w2; rw [h3] at w3
  dsimp only at w1 w2 w3
  revert t w1 w2 w3
  generalize u (j, slot (intoN l k)) = a
  generalize u (j, slot (intoN l k + 1)) = b
  generalize u (j, slot (intoN l k + 2)) = c
  generalize u (j, slot (outN l k)) = d
  generalize u ((F.next (j, l)).1, slot (intoN (F.next (j, l)).2 k)) = e
  revert a b c d e; decide

/-- A full clause has a literal whose line and reference line are related as
its sign requires. -/
theorem clause_step {u : Fin m × Fin 64 → Bool} {j : Fin m} (h : F.part u j = 92) :
    ∃ l, (u (j, slot (intoN l 0)) == u (j, slot (intoN l 1))) ≠ F.sign j l := by
  obtain ⟨w, t, -⟩ := part_full h
  have line (l : Fin 3) (k : Fin 4) : u (j, slot (intoN l k)) ≠ u (j, slot (intoN l k + 1)) := by
    have H := (line_places (F.sign j 0) (F.sign j 1) (F.sign j 2) l k).1
    rw [← signs] at H
    have r := w (27*(k.val/2) + 7*l.val + 3*(k.val%2)) (by omega)
    rwa [H] at r
  have S (l : Fin 3) : u (j, slot (24+l.val)) ≠ u (j, slot (4*l.val + bit (F.sign j l))) := by
    have H := literal_places (F.sign j 0) (F.sign j 1) (F.sign j 2) l
    rw [← signs] at H
    have r := w (7*l.val+6) (by omega)
    rwa [H] at r
  have fx (i : Fin 6) : u (j, slot ([(27, 28), (29, 30), (30, 31), (30, 12), (31, 17), (31, 21)].getD i.val (0, 0)).1) ≠
      u (j, slot ([(27, 28), (29, 30), (30, 31), (30, 12), (31, 17), (31, 21)].getD i.val (0, 0)).2) := by
    have H := fixed_places (F.sign j 0) (F.sign j 1) (F.sign j 2) i
    rw [← signs] at H
    have r := w (21+i.val) (by omega)
    rwa [H] at r
  have flat : ∀ s a g x y : Bool, a ≠ (if s then y else x) → x ≠ y → (x == g) = s → a = g := by decide
  have lit (l : Fin 3) (n : (u (j, slot (intoN l 0)) == u (j, slot (intoN l 1))) = F.sign j l) :
      u (j, slot (24+l.val)) = u (j, slot (intoN l 1)) := by
    refine flat (F.sign j l) _ _ _ (u (j, slot (intoN l 0 + 1))) ?_ (line l 0) n
    have r := S l
    have zero : intoN l 0 = 4*l.val := by simp [intoN, shift]
    rw [zero]
    cases h : F.sign j l <;> simpa [bit, h] using r
  by_contra! n
  have a0 : u (j, slot 24) = u (j, slot 12) := lit 0 (n 0)
  have a1 : u (j, slot 25) = u (j, slot 16) := lit 1 (n 1)
  have a2 : u (j, slot 26) = u (j, slot 20) := lit 2 (n 2)
  have e8 : u (j, slot 27) ≠ u (j, slot 28) := fx 0
  have e1 : u (j, slot 29) ≠ u (j, slot 30) := fx 1
  have e2 : u (j, slot 30) ≠ u (j, slot 31) := fx 2
  have e3 : u (j, slot 30) ≠ u (j, slot 12) := fx 3
  have e4 : u (j, slot 31) ≠ u (j, slot 17) := fx 4
  have e5 : u (j, slot 31) ≠ u (j, slot 21) := fx 5
  have e6 : u (j, slot 16) ≠ u (j, slot 17) := line 1 1
  have e7 : u (j, slot 20) ≠ u (j, slot 21) := line 2 1
  have t0 : ¬(u (j, slot 24) = u (j, slot 25) ∧ u (j, slot 25) = u (j, slot 27)) := t 0
  have t1 : ¬(u (j, slot 28) = u (j, slot 26) ∧ u (j, slot 26) = u (j, slot 29)) := t 1
  have near : ∀ f h p : Bool, f ≠ h → h ≠ p → p = f := by decide
  have far : ∀ f h i p q : Bool, f ≠ h → h ≠ i → i ≠ q → p ≠ q → p = f := by decide
  have g0 := near _ _ _ e1 e3
  have g1 := far _ _ _ _ _ e1 e2 e4 e6
  have g2 := far _ _ _ _ _ e1 e2 e5 e7
  rw [a0, a1, g0, g1] at t0
  rw [a2, g2] at t1
  revert e8 t0 t1
  generalize u (j, slot 27) = a; generalize u (j, slot 28) = b; generalize u (j, slot 29) = c
  revert a b c; decide

/-- Clause j is satisfied when every clause that shares a variable with it is
fully cut. -/
theorem assignment (F : Formula m) (u : Fin m × Fin 64 → Bool) : ∃ α : ℕ → Bool, ∀ j,
    (∀ p : Fin m × Fin 3, (∃ l, F.var p = F.var (j, l)) → F.part u p.1 = 92) → F.Holds α j := by
  classical
  let val : Fin m × Fin 3 → Bool := fun o => u (o.1, slot (intoN o.2 0)) == u (o.1, slot (intoN o.2 1))
  refine ⟨fun v => if h : ∃ o, F.var o = v then val h.choose else false, fun j full => ?_⟩
  have same (o p : Fin m × Fin 3) (e : F.var o = F.var p) (full : ∀ q, F.var q = F.var o → F.part u q.1 = 92) :
      val p = val o := by
    obtain ⟨k, rfl⟩ := F.reach o p e
    clear e
    have both (k : ℕ) : F.var (F.next^[k] o) = F.var o ∧ val (F.next^[k] o) = val o := by
      induction k with
      | zero => exact ⟨rfl, rfl⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        have f := full _ ih.1
        refine ⟨(F.keep _).trans ih.1, Eq.trans ?_ ih.2⟩
        exact congrArg₂ (· == ·) (line_step f _ 0) (line_step f _ 1)
    exact (both k).2
  obtain ⟨l, hl⟩ := clause_step (full (j, 0) ⟨0, rfl⟩)
  refine ⟨l, ?_⟩
  have h : ∃ o, F.var o = F.var (j, l) := ⟨_, rfl⟩
  simp only [dif_pos h]
  rw [same (j, l) h.choose h.choose_spec.symm fun q e => full q ⟨l, e⟩]
  exact hl

variable (F)
/-- The exact problem. -/
theorem exact : 92*m ≤ mc F.graph ↔ ∃ α, ∀ j, F.Holds α j := by
  refine ⟨fun h => ?_, fun ⟨α, h⟩ => F.full_cut α h⟩
  obtain ⟨u, e⟩ := best F.graph
  rw [← e, cut_parts] at h
  have s : ∑ j, F.part u j = ∑ _j : Fin m, 92 := by
    refine le_antisymm (sum_le_sum fun j _ => F.part_le u j) ?_
    simpa [Nat.mul_comm] using h
  have full := (sum_eq_sum_iff_of_le fun j _ => F.part_le u j).mp s
  obtain ⟨α, H⟩ := F.assignment u
  exact ⟨α, fun j => H j fun p _ => full p.1 (mem_univ _)⟩

/-- The gap problem. If no variable has more than b occurrences, some
assignment violates at most 3b clauses for each missing cut edge. -/
theorem gap {b : ℕ} (occ : ∀ v, (univ.filter fun o => F.var o = v).card ≤ b) :
    ∃ α : ℕ → Bool, (open scoped Classical in (univ.filter fun j => ¬F.Holds α j).card) + 3*b*mc F.graph ≤ 3*b*(92*m) := by
  classical
  obtain ⟨u, e⟩ := best F.graph
  obtain ⟨α, H⟩ := F.assignment u
  refine ⟨α, ?_⟩
  let near : Fin m → Finset (Fin m) := fun i => univ.biUnion fun l : Fin 3 => (univ.filter fun o => F.var o = F.var (i, l)).image Prod.fst
  have small (i) : (near i).card ≤ 3*b := by
    refine card_biUnion_le.trans ((sum_le_sum fun l _ => card_image_le.trans (occ _)).trans ?_)
    simp
  have cover : (univ.filter fun j => ¬F.Holds α j) ⊆ (univ.filter fun i => F.part u i ≠ 92).biUnion near := by
    intro j hj
    by_contra no
    refine (mem_filter.mp hj).2 (H j fun p ⟨l, hl⟩ => ?_)
    by_contra bad
    refine no (mem_biUnion.mpr ⟨p.1, mem_filter.mpr ⟨mem_univ _, bad⟩, mem_biUnion.mpr ⟨p.2, mem_univ _, ?_⟩⟩)
    exact mem_image.mpr ⟨(j, l), mem_filter.mpr ⟨mem_univ _, hl.symm⟩, rfl⟩
  have count : (univ.filter fun j => ¬F.Holds α j).card ≤ (univ.filter fun i => F.part u i ≠ 92).card * (3*b) :=
    (card_le_card cover).trans (card_biUnion_le_card_mul _ _ _ fun i _ => small i)
  have lose : (univ.filter fun i => F.part u i ≠ 92).card + mc F.graph ≤ 92*m := by
    rw [← e, cut_parts, card_filter, ← sum_add_distrib]
    refine (sum_le_sum (g := fun _ => 92) fun j _ => ?_).trans (by simp [Nat.mul_comm])
    have le := F.part_le u j
    show _ ≤ 92
    by_cases h : F.part u j = 92
    · rw [if_neg (not_not.mpr h)]; omega
    · rw [if_pos h]; omega
  calc _ ≤ (univ.filter fun i => F.part u i ≠ 92).card * (3*b) + 3*b*mc F.graph := Nat.add_le_add_right count _
    _ = 3*b*((univ.filter fun i => F.part u i ≠ 92).card + mc F.graph) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ lose

end Formula
end MRCN.Split.Sat
