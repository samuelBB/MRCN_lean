import MRCN.PlanarList

/-! # Reading the word by arithmetic

Each arc contributes a block of 2r letters. The letter at a given place of a
block is a closed formula in the two ends of the arc. -/
set_option autoImplicit false
namespace MRCN.PlanarOut
open Planar Planar.Red McGarvey

/-- The s-th number different from lo and hi, for lo < hi. -/
def skip (lo hi s : ℕ) : ℕ := if s < lo then s else if s+1 < hi then s+1 else s+2

def rest (u v s : ℕ) : ℕ := if u < v then skip u v s else skip v u s

theorem rest_mono (u v : ℕ) {s t : ℕ} (h : s < t) : rest u v s < rest u v t := by
  unfold rest skip
  split_ifs <;> omega

theorem rest_mem {r u v : ℕ} (hu : u < r) (hv : v < r) (ne : u ≠ v) (x : ℕ) :
    (∃ s < r-2, rest u v s = x) ↔ x < r ∧ x ≠ u ∧ x ≠ v := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    unfold rest skip
    split_ifs <;> omega
  · rintro ⟨h, a, b⟩
    refine ⟨x - (if u < x then 1 else 0) - (if v < x then 1 else 0), ?_, ?_⟩
    · split_ifs <;> omega
    · unfold rest skip
      split_ifs <;> omega

theorem others_eq {r : ℕ} {u v : Fin r} (ne : u ≠ v) :
    (others r u v).map Fin.val = (List.range (r-2)).map (rest u v) := by
  have s1 : ((others r u v).map Fin.val).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact (List.pairwise_lt_finRange r).filter _
  have s2 : ((List.range (r-2)).map (rest u v)).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h => rest_mono _ _ h
  have nd {l : List ℕ} (h : l.Pairwise (· < ·)) : l.Nodup := h.imp fun h => Nat.ne_of_lt h
  refine List.eq_of_perm_of_sorted ((List.perm_ext_iff_of_nodup (nd s1) (nd s2)).mpr fun x => ?_) s1 s2
  have m := rest_mem u.isLt v.isLt (fun e => ne (Fin.ext e)) x
  simp only [List.mem_map, List.mem_range]
  rw [m]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simp only [others, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hy
    exact ⟨y.isLt, fun e => hy.1 (Fin.ext e), fun e => hy.2 (Fin.ext e)⟩
  · rintro ⟨h, a, b⟩
    refine ⟨⟨x, h⟩, ?_, rfl⟩
    simp only [others, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    exact ⟨fun e => a (congrArg Fin.val e), fun e => b (congrArg Fin.val e)⟩

/-- The letter at place t of the block of an arc from u to v. -/
def letterAt (r u v t : ℕ) : ℕ :=
  if t < r then (if t < 1 then u else if t < 2 then v else rest u v (t-2))
  else if t < r + (r-2) then rest u v (r-3-(t-r)) else if t < r + (r-1) then u else v

theorem block_letters {r : ℕ} {u v : Fin r} (ne : u ≠ v) :
    (block1 r u v ++ block2 r u v).map Fin.val = (List.range (2*r)).map (letterAt r u v) := by
  have hr : 2 ≤ r := by
    have := u.isLt
    have := v.isLt
    have : u.val ≠ v.val := fun e => ne (Fin.ext e)
    omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have o := others_eq ne
  simp only [Nat.add_sub_cancel] at o
  simp only [block1, block2, List.map_append, List.map_cons, List.map_nil, List.map_reverse, o]
  apply List.ext_getElem
  · simp; omega
  · intro i h₁ h₂
    simp only [List.length_map, List.length_range] at h₂
    rw [List.getElem_map, List.getElem_range]
    unfold letterAt
    simp only [List.getElem_append, List.length_cons, List.length_map, List.length_range,
      List.length_reverse, Nat.add_sub_cancel]
    by_cases a : i < n+2
    · rw [dif_pos (by omega), if_pos a]
      rcases i with _ | _ | i
      · simp
      · simp
      · simp
    · rw [dif_neg (by omega), if_neg a]
      by_cases b : i < n+2+n
      · rw [dif_pos (by omega), if_pos b, List.getElem_reverse, List.getElem_map, List.getElem_range]
        congr 1
        simp only [List.length_map, List.length_range]
        omega
      · rw [dif_neg (by omega), if_neg b]
        by_cases c : i = n+2+n
        · subst c
          rw [if_pos (by omega)]
          simp
        · have : i = n+2+n+1 := by omega
          subst this
          rw [if_neg (by omega)]
          have last (j : ℕ) (hj : j < 2) (e : j = 1) : [u.val, v.val][j] = v.val := by subst e; rfl
          exact last _ _ (by omega)

/-- Read a concatenation of blocks of equal length with a running index. -/
theorem block_index {α β : Type} (B : α → List ℕ) (m : ℕ) (F : ℕ → ℕ → β) (d : α) (l : List α)
    (h : ∀ a ∈ l, (B a).length = m) (o : ℕ) :
    (List.range (l.length*m)).map (fun i => F (o+i) ((l.flatMap B).getD i 0)) =
      (List.range l.length).flatMap fun c => (List.range m).map fun t => F (o+(c*m+t)) ((B (l.getD c d)).getD t 0) := by
  induction l generalizing o with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun b hb => h b (by simp [hb])) (o+m)
    have key (g : ℕ → List β) : (List.range (l.length+1)).flatMap g =
        g 0 ++ (List.range l.length).flatMap fun c => g (c+1) := by
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    rw [List.length_cons, key, Nat.succ_mul, Nat.add_comm (l.length*m) m, List.range_add, List.map_append,
      List.map_map]
    congr 1
    · refine List.map_congr_left fun i hi => ?_
      have := List.mem_range.mp hi
      simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getD_cons_zero]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
    · have e : ∀ i, ((a :: l).flatMap B).getD (m+i) 0 = (l.flatMap B).getD i 0 := fun i => by
        rw [List.flatMap_cons, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ha,
          Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
      simp only [Function.comp_def, e, ← Nat.add_assoc]
      simp only [← Nat.add_assoc] at hl
      rw [hl]
      refine List.flatMap_congr fun c _ => List.map_congr_left fun t _ => ?_
      rw [List.getD_cons_succ]
      congr 1
      ring

end MRCN.PlanarOut
