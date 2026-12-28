import MRCN.Residual
import MRCN.Obstruction

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
noncomputable section
open Finset
namespace MRCN.Example

abbrev I := Fin 8
abbrev V := Fin 12
abbrev Port := I × Bool × Bool

def used (i : I) : Finset V := match i.val with
  | 0 => {0, 1, 2, 3, 4, 5, 6, 7, 10, 11}
  | 1 => {0, 1, 3, 4, 6, 11}
  | 2 => {0, 1, 3, 4, 7, 8, 9, 10}
  | 3 => {0, 1, 5, 7, 10, 11}
  | 4 => {0, 1, 2, 3, 4, 5, 8, 11}
  | 5 => {0, 1, 4, 5, 9, 10}
  | 6 => {0, 1, 2, 4, 5, 6, 7, 8, 10, 11}
  | _ => {0, 1, 2, 4, 5, 6, 9, 10}

def positive (i : I) : Finset V := match i.val with
  | 0 => {0, 6, 7, 10, 11}
  | 1 => {0, 4, 11}
  | 2 => {0, 3, 8, 9, 10}
  | 3 => {0, 7, 11}
  | 4 => {0, 3, 5}
  | 5 => {0, 4, 10}
  | 6 => {0, 4, 5, 6, 7, 8}
  | _ => {0, 2, 4, 9}

def nbr (i : V) : Finset Port := match i.val with
  | 0 => {(0,true,true), (0,true,false), (1,true,true), (1,true,false), (2,true,true), (2,true,false), (3,true,true), (3,true,false), (4,true,true), (4,true,false), (5,true,true), (5,true,false), (6,true,true), (6,true,false), (7,true,true), (7,true,false)}
  | 1 => {(0,false,true), (0,false,false), (1,false,true), (1,false,false), (2,false,true), (2,false,false), (3,false,true), (3,false,false), (4,false,true), (4,false,false), (5,false,true), (5,false,false), (6,false,true), (6,false,false), (7,false,true), (7,false,false)}
  | 2 => {(0,false,true), (0,false,false), (4,false,true), (4,false,false), (6,false,true), (6,false,false), (7,true,true), (7,true,false)}
  | 3 => {(0,false,true), (0,false,false), (1,false,true), (1,false,false), (2,true,true), (2,true,false), (4,true,true), (4,true,false)}
  | 4 => {(0,false,true), (0,false,false), (1,true,true), (1,true,false), (2,false,true), (2,false,false), (4,false,true), (4,false,false), (5,true,true), (5,true,false), (6,true,true), (6,true,false), (7,true,true), (7,true,false)}
  | 5 => {(0,false,true), (0,false,false), (3,false,true), (3,false,false), (4,true,true), (4,true,false), (5,false,true), (5,false,false), (6,true,true), (6,true,false), (7,false,true), (7,false,false)}
  | 6 => {(0,true,true), (0,true,false), (1,false,true), (1,false,false), (6,true,true), (6,true,false), (7,false,true), (7,false,false)}
  | 7 => {(0,true,true), (0,true,false), (2,false,true), (2,false,false), (3,true,true), (3,true,false), (6,true,true), (6,true,false)}
  | 8 => {(2,true,true), (2,true,false), (4,false,true), (4,false,false), (6,true,true), (6,true,false)}
  | 9 => {(2,true,true), (2,true,false), (5,false,true), (5,false,false), (7,true,true), (7,true,false)}
  | 10 => {(0,true,true), (0,true,false), (2,true,true), (2,true,false), (3,false,true), (3,false,false), (5,true,true), (5,true,false), (6,false,true), (6,false,false), (7,false,true), (7,false,false)}
  | _ => {(0,true,true), (0,true,false), (1,true,true), (1,true,false), (3,true,true), (3,true,false), (4,false,true), (4,false,false), (6,false,true), (6,false,false)}

def pol (i : I) (v : V) : Bool := decide (v ∈ positive i)

theorem presentation : ∀ (v : V) (i : I) (s a : Bool),
    ((i,s,a) ∈ nbr v ↔ v ∈ used i ∧ pol i v = s) := by decide +kernel

theorem gross_count : gross nbr = 27904 := by decide +kernel
theorem excluded_count : excluded nbr = 2012 := by decide +kernel
theorem pm_count : pmCap nbr 0 1 = 92 := by decide +kernel
theorem num_readers : (∑ i, (used i).card) = 62 := by decide +kernel
theorem bounded : ∀ i, (used i).card ≤ 10 := by decide +kernel

structure Placement where
  a : I → Ix 70 → Pt
  b : I → Ix 70 → Pt
  z : V → Pt

variable (d : Placement)
def rows (i : I) : Row V := ⟨70,d.a i,d.b i,used i,pol i⟩
def ports (u : Port) : Pt :=
  if u.2.2 then d.a u.1 (.inl u.2.1) else d.b u.1 (.inl u.2.1)

/-- Complete pair count in the partition used by §§4–5. -/
def count := controlled (rows d) d.z 0 1 + residualGrouped (ports d) nbr d.z 0 1

theorem valid (i : I) : Valid (rows d i) 0 1 := by
  change (0 : V) ∈ used i ∧ (1 : V) ∈ used i ∧ pol i 0 = true ∧ pol i 1 = false
  exact (by decide +kernel : ∀ i, (0 : V) ∈ used i ∧ (1 : V) ∈ used i ∧
    pol i 0 = true ∧ pol i 1 = false) i

theorem noRealization : ¬Realizes (rows d) d.z := by
  rintro ⟨F, h⟩
  have hs (i : I) (v : V) (t : Bool) (hu : v ∈ used i) (he : pol i v = t) :
      if t then 0 < (F i).val (d.z v) else (F i).val (d.z v) < 0 := by
    subst t; exact h i v hu
  let W := fun i : Fin 10 => d.z ⟨i.val + 2,by omega⟩
  apply Obstruction.sparse_obstruction F W (d.z 0) (d.z 1)
  · exact fun i => hs i 0 true (valid d i).1 (valid d i).2.2.1
  · exact fun i => hs i 1 false (valid d i).2.1 (valid d i).2.2.2
  · constructor
    · exact hs 0 2 false (by decide) (by decide)
    · exact hs 4 2 false (by decide) (by decide)
    · exact hs 6 2 false (by decide) (by decide)
    · exact hs 7 2 true (by decide) (by decide)
    · exact hs 0 3 false (by decide) (by decide)
    · exact hs 1 3 false (by decide) (by decide)
    · exact hs 2 3 true (by decide) (by decide)
    · exact hs 4 3 true (by decide) (by decide)
    · exact hs 0 4 false (by decide) (by decide)
    · exact hs 1 4 true (by decide) (by decide)
    · exact hs 2 4 false (by decide) (by decide)
    · exact hs 4 4 false (by decide) (by decide)
    · exact hs 5 4 true (by decide) (by decide)
    · exact hs 6 4 true (by decide) (by decide)
    · exact hs 7 4 true (by decide) (by decide)
    · exact hs 0 5 false (by decide) (by decide)
    · exact hs 3 5 false (by decide) (by decide)
    · exact hs 4 5 true (by decide) (by decide)
    · exact hs 5 5 false (by decide) (by decide)
    · exact hs 6 5 true (by decide) (by decide)
    · exact hs 7 5 false (by decide) (by decide)
    · exact hs 0 6 true (by decide) (by decide)
    · exact hs 1 6 false (by decide) (by decide)
    · exact hs 6 6 true (by decide) (by decide)
    · exact hs 7 6 false (by decide) (by decide)
    · exact hs 0 7 true (by decide) (by decide)
    · exact hs 2 7 false (by decide) (by decide)
    · exact hs 3 7 true (by decide) (by decide)
    · exact hs 6 7 true (by decide) (by decide)
    · exact hs 2 8 true (by decide) (by decide)
    · exact hs 4 8 false (by decide) (by decide)
    · exact hs 6 8 true (by decide) (by decide)
    · exact hs 2 9 true (by decide) (by decide)
    · exact hs 5 9 false (by decide) (by decide)
    · exact hs 7 9 true (by decide) (by decide)
    · exact hs 0 10 true (by decide) (by decide)
    · exact hs 2 10 true (by decide) (by decide)
    · exact hs 3 10 false (by decide) (by decide)
    · exact hs 5 10 true (by decide) (by decide)
    · exact hs 6 10 false (by decide) (by decide)
    · exact hs 7 10 false (by decide) (by decide)
    · exact hs 0 11 true (by decide) (by decide)
    · exact hs 1 11 true (by decide) (by decide)
    · exact hs 3 11 true (by decide) (by decide)
    · exact hs 4 11 false (by decide) (by decide)
    · exact hs 6 11 false (by decide) (by decide)

theorem fits : Fits (rows d) := by
  intro i j _
  change 2*((used i).card:ℝ)/q 70 + 2*((used j).card:ℝ)/q 70 ≤ 1
  have hi : ((used i).card:ℝ) ≤ 10 := by exact_mod_cast bounded i
  have hj : ((used j).card:ℝ) ≤ 10 := by exact_mod_cast bounded j
  norm_num [q]; linarith

theorem maxReader : residualGrouped (ports d) nbr d.z 0 1 ≤ 6565 := by
  have h := grouped_cap (ports d) nbr d.z 0 1
  rw [gross_count,excluded_count,pm_count] at h
  norm_num at h; linarith

end MRCN.Example
