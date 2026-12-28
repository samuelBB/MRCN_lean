import MRCN.DiskCrossings
import Mathlib.Data.Prod.Lex

/-! # Weak sweep times from edge supports alone

Order vertices lexicographically, including vertices sharing an abscissa.
For a < b take the highest support i with a weakly below and b weakly
above. Give a strict rise a later time than two incidences. This will
separate every nonzero side test from the level of the edge itself.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 650000
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk
open Finset
variable {X I : Type} {G : I → Pair X} {arc : I → unitInterval → Pt}

open scoped Classical in
def indexOf [Fintype X] {Y : Type} [LinearOrder Y] (f : X → Y) (a : X) :=
  (univ.filter fun b => f b < f a).card

theorem index_lt [Fintype X] {Y : Type} [LinearOrder Y] {f : X → Y} {a b : X} :
    indexOf f a < indexOf f b ↔ f a < f b := by
  constructor
  · intro h
    by_contra! bad
    exact h.not_ge (card_le_card fun _ e =>
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp e).2.trans_le bad⟩)
  intro h
  apply card_lt_card
  exact ⟨fun _ e => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp e).2.trans h⟩,
    fun sub => lt_irrefl _ (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ a,h⟩))).2⟩

theorem index_inj [Fintype X] {Y : Type} [LinearOrder Y] {f : X → Y}
    (h : Function.Injective f) : Function.Injective (indexOf f) := by
  intro a b e
  exact h (le_antisymm (le_of_not_gt fun l => e.symm.not_lt (index_lt.mpr l))
    (le_of_not_gt fun l => e.not_lt (index_lt.mpr l)))

namespace Drawing
variable (D : Drawing G arc)

def v [Fintype X] := indexOf (fun a => toLex (D.pt a))
def ht [Fintype I] := indexOf (fun i => (D.A.line i).height)
def gap (i : I) (a : X) := D.side i (D.pt a)

theorem v_inj [Fintype X] : Function.Injective D.v :=
  index_inj fun _ _ e => D.inj (toLex.injective e)

theorem ht_inj [Fintype I] : Function.Injective D.ht :=
  index_inj fun i j e => by by_contra ne; exact (D.A.terminals i j ne).1 e

variable [Fintype X] [Fintype I]

/-- Higher terminal j cannot pass back below i, even weakly. -/
theorem ordered {i j : I} {a b : X} (ij : D.ht i < D.ht j) (ab : D.v a < D.v b)
    (ai : 0 ≤ D.gap i a) (aj : D.gap j a ≤ 0)
    (bi : D.gap i b ≤ 0) (bj : 0 ≤ D.gap j b) : False := by
  have ne : i ≠ j := fun e => ij.ne (congrArg D.ht e)
  obtain ⟨z,s,_,_,ex,m⟩ := D.A.cross i j ne
  have sp := pos_of_mul_pos_left m (sub_pos.mpr (index_lt.mp ij)).le
  unfold gap side at ai aj bi bj
  have left : z ≤ (D.pt a).1 := by
    by_contra! h
    have w := neg_of_mul_neg_right (ex.left _ h) sp.le
    linarith
  have right : (D.pt b).1 ≤ z := by
    by_contra! h
    have w := pos_of_mul_pos_right (ex.right _ h) sp.le
    linarith
  rw [v,index_lt,Prod.Lex.toLex_lt_toLex] at ab
  rcases ab with h|⟨e,h⟩
  · exact h.not_ge (right.trans left)
  rw [e] at ai aj
  linarith

def base (i : I) := 2 * D.ht i + 1

def rise (a b : X) (i : I) : ℕ :=
  if D.gap i a ≤ 0 ∧ 0 ≤ D.gap i b then
    D.base i + if D.gap i a = 0 ∧ D.gap i b = 0 then 0 else 1
  else 0

def level (a b : X) := univ.sup (D.rise a b)

omit [Fintype X] in
theorem below (a b : X) (i : I) : D.rise a b i ≤ D.level a b :=
  le_sup (f:=D.rise a b) (mem_univ i)

omit [Fintype X] in
theorem witness {a b : X} (p : 0 < D.level a b) :
    ∃ i, D.level a b = D.rise a b i ∧ D.gap i a ≤ 0 ∧ 0 ≤ D.gap i b := by
  obtain ⟨i,_,e⟩ := exists_mem_eq_sup (univ : Finset I)
    (by by_contra h; simp [level,not_nonempty_iff_eq_empty.mp h] at p) (D.rise a b)
  refine ⟨i,e,?_⟩
  by_contra h
  rw [level,e,rise,if_neg h] at p
  contradiction

theorem weak_between {a b c : X} (ab : D.v a < D.v b) (bc : D.v b < D.v c) :
    (D.level a b ≤ D.level a c ∧ D.level a c ≤ D.level b c) ∨
    (D.level b c ≤ D.level a c ∧ D.level a c ≤ D.level a b) := by
  have upper : D.level a c ≤ max (D.level a b) (D.level b c) := by
    apply Finset.sup_le
    intro i _
    apply le_trans _ (max_le_max (D.below a b i) (D.below b c i))
    unfold rise
    grind
  suffices D.level a b ≤ D.level a c ∨ D.level b c ≤ D.level a c by omega
  by_contra! bad
  obtain ⟨i,e,ai,bi⟩ := D.witness (Nat.zero_le _ |>.trans_lt bad.1)
  obtain ⟨j,f,bj,cj⟩ := D.witness (Nat.zero_le _ |>.trans_lt bad.2)
  have li := (D.below a c i).trans_lt bad.1
  have lj := (D.below a c j).trans_lt bad.2
  rw [e] at li
  rw [f] at lj
  rcases lt_trichotomy (D.ht i) (D.ht j) with h|h|h
  · have ci : 0 < D.gap i c := lt_of_not_ge fun u => D.ordered h bc bi bj u cj
    simp [rise,ai,bi,ci.le,ci.ne'] at li
    split at li <;> omega
  · obtain rfl := D.ht_inj h
    unfold rise at li lj
    grind
  · have aj : D.gap j a < 0 := lt_of_not_ge fun u => D.ordered h ab u ai bj bi
    simp [rise,bj,cj,aj.le,aj.ne] at lj
    split at lj <;> omega

theorem falling {a b : X} {i : I} (ab : D.v a < D.v b)
    (ai : 0 ≤ D.gap i a) (bi : D.gap i b ≤ 0) :
    D.level a b ≤ D.base i ∧
      (D.level a b = D.base i → D.gap i a = 0 ∧ D.gap i b = 0) := by
  by_cases p : 0 < D.level a b
  · obtain ⟨j,e,aj,bj⟩ := D.witness p
    rcases lt_trichotomy (D.ht i) (D.ht j) with h|h|h
    · exact (D.ordered h ab ai aj bi bj).elim
    · obtain rfl := D.ht_inj h
      have a0 := le_antisymm aj ai
      have b0 := le_antisymm bi bj
      simp [e,rise,a0,b0]
    · rw [e,rise,if_pos ⟨aj,bj⟩]
      unfold base
      split <;> omega
  unfold base
  omega

theorem on_level {a b : X} {i : I} (ab : D.v a < D.v b)
    (ai : D.gap i a = 0) (bi : D.gap i b = 0) : D.level a b = D.base i := by
  apply le_antisymm (D.falling ab ai.ge bi.le).1
  simpa [rise,ai,bi] using D.below a b i

theorem strict_side {a b : X} {i : I} (ab : D.v a < D.v b)
    (ai : D.gap i a = 0 ∨ D.gap i b = 0) (ne : D.gap i a ≠ D.gap i b) :
    (D.gap i a < D.gap i b ∧ D.base i < D.level a b) ∨
    (D.gap i b < D.gap i a ∧ D.level a b < D.base i) := by
  rcases lt_or_gt_of_ne ne with h|h
  · left
    refine ⟨h,lt_of_lt_of_le ?_ (D.below a b i)⟩
    unfold rise
    grind
  right
  have w := D.falling (i:=i) ab (by grind) (by grind)
  exact ⟨h,lt_of_le_of_ne w.1 fun e => ne ((w.2 e).1.trans (w.2 e).2.symm)⟩

end Drawing
end MRCN.Split.Pseudolinear.Disk
