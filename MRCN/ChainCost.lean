import MRCN.CubicList
import MRCN.PlanarProgram

/-! # Counted connection steps

Every pass over the marks and the edge list is charged by walking to the cell
with a running index. The whole run costs a polynomial in the list sizes. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Split.Chain.Lists
open Finset Costed Charge Charge.Bound

/-- Reach cell x of a list. -/
def walk (x : ℕ) : ℕ := (∑ i ∈ range x, Calc.step i x) + x.bits.length + 1
/-- Two reads and at most two writes. -/
def touchC (e : Edge) : ℕ := 2 * (walk e.1 + walk e.2) + 1
def sweepC (es : List Edge) : ℕ := (es.map touchC).sum + 1
/-- Create the marks and sweep n times. -/
def marksC (N : Net) : ℕ :=
  (∑ i ∈ range N.n, Calc.step i N.n) + walk N.p + (∑ i ∈ range N.n, (sweepC N.es + Calc.step i N.n))
def findC (N : Net) : ℕ :=
  marksC N + (N.es.map fun e => walk e.1).sum + (∑ i ∈ range N.es.length, Calc.step i N.es.length) + 1
/-- Copy the edge list, replacing one entry and writing three new ones. -/
def stepC (N : Net) (i : ℕ) : ℕ :=
  walk i + (N.es.map fun e => e.1.bits.length + e.2.bits.length + 1).sum + 12 * (N.n.bits.length + N.q.bits.length + 3)

def runC : ℕ → Net → Net × ℕ
  | 0, N => (N, 1)
  | k+1, N => match N.find with
    | some i => let r := runC k (N.step i); (r.1, findC N + stepC N i + Calc.step k (k+1) + r.2)
    | none => (N, findC N + 1)

theorem runC_value (k : ℕ) (N : Net) : (runC k N).1 = N.run k := by
  induction k generalizing N with
  | zero => rfl
  | succ k ih =>
    rw [runC, Net.run]
    split <;> simp_all

/-! ## Sizes -/

structure Fits (N : Net) (B : ℕ) : Prop where
  verts : N.n ≤ B
  count : N.es.length ≤ B
  ends : ∀ e ∈ N.es, e.1 < N.n ∧ e.2 < N.n
  p : N.p < N.n
  q : N.q < N.n

theorem Fits.mono {N : Net} {B C : ℕ} (h : Fits N B) (le : B ≤ C) : Fits N C :=
  ⟨h.verts.trans le, h.count.trans le, h.ends, h.p, h.q⟩

theorem getD_lt {es : List Edge} {n : ℕ} (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (pos : 0 < n) (i : ℕ) :
    (es.getD i (0, 0)).1 < n ∧ (es.getD i (0, 0)).2 < n := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hi : i < es.length
  · rw [List.getElem?_eq_getElem hi]; exact h _ (List.getElem_mem hi)
  · rw [List.getElem?_eq_none (not_lt.mp hi)]; exact ⟨pos, pos⟩

theorem Fits.step {N : Net} {B : ℕ} (h : Fits N B) (i : ℕ) : Fits (N.step i) (B+3) := by
  have g := getD_lt h.ends ((Nat.zero_le _).trans_lt h.p) i
  have := h.verts
  have := h.count
  have hp := h.p
  have hq := h.q
  refine ⟨by simp only [Net.step]; omega, by simp only [Net.step, List.length_cons, List.length_append, List.length_set, List.length_nil]; omega, ?_,
    by simp only [Net.step]; omega, by simp only [Net.step]; omega⟩
  intro e he
  simp only [Net.step] at he ⊢
  rcases List.mem_cons.mp he with rfl | he
  · simp only; omega
  rcases List.mem_append.mp he with he | he
  · rcases List.mem_or_eq_of_mem_set he with he | rfl
    · have := h.ends e he; omega
    · simp only; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp only <;> omega

theorem Fits.run {N : Net} {B : ℕ} (h : Fits N B) (k : ℕ) : Fits (N.run k) (B+3*k) := by
  induction k generalizing N B with
  | zero => exact h
  | succ k ih =>
    rw [Net.run]
    split
    · exact (ih (h.step _)).mono (by omega)
    · exact h.mono (by omega)

/-! ## Costs -/

def walkB (B w : ℕ) : ℕ := B*(2*w+3) + w + 1
def sweepB (B w : ℕ) : ℕ := B*(4*walkB B w+1) + 1
def marksB (B w : ℕ) : ℕ := B*(2*w+3) + walkB B w + B*(sweepB B w + (2*w+3))
def findB (B w : ℕ) : ℕ := marksB B w + B*walkB B w + B*(2*w+3) + 1
def roundB (B w : ℕ) : ℕ := findB B w + (walkB B w + B*(2*w+1) + 12*(2*w+3)) + (2*w+3) + 1

variable {B w : ℕ} (hw : ∀ x ≤ B, x.bits.length ≤ w)
include hw

theorem steps_le {x : ℕ} (h : x ≤ B) : ∑ i ∈ range x, Calc.step i x ≤ B*(2*w+3) :=
  Calc.range_le h fun _ hi => Calc.step_le hi.le (hw x h)

theorem walk_le {x : ℕ} (h : x ≤ B) : walk x ≤ walkB B w :=
  Nat.add_le_add_right (Nat.add_le_add (steps_le hw h) (hw x h)) 1

omit hw in
theorem list_le {β : Type} {l : List β} {f : β → ℕ} {b : ℕ} (hl : l.length ≤ B) (h : ∀ x ∈ l, f x ≤ b) :
    (l.map f).sum ≤ B*b := by
  have := List.sum_le_card_nsmul (l.map f) b (by simpa using h)
  rw [List.length_map, smul_eq_mul] at this
  exact this.trans (Nat.mul_le_mul_right b hl)

variable {N : Net} (h : Fits N B)
include h

theorem sweepC_le : sweepC N.es ≤ sweepB B w := by
  refine Nat.add_le_add_right (list_le h.count fun e he => ?_) 1
  have e := h.ends e he
  have a := walk_le hw (e.1.le.trans h.verts)
  have b := walk_le hw (e.2.le.trans h.verts)
  unfold touchC; omega

theorem marksC_le : marksC N ≤ marksB B w :=
  Nat.add_le_add (Nat.add_le_add (steps_le hw h.verts) (walk_le hw (h.p.le.trans h.verts)))
    (Calc.range_le h.verts fun _ hi => Nat.add_le_add (sweepC_le hw h) (Calc.step_le hi.le (hw _ h.verts)))

theorem findC_le : findC N ≤ findB B w :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (marksC_le hw h)
    (list_le h.count fun e he => walk_le hw ((h.ends e he).1.le.trans h.verts))) (steps_le hw h.count)) 1

theorem stepC_le {i : ℕ} (hi : i ≤ B) : stepC N i ≤ walkB B w + B*(2*w+1) + 12*(2*w+3) := by
  refine Nat.add_le_add (Nat.add_le_add (walk_le hw hi) (list_le h.count fun e he => ?_)) ?_
  · have a := hw _ ((h.ends e he).1.le.trans h.verts)
    have b := hw _ ((h.ends e he).2.le.trans h.verts)
    omega
  · have a := hw _ h.verts
    have b := hw _ (h.q.le.trans h.verts)
    omega

omit h hw in
theorem find_lt {N : Net} {i : ℕ} (e : N.find = some i) : i < N.es.length :=
  (List.findIdx?_eq_some_iff_getElem.mp e).1

omit h in
theorem runC_le (k : ℕ) (hk : k ≤ B) : ∀ (N : Net) (b : ℕ), Fits N b → b + 3*k ≤ B →
    (runC k N).2 ≤ k * roundB B w + 1 := by
  induction k with
  | zero => intro N b _ _; simp [runC]
  | succ k ih =>
    intro N b h le
    have h' := h.mono (show b ≤ B by omega)
    have f := findC_le hw h'
    rw [runC]
    split
    · rename_i i e
      have s := stepC_le hw h' ((find_lt e).le.trans h'.count)
      have r := ih (by omega) (N.step i) (b+3) (h.step i) (by omega)
      have t := Calc.step_le (show k ≤ k+1 by omega) (hw _ hk)
      dsimp only
      rw [Nat.succ_mul]
      unfold roundB at r ⊢
      omega
    · dsimp only
      rw [Nat.succ_mul]
      unfold roundB
      omega
end MRCN.Split.Chain.Lists
