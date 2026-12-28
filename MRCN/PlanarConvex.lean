import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The convex drawing of the planar reduction: crossing tests (Theorem 3.7)

These are the vertices of the displayed cyclic order of Theorem 3.7, cut
into a line:

    D_0 … D_{nA-1} | b_0 … b_{r-1} | x | b_r | a_0 | y | a_1 … a_L | E_0 … E_{nB-1}

- The `D` paths are numbered by rank, bundle by bundle, with the dummy
  bundle `0` first.
- The symbol blocks are numbered in display order, with the dummy `r` last.
- The `E` paths are ranked in the same block order.

The order is `lt`: lexicographic on `(seg, idx)`, injective by `key_inj`.

The edges of a path are the center leg `(D m, y)` or `(E m, x)`, and the
terminal leg `(D m, a k)` or `(E m, b q)`. A source edge is
`(a (i+1), b p)`. Two edges of a convex drawing cross exactly when their
four endpoints are distinct and interleave (`Cross`).

Each lemma here evaluates `Cross` for one ordered pair of edge kinds. These are the
facts used category by category in the paper's count.
-/

set_option autoImplicit false
namespace MRCN.Planar

inductive V
  | D (m : ℕ) | E (m : ℕ) | a (k : ℕ) | b (q : ℕ) | x | y
  deriving DecidableEq

variable (r : ℕ)

def seg : V → ℕ
  | .D _ => 0
  | .b q => if q = r then 3 else 1
  | .x => 2
  | .a k => if k = 0 then 4 else 6
  | .y => 5
  | .E _ => 7

def idx : V → ℕ
  | .D m => m
  | .b q => if q = r then 0 else q
  | .x => 0
  | .a k => k
  | .y => 0
  | .E m => m

/-- The convex position order. -/
def lt (u v : V) : Prop := seg r u < seg r v ∨ (seg r u = seg r v ∧ idx r u < idx r v)

theorem key_inj (u v : V) (h1 : seg r u = seg r v) (h2 : idx r u = idx r v) : u = v := by
  cases u <;> cases v <;> simp only [seg, idx] at h1 h2 <;> (try split_ifs at h1 h2) <;>
    (try simp_all) <;> omega

def btw (p q z : V) : Prop := (lt r p z ∧ lt r z q) ∨ (lt r q z ∧ lt r z p)

/-- Crossing in a convex drawing: four distinct endpoints, interleaved. -/
def Cross (e f : V × V) : Prop :=
  e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2 ∧ (btw r e.1 e.2 f.1 ↔ ¬ btw r e.1 e.2 f.2)

/-! ## The kinds of edge pairs, in both orders -/

theorem cc_A (m m' : ℕ) : ¬ Cross r (.D m, .y) (.D m', .y) := by
  simp [Cross]

theorem cc_B (m m' : ℕ) : ¬ Cross r (.E m, .x) (.E m', .x) := by
  simp [Cross]

theorem ct_A (m m' k : ℕ) :
    Cross r (.D m, .y) (.D m', .a k) ↔ m ≠ m' ∧ (m < m' ↔ k ≠ 0) := by
  by_cases hk : k = 0 <;> simp [Cross, btw, lt, seg, idx, hk]

theorem tt_A (m m' k k' : ℕ) :
    Cross r (.D m, .a k) (.D m', .a k') ↔ m ≠ m' ∧ k ≠ k' ∧ (m < m' ↔ ¬ k' < k) := by
  by_cases hk : k = 0 <;> by_cases hk' : k' = 0 <;>
    simp [Cross, btw, lt, seg, idx, hk, hk']

theorem ct_B (m m' q : ℕ) :
    Cross r (.E m, .x) (.E m', .b q) ↔ m ≠ m' ∧ (m' < m ↔ q ≠ r) := by
  by_cases h : q = r <;> simp [Cross, btw, lt, seg, idx, h]

theorem tt_B (m m' q q' : ℕ) (hq : q ≤ r) (hq' : q' ≤ r) :
    Cross r (.E m, .b q) (.E m', .b q') ↔ m ≠ m' ∧ q ≠ q' ∧ (m' < m ↔ ¬ q < q') := by
  by_cases h : q = r <;> by_cases h' : q' = r <;>
    simp [Cross, btw, lt, seg, idx, h, h'] <;> omega

/-- Opposite fans always cross. -/
theorem opp (m m' k q : ℕ) :
    Cross r (.D m, .y) (.E m', .x) ∧ Cross r (.D m, .y) (.E m', .b q) ∧
      Cross r (.D m, .a k) (.E m', .x) ∧ Cross r (.D m, .a k) (.E m', .b q) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    by_cases hk : k = 0 <;> by_cases hq : q = r <;> simp [Cross, btw, lt, seg, idx, hk, hq]

/-- A source edge crosses every center leg. -/
theorem src_center (i p m : ℕ) (hp : p < r) :
    Cross r (.a (i + 1), .b p) (.D m, .y) ∧ Cross r (.a (i + 1), .b p) (.E m, .x) := by
  have : p ≠ r := by omega
  constructor <;> simp [Cross, btw, lt, seg, idx, this]

/-- A source edge at position `i+1` crosses the terminal leg at `a k` iff `k ≤ i`. -/
theorem src_tA (i p m k : ℕ) (hp : p < r) :
    Cross r (.a (i + 1), .b p) (.D m, .a k) ↔ k ≤ i := by
  have : p ≠ r := by omega
  by_cases hk : k = 0 <;> simp [Cross, btw, lt, seg, idx, this, hk] <;> omega

/-- A source edge at symbol `p` crosses the terminal leg at `b q` iff `p < q`. -/
theorem src_tB (i p m q : ℕ) (hp : p < r) :
    Cross r (.a (i + 1), .b p) (.E m, .b q) ↔ p < q := by
  have : p ≠ r := by omega
  by_cases h : q = r <;> simp [Cross, btw, lt, seg, idx, this, h] <;> omega

/-- Two source edges cross iff their positions and symbols are in the same order. -/
theorem src_src (i i' p p' : ℕ) (hp : p < r) (hp' : p' < r) :
    Cross r (.a (i + 1), .b p) (.a (i' + 1), .b p') ↔ (i < i' ∧ p < p') ∨ (i' < i ∧ p' < p) := by
  have : p ≠ r := by omega
  have : p' ≠ r := by omega
  simp [Cross, btw, lt, seg, idx, *]
  omega

theorem tc_A (m m' k : ℕ) :
    Cross r (.D m, .a k) (.D m', .y) ↔ m ≠ m' ∧ (m < m' ↔ k = 0) := by
  by_cases hk : k = 0 <;> simp [Cross, btw, lt, seg, idx, hk]

theorem tc_B (m m' q : ℕ) :
    Cross r (.E m, .b q) (.E m', .x) ↔ m ≠ m' ∧ (m < m' ↔ q ≠ r) := by
  by_cases h : q = r <;> simp [Cross, btw, lt, seg, idx, h] <;> omega

theorem opp' (m m' k q : ℕ) :
    Cross r (.E m', .x) (.D m, .y) ∧ Cross r (.E m', .b q) (.D m, .y) ∧
      Cross r (.E m', .x) (.D m, .a k) ∧ Cross r (.E m', .b q) (.D m, .a k) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    by_cases hk : k = 0 <;> by_cases hq : q = r <;> simp [Cross, btw, lt, seg, idx, hk, hq]

theorem center_src (i p m : ℕ) (hp : p < r) :
    Cross r (.D m, .y) (.a (i + 1), .b p) ∧ Cross r (.E m, .x) (.a (i + 1), .b p) := by
  have : p ≠ r := by omega
  constructor <;> simp [Cross, btw, lt, seg, idx, this]

theorem tA_src (i p m k : ℕ) (hp : p < r) :
    Cross r (.D m, .a k) (.a (i + 1), .b p) ↔ k ≤ i := by
  have : p ≠ r := by omega
  by_cases hk : k = 0 <;> simp [Cross, btw, lt, seg, idx, this, hk] <;> omega

theorem tB_src (i p m q : ℕ) (hp : p < r) :
    Cross r (.E m, .b q) (.a (i + 1), .b p) ↔ p < q := by
  have : p ≠ r := by omega
  by_cases h : q = r <;> simp [Cross, btw, lt, seg, idx, this, h] <;> omega

end MRCN.Planar
