import MRCN.Exact
set_option autoImplicit false
noncomputable section
namespace MRCN.Model
open Cells Bypass Tilt Finset
open scoped Classical
variable {h : ℕ}

def x : ℕ → ℝ
  | 0 => 4
  | n+1 => (x n)^2+2
theorem lower (n : ℕ) : 3 < x n := by
  induction n with
  | zero => norm_num [x]
  | succ n ih => rw [x]; nlinarith
theorem growing : StrictMono x := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [x]
  nlinarith [sq_nonneg (x n - 1)]
theorem separated {i j : ℕ} (g : i < j) : x i ^ 2 < x j - 1 := by
  have e := growing.monotone (show i+1 ≤ j from g)
  rw [x] at e
  linarith

def cut (k : ℝ) : Form := ⟨1+k,0,-k⟩
def limit (h : ℕ) := x (last h + 1)
def line (h : ℕ) (i : Fin 5) : Form :=
  match i.val with
  | 0 => axis
  | 1 => cut (1/2)
  | 2 => cut (3/2)
  | 3 => cut 3
  | _ => cut (limit h)
def sep (j : Slots.Id h) := cut (x j.val-1)
def fence (h : ℕ) : Finset Form := univ.image (line h) ∪ univ.image (@sep h)
theorem has (h : ℕ) (i : Fin 5) : line h i ∈ fence h :=
  mem_union_left _ (mem_image_of_mem _ (mem_univ _))
theorem hasSep (j : Slots.Id h) : sep j ∈ fence h :=
  mem_union_right _ (mem_image_of_mem _ (mem_univ _))

theorem read {y : ℝ} (p : 0 < y) (k : ℝ) :
    (cut k).val (V y) = (y-k)/(y+1) := by
  simp [V,cut,Form.val];field_simp;ring
theorem high {y k : ℝ} (p : 0 < y) (e : y < k) : (cut k).val (V y) < 0 := by
  rw [read p]
  exact div_neg_of_neg_of_pos (sub_neg.mpr e) (by positivity)
theorem low {y k : ℝ} (p : 0 < y) (e : k < y) : 0 < (cut k).val (V y) := by
  rw [read p]
  exact div_pos (sub_pos.mpr e) (by positivity)

variable {o i : Block} (go : Guards (fence h) O o) (gi : Guards (fence h) I i)
include go gi
theorem anchor {k : ℝ} (p : 0 < k) (m : cut k ∈ fence h) : Anchored o i (cut k) := by
  exact ⟨go.neg m (by simp [cut,Form.val,O,p]),gi.pos m (by simp [cut,Form.val,I])⟩
theorem cuts (k : Fin 5) (e : k ≠ 0) : Anchored o i (line h k) := by
  fin_cases k
  · contradiction
  · exact anchor go gi (show (0:ℝ) < 1/2 by norm_num) (has h 1)
  · exact anchor go gi (show (0:ℝ) < 3/2 by norm_num) (has h 2)
  · exact anchor go gi (show (0:ℝ) < 3 by norm_num) (has h 3)
  · exact anchor go gi (show 0 < limit h by unfold limit;linarith [lower (last h+1)]) (has h 4)
theorem links (j : Slots.Id h) : Anchored o i (sep j) :=
  anchor go gi (show 0 < x j.val-1 by linarith [lower j.val]) (hasSep j)
omit go gi

def v (j : Slots.Id h) := V (x j.val)
def y (j : Slots.Id h) := Y (x j.val)
def z (j : Slots.Id h) := Z (x j.val)
def s (j : Slots.Id h) := V ((x j.val)^2)
theorem large (j : Slots.Id h) : 2 < x j.val := by linarith [lower j.val]
theorem positive (j : Slots.Id h) : 0 < x j.val := by linarith [lower j.val]

variable {B : Block} {j : Slots.Id h}
theorem bottom (g : Guards (fence h) (v j) B) : Above B (line h 3) :=
  g.pos (has h 3) (low (positive j) (lower j.val))
theorem top (g : Guards (fence h) (v j) B) : OnNine B (line h 4) :=
  g.neg (has h 4) (high (positive j) (growing j.isLt))
theorem sqTop (g : Guards (fence h) (s j) B) : OnNine B (line h 4) :=
  g.neg (has h 4) (high (sq_pos_of_pos (positive j))
    (show x j.val ^ 2 < x (last h + 1) by linarith [separated j.isLt]))
theorem before {i : Slots.Id h} (g : Guards (fence h) (s i) B) (e : Arc h i.val j.val) :
    OnNine B (sep j) :=
  g.neg (hasSep j) (high (sq_pos_of_pos (positive i)) (separated (ordered e).1))
theorem after (g : Guards (fence h) (v j) B) : Above B (sep j) :=
  g.pos (hasSep j) (low (positive j) (by linarith))
end MRCN.Model
