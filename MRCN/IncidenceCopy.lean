import MRCN.IncidenceTests

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace MRCN.Incidence.Copy

/-- Three corners of a triangle centered at the origin, scaled about x. -/
def corner (x : Pt) (t : ℝ) (j : Fin 3) : Pt :=
  (x.1 + t * (![1, 0, -1] : Fin 3 → ℝ) j, x.2 + t * (![0, 1, -1] : Fin 3 → ℝ) j)

/-- The three zero sets bound the triangle containing the smaller parent. -/
def form (x : Pt) (s : ℝ) (i : Fin 3) : Form :=
  let a := (![2, -1, -1] : Fin 3 → ℝ) i
  let b := (![-1, 2, -1] : Fin 3 → ℝ) i
  ⟨-a, -b, a*x.1 + b*x.2 - s⟩

theorem genuine (x : Pt) (s : ℝ) (i : Fin 3) : Source.Genuine (form x s i) := by
  fin_cases i <;> norm_num [Source.Genuine,form]

theorem val_center (x : Pt) (s : ℝ) (i : Fin 3) : (form x s i).val x = -s := by
  simp only [form, Form.val]
  ring

theorem val_corner (x : Pt) (s t : ℝ) (i j : Fin 3) :
    (form x s i).val (corner x t j) = if i = j then -s - 2*t else -s + t := by
  fin_cases i <;> fin_cases j <;> norm_num [form,corner,Form.val] <;> ring

theorem parent_center (x : Pt) {s : ℝ} (hs : 0 < s) :
    Pattern (form x s) (fun _ => false) x := by
  intro i
  simp only [Bool.false_eq_true,if_false,val_center]
  exact neg_neg_of_pos hs

theorem parent_corner (x : Pt) {s t : ℝ} (ht : 0 ≤ t) (h : t < s) (j : Fin 3) :
    Pattern (form x s) (fun _ => false) (corner x t j) := by
  intro i
  simp only [Bool.false_eq_true,if_false,val_corner]
  split <;> linarith

theorem child (x : Pt) {s t : ℝ} (hs : 0 < s) (h : s < t) (j : Fin 3) :
    Pattern (form x s) (fun i => decide (i ≠ j)) (corner x t j) := by
  intro i
  by_cases e : i = j <;> simp [e,val_corner] <;> linarith

theorem private_corner (x : Pt) {s : ℝ} (hs : 0 < s) (j : Fin 3) :
    Pattern (form x s) (fun i => decide (i = j)) (corner x (-s) j) := by
  intro i
  by_cases e : i = j <;> simp [e,val_corner] <;> linarith

theorem displacement (x : Pt) (t : ℝ) (j : Fin 3) :
    |(corner x t j).1 - x.1| ≤ |t| ∧ |(corner x t j).2 - x.2| ≤ |t| := by
  fin_cases j <;> simp [corner,abs_nonneg]

end MRCN.Incidence.Copy
