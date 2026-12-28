import MRCN.Avoid
set_option autoImplicit false
noncomputable section
namespace MRCN.Lattice

variable {p q u v r : Pt}

theorem delta (x : p.1 ≠ q.1) :
    q.2 = p.2+slope p q*(q.1-p.1) := by
  rw [slope,div_mul_cancel₀ _ (sub_ne_zero.mpr x.symm)]
  ring

theorem swap (p q : Pt) : slope p q = slope q p := by
  unfold slope
  rw [← neg_sub p.2,← neg_sub p.1,neg_div_neg_eq]

theorem on (x : p.1 ≠ q.1) (e : det p q r = 0) : r.2 = level p q r.1 := by
  have a := sub_ne_zero.mpr x.symm
  unfold level slope
  field_simp
  simp only [det,join,Form.val] at e
  linear_combination e

theorem solve (x : p.1 ≠ r.1) (e : r.2 = level p q r.1) :
    slope p r = slope p q := by
  rw [slope,div_eq_iff (sub_ne_zero.mpr x.symm)]
  unfold level at e
  linarith

theorem intersection (a : p.1 ≠ q.1) (b : u.1 ≠ v.1) (h : slope p q ≠ slope u v)
    (e : det p q r = 0) (f : det u v r = 0) : hit p q u v = r := by
  have g := on a e
  have t := on b f
  have xx : hitX p q u v = r.1 := by
    rw [hitX,div_eq_iff (sub_ne_zero.mpr h)]
    unfold level at *
    linarith
  exact Prod.ext xx (by simp only [hit,xx,g])

variable {X : Type} [Fintype X] {d : X → Pt}
structure Good (d : X → Pt) : Prop where
  xs : Function.Injective (fun i => (d i).1)
  safe : ∀ i, free d i

namespace Good
variable (g : Good d) {i j k l m n : X}
include g

theorem diff (a : tag j < tag i) (b : tag k < tag i) (c : tag l < tag i) :
    slope (d j) (d i) ≠ slope (d k) (d l) := by
  intro e
  apply (g.safe i).1 j k l a b c
  rw [← e]
  exact delta (g.xs.ne (fun eq => a.ne (congrArg tag eq)))

theorem angle (a : tag j < tag i) (b : tag k < tag i) (c : j ≠ k) :
    det (d j) (d k) (d i) ≠ 0 := by
  intro e
  exact g.diff a a b (solve (g.xs.ne (fun eq => a.ne (congrArg tag eq))) (on (g.xs.ne c) e))

theorem general : Graph.gp d := by
  refine ⟨fun a b e => g.xs (congrArg Prod.fst e),?_⟩
  intro i j k ij jk ik
  have a : tag i ≠ tag j := fun e => ij (tags e)
  have b : tag j ≠ tag k := fun e => jk (tags e)
  have c : tag i ≠ tag k := fun e => ik (tags e)
  by_cases u : tag i < tag k ∧ tag j < tag k
  · exact g.angle u.1 u.2 ij
  rw [det_rotate]
  by_cases v : tag j < tag i ∧ tag k < tag i
  · exact g.angle v.1 v.2 jk
  rw [det_rotate]
  exact g.angle (by omega) (by omega) ik.symm

/-- Compare any two unordered pairs, each written in tag order. -/
theorem directions (a : tag i < tag j) (b : tag k < tag l) (e : j ≠ l) :
    slope (d i) (d j) ≠ slope (d k) (d l) := by
  rcases lt_or_gt_of_ne (show tag j ≠ tag l from fun f => e (tags f)) with f|f
  · exact (g.diff b (a.trans f) f).symm
  exact g.diff a (b.trans f) f
end Good
end MRCN.Lattice
