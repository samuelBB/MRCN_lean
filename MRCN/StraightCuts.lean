import MRCN.CutModel
import MRCN.UniversalGrid
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace MRCN.Split
open Finset Graph Lattice
variable {X I : Type}
def geom (d : X → Pt) : Test X := fun e f =>
  Cross (d e.1) (d e.2) (d f.1) (d f.2)

theorem geom_law (d : X → Pt) : Law (geom d) := by
  refine ⟨fun _ _ => and_comm,?_,?_⟩
  · rintro ⟨a,b⟩ ⟨c,u⟩ h
    change Cross (d a) (d b) (d c) (d u) at h
    simp only [separate]
    exact ⟨by rintro rfl;simp [Cross] at h,by rintro rfl;simp [Cross] at h,
      by rintro rfl;simp [Cross] at h,by rintro rfl;simp [Cross] at h⟩
  · intro e
    refine ⟨fun x => decide (0 < det (d e.1) (d e.2) (d x)),fun f h => ?_⟩
    rcases diffSide h.1 with ⟨u,v⟩|⟨u,v⟩
    · simp [u,v.not_gt]
    · simp [u.not_gt,v]

theorem counted [Fintype I] (G : I → Pair X) (d : X → Pt) :
    Precision.crossings G d = (score G (geom d) : ℝ) := by
  have t := congrArg Nat.cast (α:=ℕ) (β:=ℝ) (double G (geom_law d))
  push_cast at t
  have eq (p : Prop) : mark p = (tick p:ℝ) := by
    by_cases h : p <;> simp [mark,h,tick]
  rw [Precision.crossings,div_eq_iff (by norm_num : (2:ℝ) ≠ 0),mul_comm, t]
  simp only [proper_iff,eq,geom]

def curve (r : X → ℕ) (d : X → Pt) :=
  ∀ a b c, r a < r b → r b < r c → 0 < det (d a) (d b) (d c)
def parabola (r : X → ℕ) (i : X) : Pt := (r i,(r i:ℝ)^2)

theorem parabolic (r : X → ℕ) : curve r (parabola r) := by
  intro i j k a b
  have q : det (parabola r i) (parabola r j) (parabola r k) =
      ((r j:ℝ)-r i)*(r k-r i:ℝ)*(r k-r j:ℝ) := by
    simp only [parabola,det,join,Form.val];ring
  rw [q]
  exact mul_pos (mul_pos (sub_pos.mpr (Nat.cast_lt.mpr a))
    (sub_pos.mpr (Nat.cast_lt.mpr (a.trans b)))) (sub_pos.mpr (Nat.cast_lt.mpr b))

theorem curve_cross {r : X → ℕ} {d : X → Pt} (g : curve r d)
    {a b c u : X} (h : r a < r b) (e : r b < r c) (k : r c < r u) :
    Cross (d a) (d c) (d b) (d u) := by
  have f := g a b c h e
  have v : det (d a) (d c) (d b) < 0 := by
    rw [det_rotate,det_swap,← det_rotate];linarith
  have w : 0 < det (d b) (d u) (d a) := by
    rw [← det_rotate];exact g a b u h (e.trans k)
  have t : det (d b) (d u) (d c) < 0 := by
    rw [det_rotate,det_swap,← det_rotate];linarith [g b c u e k]
  exact ⟨mul_neg_of_neg_of_pos v (g a c u (h.trans e) k),mul_neg_of_pos_of_neg w t⟩

theorem reverse {a b c d : Pt} (h : Cross a b d c) : Cross a b c d := by
  exact ⟨by rw [mul_comm];exact h.1,by rw [det_swap c d,det_swap c d,neg_mul_neg];exact h.2⟩

variable [Fintype X]
def Points (ok : (X → Pt) → Prop)
    (lower : ∀ r : X → ℕ, Function.Injective r → ∃ d, ok d ∧ curve r d) : Model X where
  adm R := ∃ d, ok d ∧ geom d = R
  laws := by rintro _ ⟨d,_,rfl⟩;exact geom_law d
  realize := by
    intro r i
    obtain ⟨d,v,g⟩ := lower r i
    refine ⟨geom d,⟨d,v,rfl⟩,?_⟩
    rintro e f (⟨h,a,b⟩|⟨h,a,b⟩)
    · exact curve_cross g h a b
    · exact reverse (curve_cross g h a b)

def convex : Model X := Points (fun d => Generic d ∧ ∃ r, Function.Injective r ∧ curve r d) (by
  intro r i
  obtain ⟨y,g,p,_⟩ := Sample.universal (parabola r)
  have v : curve r y := fun a b c u v => (p a b c).1 (parabolic r a b c u v)
  exact ⟨y,⟨g,r,i,v⟩,v⟩)

def straight : Model X := Points (fun _ => True)
  (fun r _ => ⟨parabola r,trivial,parabolic r⟩)

theorem straight_opt [Fintype I] (G : I → Pair X) :
    ∃ d : X → Pt, Generic d ∧ Precision.crossings G d = opt straight G ∧
      ∀ y, Precision.crossings G y ≤ Precision.crossings G d := by
  obtain ⟨R,⟨d,_,rfl⟩,s⟩ := attained straight G
  obtain ⟨z,g,_,_,_,t⟩ := Sample.universal d
  have upper (x : X → Pt) : Precision.crossings G x ≤ (opt straight G:ℝ) := by
    rw [counted]
    exact Nat.cast_le.mpr (le_opt straight G (R:=geom x) ⟨x,trivial,rfl⟩)
  have q := (t I G (fun _ => 1)).1
  rw [counted G d,s] at q
  exact ⟨z,g,le_antisymm (upper _) q,fun y => (upper y).trans q⟩
end MRCN.Split
