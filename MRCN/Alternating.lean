import MRCN.SampleSize
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace MRCN.Sample
variable {V : Type}
abbrev Vars (V : Type) := V ⊕ V
def point (z : Vars V → ℝ) (i : V) : Pt := (z (.inl i),z (.inr i))

def wedge (z : Vars V → ℝ) (i j : V) :=
  z (.inl i)*z (.inr j)-z (.inr i)*z (.inl j)

theorem area (z : Vars V → ℝ) (i j k : V) : det (point z i) (point z j) (point z k) =
    wedge z i j + wedge z j k + wedge z k i := by
  simp only [det,point,join,Form.val,wedge];ring

variable [DecidableEq V]
def term (z : Vars V → ℝ) (u a b : Vars V) := hit u a*z b + z a*hit u b
def delta (z : Vars V → ℝ) (u : Vars V) (i j : V) :=
  term z u (.inl i) (.inr j) - term z u (.inr i) (.inl j)

theorem wedge_change (z : Vars V → ℝ) (u : Vars V) (i j : V) :
    HasDerivAt (fun d => wedge (move z u d) i j) (delta z u i j) 0 := by
  have r := speed z u
  simpa only [wedge,delta,term,still] using (((r (.inl i)).fun_mul (r (.inr j))).fun_sub
    ((r (.inr i)).fun_mul (r (.inl j))))

variable [Fintype V] {z : Vars V → ℝ}
omit [DecidableEq V] [Fintype V] in
theorem wedge_cont (i j : V) : Continuous (fun z => wedge z i j) := by
  have c (u : Vars V) : Continuous (fun z : Vars V → ℝ => z u) := continuous_apply _
  exact ((c _).mul (c _)).sub ((c _).mul (c _))

theorem wedge_rep (i j : V) : Rep z 2 2 (wedge z i j) := by
  have p (a b) : Rep z 2 1 (z a*z b) := by
    simpa using (((Rep.one (z:=z) (k:=0)).coord a).coord b)
  exact ((p _ _).sub (p _ _)).increase (by norm_num)

theorem delta_rep {a : ℝ} (h : Rep z 2 7 a) (u : Vars V) (i j : V) :
    Rep z 3 28 (a*delta z u i j) := by
  have t (b c) : Rep z 3 14 (a*term z u b c) := by
    have f := ((h.select (by norm_num) u b).coord c).add
      ((h.coord b).select (by norm_num) u c)
    norm_num at f
    convert f using 1
    unfold term; ring
  rw [delta,mul_sub]
  exact ((t _ _).sub (t _ _)).increase (by norm_num)

def turn (i j k : V) : Sensor (Vars V) where
  eval z := det (point z i) (point z j) (point z k)
  slope z u := delta z u i j + delta z u j k + delta z u k i
  cont := by
    simp only [area]
    exact ((wedge_cont i j).add (wedge_cont j k)).add (wedge_cont k i)
  reading := by
    intro z u
    simp only [area]
    exact ((wedge_change z u i j).fun_add (wedge_change z u j k)).fun_add (wedge_change z u k i)
  poly := by
    intro z u
    have s : Rep z 2 7 (max 0 (1-det (point z i) (point z j) (point z k))) := by
      rcases le_total 0 (1-det (point z i) (point z j) (point z k)) with e|e
      · rw [max_eq_right e,area]
        exact (Rep.one.sub (((wedge_rep i j).add (wedge_rep j k)).add (wedge_rep k i))).increase
          (by norm_num)
      · rw [max_eq_left e];exact Rep.zero (by norm_num)
    rw [mul_add,mul_add]
    exact (((delta_rep s u i j).add (delta_rep s u j k)).add (delta_rep s u k i)).increase
      (by norm_num)
end MRCN.Sample
