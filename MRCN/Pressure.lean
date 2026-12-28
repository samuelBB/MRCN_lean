import MRCN.StationaryBox
set_option autoImplicit false
noncomputable section
namespace MRCN.Sample
open Finset
variable {U E : Type} [Fintype U] [DecidableEq U] {z : U → ℝ} (p : Test U)

def hit (i j : U) : ℝ := if i = j then 1 else 0
def Test.slope (p : Test U) (z : U → ℝ) (i : U) :=
  p.s*(hit i p.y - (hit i p.a*z p.x + z p.a*hit i p.x) - hit i p.c)
def Test.slack (p : Test U) (z : U → ℝ) := max 0 (1-p.eval z)

theorem Rep.sw {a C : ℝ} {n : ℕ} (e : Rep z n C a) : Rep z n C (p.s*a) := by
  unfold Test.s;split
  · simpa using e
  · simpa using e.neg

theorem Rep.select {a C : ℝ} {n : ℕ} (e : Rep z n C a) (c : 0 ≤ C) (i j : U) :
    Rep z n C (a*hit i j) := by
  unfold hit;split
  · simpa using e
  · simpa using (Rep.zero (z:=z) (k:=n) c)

theorem slack_poly : Rep z 2 4 (p.slack z) := by
  have r (j : U) : Rep z 1 1 (z j) := by
    simpa using (Rep.one (z:=z) (k:=0)).coord j
  have a : Rep z 2 3 (p.eval z) := by
    have u := Rep.sw p (((r p.y).weaken (show 1 ≤ 2 by decide)).sub
      ((r p.a).coord p.x) |>.sub ((r p.c).weaken (by decide)))
    norm_num at u
    exact u
  unfold Test.slack
  rcases le_total 0 (1-p.eval z) with e|e
  · rw [max_eq_right e]
    have g := Rep.one.sub a
    norm_num at g
    exact g
  · rw [max_eq_left e]
    exact Rep.zero (by norm_num)

theorem pressure_poly (i : U) : Rep z 3 16 (p.slack z * p.slope z i) := by
  let v := p.slack z
  have a : Rep z 2 4 v := slack_poly p
  have b (j) := (a.weaken (show 2 ≤ 3 by decide)).select (by norm_num) i j
  have d := ((a.select (by norm_num) i p.a).coord p.x).add
    ((a.coord p.a).select (by norm_num) i p.x)
  have u := Rep.sw p (((b p.y).sub d).sub (b p.c))
  norm_num at u
  unfold Test.slope
  convert u using 1
  unfold v
  ring

end MRCN.Sample
