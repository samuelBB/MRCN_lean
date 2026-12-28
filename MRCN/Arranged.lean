import MRCN.Rotated
set_option autoImplicit false
noncomputable section
namespace MRCN.Weighted
open Strip
variable {I V : Type} [Fintype I] [Fintype V] (W : I → Row V)

theorem arrange (fit : Feasible W) : Nonempty (Guides W) := by
  obtain ⟨w,m,c,f,s⟩ := rotate W fit
  obtain ⟨ε,he,lt,gap⟩ := chooseSmall w m c
  obtain ⟨J,far⟩ := spread m c
  let x (T : ℝ) (i : I) : Pt := (-T,-T*m i+c i-J i-ε/2)
  let y (T : ℝ) (i : I) : Pt := (T,T*m i+c i+J i-ε/2)
  have pos : 0 < ε/2 := by positivity
  have le : ε/2 < ε := by linarith
  have keep : Large fun T => ∀ i v, if (w v).2 < m i*(w v).1+c i then
      det (x T i) (y T i) (w v) < 0 else 0 < det (x T i) (y T i) (w v) :=
    allLarge fun i => allLarge fun v => keepSide (m i) (c i) (J i) (w v) pos le pos le (gap i v)
  have widths : Large (fun T => ∀ v, inside T (w v)) :=
    allLarge fun v => ⟨|(w v).1|,fun _ h => abs_lt.mp h⟩
  obtain ⟨T,ht,sep,ins,h⟩ := pick (both far (both widths keep))
  let r (i : I) (b : Bool) : Pt := (T,T*m i+c i+J i-ofs ε (exchange (f i) b))
  have spans' (i) : spans T (x T i) (y T i) := ⟨rfl,rfl⟩
  have dif (i b) : (r i b).2 - (y T i).2 = ε/2 - ofs ε (exchange (f i) b) := by
    simp only [r,y];ring
  have mid : 0 < ε/2 ∧ ε/2 < 1 := ⟨pos,le.trans lt⟩
  have pp (i b) : 0 < ofs ε (exchange (f i) b) ∧ ofs ε (exchange (f i) b) < 1 := by
    unfold ofs;split <;> constructor <;> linarith
  refine ⟨⟨T,ht,x T,y T,r,w,spans',fun _ _ => rfl,ins,?_,?_,?_,?_,?_⟩⟩
  · intro i v
    have d := h i v
    split at d
    · exact d.ne
    · exact d.ne'
  · intro i
    have rt (s) : (r i s).1 = T := rfl
    rw [right (spans' i) (rt false),right (spans' i) (rt true),dif,dif,mul_mul_mul_comm]
    exact mul_neg_of_pos_of_neg (by positivity) (offsets he (f i))
  · intro i v hv
    apply on_port ht he (spans' i) rfl (ins v) _ (dif i _)
    have t := s i v hv
    have d := h i v
    split
    · rw [if_pos ‹_›] at t
      rwa [if_neg t.not_gt] at d
    · rw [if_neg ‹_›] at t
      rwa [if_pos t] at d
  · exact fun i j ne => farCross ht mid mid mid mid (sep i j ne)
  · exact fun i j ne b => farCross ht mid mid mid (pp j b) (sep i j ne)

theorem completeness (w : I → ℕ) (fit : Feasible W) :
    ∃ d, Graph.gp d ∧ reference W w ≤ score (graph W) (weights W w) d :=
  attain w (arrange W fit)
end MRCN.Weighted
