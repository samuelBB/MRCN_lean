import MRCN.GirthBound

/-! # Placing odd paths (Theorem 1.2, attainment)

The layout of `Weighted.arrange` with ports at both ends. Row i has its center
x i on the left guide and the end y i of its core on the right guide. The
ports r i s lie next to y i and the ports l i s next to x i, on the two sides
of line i. A path of row i runs back and forth between l i and r i, always
changing the side of line i. All these edges cross all cores, so only the last
edge of a path matters, and it is counted as in the weighted gadget. Vertices
may coincide here, since a perturbation removes this at the end. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Girth
open Strip Weighted Arrangement
variable {I V : Type}

structure Layout (S : V → I → Bool) where
  T : ℝ
  ht : 0 < T
  x : I → Pt
  y : I → Pt
  l : I → Bool → Pt
  r : I → Bool → Pt
  q : V → Pt
  band : ∀ i, spans T (x i) (y i)
  left : ∀ i s, (l i s).1 = -T
  right : ∀ i s, (r i s).1 = T
  insideQ : ∀ v, inside T (q v)
  nz : ∀ i v, det (x i) (y i) (q v) ≠ 0
  /-- Equal ports lie on opposite sides at the two ends, so l i s to r i s crosses line i. -/
  turn : ∀ i s, Cross (x i) (y i) (l i s) (r i s)
  pol : ∀ i, det (x i) (y i) (r i false) * det (x i) (y i) (r i true) < 0
  own : ∀ i v, Cross (x i) (y i) (q v) (r i (S v i))
  back : ∀ i v, Cross (x i) (y i) (q v) (l i (!S v i))
  cores : ∀ i j, i ≠ j → Cross (x i) (y i) (x j) (y j)
  bridges : ∀ i j, i ≠ j → ∀ s, Cross (x i) (y i) (x j) (r j s)
  zigs : ∀ i j, i ≠ j → ∀ s t, Cross (x i) (y i) (l j s) (r j t)

variable [Fintype I] [Fintype V] (S : V → I → Bool)

/-- The complete sign system as rows of the weighted gadget. -/
def rowOf (i : I) : Row V := ⟨0, fun _ => 0, fun _ => 0, Finset.univ, fun v => S v i⟩

def Realizable : Prop := ∃ (z : V → Pt) (L : I → Form), ∀ i, Source.Genuine (L i) ∧ ∀ v, Strict (S v i) ((L i).val (z v))

theorem on_left {T ε : ℝ} {x y r q : Pt} (ht : 0 < T) (he : 0 < ε)
    (h : spans T x y) (hr : r.1 = -T) (hq : inside T q) (s : Bool)
    (dif : r.2 - x.2 = ε/2-ofs ε s)
    (sig : if s then 0 < det x y q else det x y q < 0) : Cross x y q r := by
  apply traverse ht h hq (by rw [hr];constructor <;> linarith)
  rw [Strip.left h hr,dif]
  cases s
  · exact mul_neg_of_neg_of_pos sig (mul_pos (by positivity) (by simp [ofs];linarith))
  · exact mul_neg_of_pos_of_neg sig (mul_neg_of_pos_of_neg (by positivity) (by simp [ofs];linarith))

theorem arrange (fit : Realizable S) : Nonempty (Layout S) := by
  have fit' : Feasible (rowOf S) := by
    obtain ⟨z, L, h⟩ := fit
    refine ⟨z, L, fun i => ⟨(h i).1, fun v _ => ?_⟩⟩
    have := (h i).2 v
    simpa [Strict, rowOf] using this
  obtain ⟨w,m,c,f,s⟩ := rotate (rowOf S) fit'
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
  let l (i : I) (b : Bool) : Pt := (-T,-T*m i+c i-J i-ofs ε (exchange (f i) (!b)))
  have spans' (i) : spans T (x T i) (y T i) := ⟨rfl,rfl⟩
  have dif (i b) : (r i b).2 - (y T i).2 = ε/2 - ofs ε (exchange (f i) b) := by
    simp only [r,y];ring
  have dif' (i b) : (l i b).2 - (x T i).2 = ε/2 - ofs ε (exchange (f i) (!b)) := by
    simp only [l,x];ring
  have mid : 0 < ε/2 ∧ ε/2 < 1 := ⟨pos,le.trans lt⟩
  have pp (i b) : 0 < ofs ε (exchange (f i) b) ∧ ofs ε (exchange (f i) b) < 1 := by
    unfold ofs;split <;> constructor <;> linarith
  have sig (i v) : if exchange (f i) (S v i) then 0 < det (x T i) (y T i) (w v) else det (x T i) (y T i) (w v) < 0 := by
    have t := s i v (Finset.mem_univ v)
    have d := h i v
    change if exchange (f i) (S v i) then _ else _ at t
    split
    · rw [if_pos ‹_›] at t
      rwa [if_neg t.not_gt] at d
    · rw [if_neg ‹_›] at t
      rwa [if_pos t] at d
  refine ⟨⟨T,ht,x T,y T,l,r,w,spans',fun _ _ => rfl,fun _ _ => rfl,ins,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i v
    have d := h i v
    split at d
    · exact d.ne
    · exact d.ne'
  · intro i b
    refine (cross_iff ht (spans' i) ⟨rfl,rfl⟩).mpr ?_
    rw [dif,dif']
    have o := offsets he (f i)
    cases b
    · simpa [mul_comm] using o
    · simpa [mul_comm] using o
  · intro i
    have rt (s) : (r i s).1 = T := rfl
    rw [right (spans' i) (rt false),right (spans' i) (rt true),dif,dif,mul_mul_mul_comm]
    exact mul_neg_of_pos_of_neg (by positivity) (offsets he (f i))
  · exact fun i v => on_port ht he (spans' i) rfl (ins v) _ (dif i _) (sig i v)
  · refine fun i v => on_left ht he (spans' i) rfl (ins v) (exchange (f i) (S v i)) ?_ (sig i v)
    rw [dif', Bool.not_not]
  · exact fun i j ne => farCross ht mid mid mid mid (sep i j ne)
  · exact fun i j ne b => farCross ht mid mid mid (pp j b) (sep i j ne)
  · exact fun i j ne a b => farCross ht mid mid (pp j _) (pp j b) (sep i j ne)
end MRCN.Girth
