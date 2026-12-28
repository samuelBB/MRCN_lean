import MRCN.Recovery
import MRCN.Square
import MRCN.Gate
set_option autoImplicit false
noncomputable section

/- Last paragraph of Appendix A's span argument. The axis has an arbitrary
   affine parameter: a and b need not be rational, nor do any of the four
   arithmetic points. Only interval endpoints have to be support meets. -/
namespace MRCN.Envelopes
open Gate Height Bypass
variable {a b : Pt} {H : ℝ}

theorem length_on_axis (a b : Pt) {s t : ℝ} (h : s ≤ t) :
    len (mix a b t) (mix a b s) = (t-s)*len b a := by
  have e : ((mix a b t).1 - (mix a b s).1)^2 + ((mix a b t).2 - (mix a b s).2)^2 =
      (t-s)^2 * ((b.1-a.1)^2 + (b.2-a.2)^2) := by
    simp only [mix]; ring
  unfold len
  rw [e,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (sub_nonneg.mpr h)]

/-- Only endpoints are required for the inequalities. No claim is made
about the arithmetic point itself being a line intersection. -/
structure Band (H : ℝ) (a b : Pt) (x : ℝ) where
  lo : ℝ
  hi : ℝ
  below : lo ≤ x
  above : x ≤ hi
  leftEnd : meet H (mix a b lo)
  rightEnd : meet H (mix a b hi)

theorem ratio {r s t u : ℝ} (axis : 0 < len b a) (rs : r ≤ s) (tu : t < u)
    (hr : meet H (mix a b r)) (hs : meet H (mix a b s))
    (ht : meet H (mix a b t)) (hu : meet H (mix a b u)) :
    Ratio H ((s-r)/(u-t)) := by
  refine ⟨_,_,_,_,hs,hr,hu,ht,?_,?_⟩
  · intro he
    have e := length_on_axis a b tu.le
    rw [he] at e
    have pos := mul_pos (sub_pos.mpr tu) axis
    rw [← e] at pos
    simp [len] at pos
  · rw [length_on_axis a b rs,length_on_axis a b tu.le,mul_div_mul_right _ _ axis.ne']

theorem quotient {r s t u R S T U : ℝ} (rs : r ≤ s) (lr : R ≤ r) (us : s ≤ S)
    (tu : T < U) (lt' : t ≤ T) (uu : U ≤ u) :
    (s-r)/(u-t) ≤ (S-R)/(U-T) := by
  exact (div_le_div_of_nonneg_left (sub_nonneg.mpr rs) (sub_pos.mpr tu)
    (sub_le_sub uu lt')).trans (div_le_div_of_nonneg_right (sub_le_sub us lr)
      (sub_pos.mpr tu).le)

/-- The cut between 0 and 1, and the high cut, provide both positive
denominators. No separation of the two middle intervals is needed. -/
theorem envelope {o p x i : ℝ} (axis : 0 < len b a)
    (O : Band H a b o) (P : Band H a b p) (X : Band H a b x) (I : Band H a b i)
    (c01 : O.hi < P.lo) (hi : X.hi < I.lo) (px : p ≤ x) :
    ∃ u v, Ratio H u ∧ Ratio H v ∧ Projective.axis o p i x ≤ u*v := by
  have op := (O.above.trans_lt c01).trans_le P.below
  have xi := (X.above.trans_lt hi).trans_le I.below
  have ox := op.le.trans px
  have pi' := px.trans xi.le
  have r := ratio axis (O.below.trans (ox.trans X.above)) hi
    O.leftEnd X.rightEnd X.rightEnd I.leftEnd
  have s := ratio axis (P.below.trans (pi'.trans I.above)) c01
    P.leftEnd I.rightEnd O.rightEnd P.leftEnd
  exact ⟨_,_,r,s,mul_le_mul
    (quotient ox O.below X.above hi X.above I.below)
    (quotient pi' P.below I.above c01 O.above P.below)
    (div_nonneg (sub_nonneg.mpr pi') (sub_nonneg.mpr op.le)) (ratio_bound r).1⟩

/-- A cut has the same orientation at any two negative-to-positive
transitions on this axis. -/
theorem cut_gap {u v : ℝ} (U : Band H a b u) (V : Band H a b v) (uv : u < v)
    (f : Form) (neg : f.val (mix a b u) < 0) (pos : 0 < f.val (mix a b v))
    (left : f.val (mix a b U.hi) < 0) (right : 0 < f.val (mix a b V.lo)) :
    U.hi < V.lo := by
  rw [affine] at neg pos left right
  have slope : 0 < f.val b - f.val a := by
    apply pos_of_mul_pos_right _ (sub_pos.mpr uv).le
    linarith only [neg,pos]
  exact sub_pos.mp (pos_of_mul_pos_left (b:=f.val b - f.val a)
    (by linarith only [left,right]) slope.le)

/-- The local information still needed from the four blocks. The same
two cuts are tested on the chosen points and the facing endpoints. -/
structure Terminal (H value : ℝ) where
  a : Pt
  b : Pt
  axis : 0 < len b a
  o : ℝ
  p : ℝ
  x : ℝ
  i : ℝ
  op : o < p
  px : p ≤ x
  xi : x < i
  O : Band H a b o
  P : Band H a b p
  X : Band H a b x
  I : Band H a b i
  low : Form
  high : Form
  loNeg : low.val (mix a b o) < 0
  loPos : 0 < low.val (mix a b p)
  loLeft : low.val (mix a b O.hi) < 0
  loRight : 0 < low.val (mix a b P.lo)
  hiNeg : high.val (mix a b x) < 0
  hiPos : 0 < high.val (mix a b i)
  hiLeft : high.val (mix a b X.hi) < 0
  hiRight : 0 < high.val (mix a b I.lo)
  coordinate : value = Projective.axis o p i x

theorem terminal_bound {value : ℝ} (t : Terminal H value) :
    ∃ u v, Ratio H u ∧ Ratio H v ∧ value ≤ u*v := by
  rw [t.coordinate]
  exact envelope t.axis t.O t.P t.X t.I
    (cut_gap t.O t.P t.op t.low t.loNeg t.loPos t.loLeft t.loRight)
    (cut_gap t.X t.I t.xi t.high t.hiNeg t.hiPos t.hiLeft t.hiRight) t.px

variable {I V : Type} [Fintype I] (W : I → Row V) (z : V → Pt) (p m : V)
  (h : ℕ) (owner : I → Option ℕ)

def AxisData (H : ℝ) := ∃ x : ℕ → ℝ,
  Squares h (deleted W z p m owner) x ∧ 2 < x 0 ∧ Nonempty (Terminal H (x (last h)))

theorem to_recovered (data : AxisData W z p m h owner H) :
    Recovered W z p m h owner H := by
  obtain ⟨x,sq,gt,⟨t⟩⟩ := data
  obtain ⟨u,v,hu,hv,e⟩ := terminal_bound t
  exact ⟨x,u,v,sq,gt,hu,hv,e⟩

theorem precision_from_axis (B : ℝ) (bdef : B = budget (readers W)) (hb : 0 < B)
    (hf : Fits W) (pr : Priced W h owner B) (threshold : target W - B ≤ score W z p m)
    (bits : ℕ) (recovery :
      (∀ i, owner i = none → Good (W i) z p m) →
      16*loss h (deleted W z p m owner) ≤ 2^h → AxisData W z p m h owner (2^bits)) :
    2^((7*2^h)/8) < 22+48*bits :=
  finite_precision W z p m h owner B bdef hb hf pr threshold bits
    fun prot low => to_recovered W z p m h owner (recovery prot low)
end MRCN.Envelopes
