import MRCN.Accounts
set_option autoImplicit false
noncomputable section
namespace MRCN.Weighted
open Strip
def longer (x y : Pt) : Pt := (2*y.1-x.1,2*y.2-x.2)

theorem grow {x y u v : Pt} (e : Cross x y u v) : Cross x (longer x y) u v := by
  have scale (w : Pt) : det x (longer x y) w = 2*det x y w := by
    simp [longer,det,join,Form.val];ring
  have eq : det u v (longer x y) = 2*det u v y-det u v x := by
    simp [longer,det,join,Form.val];ring
  constructor
  · rw [scale,scale]; linarith only [e.1]
  · rw [eq]; linarith only [e.2,sq_nonneg (det u v x)]

theorem swap {x y u v : Pt} (e : Cross x y u v) : Cross u v x y := ⟨e.2,e.1⟩

theorem polar {x y u v : Pt} {T : ℝ} (h : spans T x y) (s : u.1 = T) (t : v.1 = T)
    (e : det x y u * det x y v < 0) : Cross x (longer x y) u v := by
  have scale (w : Pt) : det x (longer x y) w = 2*det x y w := by
    simp [longer,det,join,Form.val];ring
  have eq : det u v (longer x y) = -det u v x := by
    simp [longer,det,join,Form.val,s,t,h.2];ring
  have neq : det u v x ≠ 0 := by
    have k : det u v x = det x y v - det x y u := by
      simp [det,join,Form.val,s,t,h.2];ring
    rw [k];rcases diffSide e with w|w <;> linarith
  constructor
  · rw [scale,scale];linarith only [e]
  · rw [eq,mul_neg];exact neg_neg_of_pos (mul_self_pos.mpr neq)

variable {I V : Type} (W : I → Row V)
/-- All cores provisionally end on the right guide, as do both ports. -/
structure Guides where
  T : ℝ
  ht : 0 < T
  x : I → Pt
  y : I → Pt
  r : I → Bool → Pt
  q : V → Pt
  band : ∀ i, spans T (x i) (y i)
  right : ∀ i s, (r i s).1 = T
  insideQ : ∀ v, inside T (q v)
  nz : ∀ i v, det (x i) (y i) (q v) ≠ 0
  pol : ∀ i, det (x i) (y i) (r i false) * det (x i) (y i) (r i true) < 0
  own : ∀ i v, v ∈ (W i).R → Cross (x i) (y i) (q v) (r i ((W i).pos v))
  cores : ∀ i j, i ≠ j → Cross (x i) (y i) (x j) (y j)
  bridges : ∀ i j, i ≠ j → ∀ s, Cross (x i) (y i) (x j) (r j s)

variable {W} (g : Guides W)
def drawing : Node I V → Pt
  | .inl v => g.q v
  | .inr (i,.inl false) => g.x i
  | .inr (i,.inl true) => longer (g.x i) (g.y i)
  | .inr (i,.inr s) => g.r i s

theorem own_pass (i : I) : Pass (W i) g.q (g.r i) (g.x i) (longer (g.x i) (g.y i)) :=
  ⟨polar (g.band i) (g.right i _) (g.right i _) (g.pol i),fun v hv => grow (g.own i v hv)⟩

theorem one {i j : I} (e : i ≠ j) (v : V) (s : Bool) :
    cr (g.x i) (longer (g.x i) (g.y i)) (g.q v) (g.x j) +
    cr (g.x i) (longer (g.x i) (g.y i)) (g.q v) (g.r j s) = 1 := by
  have k := g.bridges i j e s
  have u := one_leg g.ht (g.band i) ⟨(g.band j).1,g.right j s⟩ k (g.insideQ v) (g.nz i v)
  have m (t : Pt) : cr (g.x i) (g.y i) (g.q v) t ≤
      cr (g.x i) (longer (g.x i) (g.y i)) (g.q v) t := by
    unfold cr mark
    split
    · rw [if_pos (grow ‹_›)]
    · exact mark_nn _
  exact le_antisymm (leg (grow k)) (u ▸ add_le_add (m (g.x j)) (m (g.r j s)))
end MRCN.Weighted
