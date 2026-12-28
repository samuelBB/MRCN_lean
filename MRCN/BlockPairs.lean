import MRCN.BlockOrder
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace MRCN.Split.Block
open Finset Fold
open scoped Classical
variable {X I : Type} [Fintype X] {k : ℕ} (c : X → Fin k)

structure Quad (x y z w : X) : Prop where
  a : x ≠ y
  b : z ≠ w
  p : x ≠ z
  q : x ≠ w
  u : y ≠ z
  v : y ≠ w

variable {x y z w : X}
omit [Fintype X] in
theorem Quad.left (h : Quad x y z w) : Quad y x z w :=
  ⟨h.a.symm,h.b,h.u,h.v,h.p,h.q⟩
omit [Fintype X] in
theorem Quad.right (h : Quad x y z w) : Quad x y w z :=
  ⟨h.a,h.b.symm,h.q,h.p,h.v,h.u⟩
omit [Fintype X] in
theorem Quad.swap (h : Quad x y z w) : Quad z w x y :=
  ⟨h.b,h.a,h.p.symm,h.u.symm,h.q.symm,h.v.symm⟩

def avg (x y z w : X) := mass c x y z w / (Fintype.card (Equiv.Perm X):ℝ)

theorem triangle (h : Quad x y z w) :
    1 ≤ avg c x y z w + avg c x z y w + avg c x w y z := by
  have p : (0:ℝ) < Fintype.card (Equiv.Perm X) := by exact_mod_cast Fintype.card_pos
  unfold avg
  rw [← add_div,← add_div,le_div_iff₀ p,one_mul]
  have a := sum_le_sum (s:=univ) fun σ _ => four_points (parabolic (slot c σ))
    (distinct c σ) h.a h.b ⟨h.p,h.q,h.u,h.v⟩
  simpa only [tri,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,mass,draw] using a

theorem half (h : Quad x y z w) (t : c y = c z) (a : c x ≠ c y) (b : c z ≠ c w) :
    1/2 ≤ avg c x y z w := by
  have s := triangle c h
  have f : mass c x w y z = 0 := (sym c _ _ _ _).trans
    (zero c h.u t a.symm (t.symm ▸ b))
  unfold avg at *
  rw [← exchange c h.a h.p h.v.symm h.b.symm t,f,zero_div] at s
  linarith

theorem third (h : Quad x y z w) (t : c y = c z) (b : c z = c w) :
    1/3 ≤ avg c x y z w := by
  have s := triangle c h
  have e : mass c x y z w = mass c x w y z := by
    rw [rev c x y z w]
    exact exchange c h.a h.q h.u.symm h.b (t.trans b)
  unfold avg at *
  rw [← exchange c h.a h.p h.v.symm h.b.symm t,← e] at s
  linarith

/-- Two bichromatic pairs that share a color cross with probability at least one half. -/
theorem split_share (h : Quad x y z w) (a : c x ≠ c y) (b : c z ≠ c w)
    (e : c y = c z ∨ c y = c w ∨ c x = c z ∨ c x = c w) : 1/2 ≤ avg c x y z w := by
  rcases e with e|e|e|e
  · exact half c h e a b
  · unfold avg
    rw [rev]
    exact half c h.right e a b.symm
  · unfold avg
    rw [flip]
    exact half c h.left e a.symm b
  · unfold avg
    rw [flip,rev]
    exact half c h.left.right e a.symm b.symm

theorem shared (h : Quad x y z w) (a : c x = c y) (b : c x = c z ∨ c x = c w) :
    1/3 ≤ avg c x y z w := by
  unfold avg
  rw [sym]
  rcases b with b|b
  · rw [flip]
    exact third c h.swap.left b.symm a
  · exact third c h.swap b.symm a
end MRCN.Split.Block
