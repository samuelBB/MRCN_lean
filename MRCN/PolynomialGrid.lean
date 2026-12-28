import MRCN.Horizontal
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace MRCN.Lattice
variable {X : Type} [Fintype X]

def Preserves (d y : X → Pt) := ∀ i j k,
  Graph.Same (det (d i) (d j) (d k)) (det (y i) (y j) (y k))

/-- A form of Lemma B.1 with larger coordinates that also avoids equal
abscissas, parallel lines and triple points. Even coincident preliminary
points are allowed. Every strict orientation survives. -/
theorem grid (d : X → Pt) (h : ℕ) (hn : 1 ≤ h) (pos : 1 ≤ Fintype.card X)
    (ints : ∀ i, Integral (d i)) (box : ∀ i, Box h (d i)) :
    ∃ y : X → Pt, Generic y ∧
      (∀ i, Integral (y i) ∧ Box (42*(h:ℝ)^2*(Fintype.card X:ℝ)^5) (y i)) ∧
      Preserves d y := by
  let N := Fintype.card X
  change 1 ≤ N at pos
  let S := 2*N^5
  have ns : N ≤ S := by
    have u := Nat.pow_le_pow_right pos (show 1 ≤ 5 by decide)
    rw [pow_one] at u
    unfold S;omega
  have ws : width N ≤ S := by
    have u := Nat.pow_le_pow_right pos (show 3 ≤ 5 by decide)
    unfold width S;omega
  have hh : (1:ℝ) ≤ h := by exact_mod_cast hn
  have sp : (0:ℝ) < S := by exact_mod_cast (show 0 < S from lt_of_lt_of_le pos ns)
  obtain ⟨st,large,scale⟩ := larger hh sp
  let t : ℝ := 20*h*S
  let base (i : X) : Pt := (t*(d i).1+tag i,t*(d i).2)
  obtain ⟨z,small,safe⟩ := search base N
  let p (i : X) : Pt := (tag i,z i)
  have mag (i : X) : Box S (p i) := by
    simp only [Box,p, Nat.abs_cast]
    exact ⟨Nat.cast_le.mpr ((Fintype.equivFin X i).isLt.le.trans ns),
      Nat.cast_le.mpr ((small i).trans ws)⟩
  have ok : Good (draw base z) :=
    ⟨horizontal d ints ((Nat.cast_le.mpr ns).trans_lt st),fun i => safe i (Fintype.equivFin X i).isLt⟩
  refine ⟨fun i => bump t (d i) (p i),ok.generic,?_,?_⟩
  · intro i
    have ip : Integral (p i) := ⟨tag i,z i,by simp [p]⟩
    refine ⟨integer h S (ints i) ip,?_⟩
    have e : 42*(h:ℝ)^2*(Fintype.card X:ℝ)^5 = 21*(h:ℝ)^2*S := by
      simp only [S,N,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow];ring
    rw [e]
    exact moved hh sp (box i) (mag i)
  intro i j k
  exact sign (sp.trans st) large scale (ints i) (ints j) (ints k)
    (box i) (box j) (box k) (mag i) (mag j) (mag k)
end MRCN.Lattice
