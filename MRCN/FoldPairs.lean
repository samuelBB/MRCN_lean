import MRCN.FoldSigns
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace MRCN.Split.Fold
open Finset Graph Lattice
open scoped Classical
variable {X I : Type}

def flip (y : X) (b : X → Bool) : X → Bool := fun x => if x = y then !(b x) else b x
def toggle (y : X) : Equiv.Perm (X → Bool) :=
  Function.Involutive.toPerm (flip y) (by
    intro b
    funext x
    by_cases e : x = y <;> simp [flip,e])

variable [Fintype X]
theorem fair (y z : X) (ne : y ≠ z) (p : (X → Bool) → Prop)
    (h : ∀ b c, (b y = b z ↔ c y ≠ c z) → p b ∨ p c) :
    (Fintype.card (X → Bool) : ℝ) ≤ 2 * ∑ b, mark (p b) := by
  have eq (b : X → Bool) : b y = b z ↔ toggle y b y ≠ toggle y b z := by
    change _ ↔ flip y b y ≠ flip y b z
    simp [flip,ne.symm]
  have l (b : X → Bool) (_ : b ∈ univ) : (1:ℝ) ≤ mark (p b) + mark (p (toggle y b)) := by
    rcases h b (toggle y b) (eq b) with a|a
    · simpa [a,mark] using mark_nn (p (toggle y b))
    · simpa [a,mark] using mark_nn (p b)
  have t := sum_le_sum l
  rw [sum_add_distrib,Equiv.sum_comp (toggle y) (fun b => mark (p b))] at t
  simpa [two_mul] using t

def Half (D : (X → Bool) → X → Pt) (x y z w : X) :=
  (Fintype.card (X → Bool) : ℝ) ≤ 2 * ∑ b, mark (geom (D b) (x,y) (z,w))

variable {D : (X → Bool) → X → Pt} {x y z w : X}
theorem Half.symm (h : Half D x y z w) : Half D z w x y := by
  simpa only [Half,geom,Cross,and_comm] using h
theorem Half.rev (h : Half D x y z w) : Half D x y w z := by
  have e (b) : geom (D b) (x,y) (z,w) ↔ geom (D b) (x,y) (w,z) :=
    ⟨fun t => reverse t,fun t => reverse t⟩
  unfold Half at *
  simp_rw [e] at h
  exact h

variable {r : X → ℕ} (g : ∀ b, curve (key r b) (D b))
include g in
theorem two_cases (a : r x < r y) (c : r y < r z) (e : r z < r w) :
    Half D x z y w ∧ Half D x w y z := by
  have ne : y ≠ z := fun t => c.ne (congrArg r t)
  constructor
  · apply fair y z ne
    intro b f t
    by_cases h : b y = b z
    · exact Or.inl ((middle_pairs r b (g b) a c e).1 h)
    · exact Or.inr ((middle_pairs r f (g f) a c e).1 (not_not.mp (mt t.mpr h)))
  · apply fair y z ne
    intro b f t
    by_cases h : b y = b z
    · exact Or.inr ((middle_pairs r f (g f) a c e).2 (t.mp h))
    · exact Or.inl ((middle_pairs r b (g b) a c e).2 h)

include g in
theorem oriented (a : r x < r y) (c : r z < r w) (u : r x ≠ r z)
    (v : r y ≠ r w) (l : r x < r w) (k : r z < r y) : Half D x y z w := by
  rcases lt_or_gt_of_ne u with h|h <;> rcases lt_or_gt_of_ne v with p|p
  · exact (two_cases g h k p).1
  · exact (two_cases g h c p).2
  · exact (two_cases g h a p).2.symm
  · exact (two_cases g h l p).1.symm

include g in
theorem pair_half {T : Test X} (s : Sweeps r T) (e f : Pair X) (h : T e f) :
    Half D e.1 e.2 f.1 f.2 := by
  obtain ⟨⟨u,v,w,z⟩,a,c,l,k⟩ := s.2 e f h
  have t := s.1
  have ua := t.ne u
  have va := t.ne v
  have wa := t.ne w
  have za := t.ne z
  unfold before at l k
  rcases lt_or_gt_of_ne (t.ne a) with b|b <;> rcases lt_or_gt_of_ne (t.ne c) with d|d
  · exact oriented g b d ua za (by omega) (by omega)
  · exact (oriented g b d va wa (by omega) (by omega)).rev
  · exact (oriented g b d wa va (by omega) (by omega)).symm.rev.symm
  · exact (oriented g b d za ua (by omega) (by omega)).rev.symm.rev.symm
end MRCN.Split.Fold
