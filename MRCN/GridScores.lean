import MRCN.PolynomialGrid
set_option autoImplicit false
noncomputable section
namespace MRCN.Lattice
open Graph Finset
variable {X E : Type} {d y : X → Pt}

theorem Preserves.proper (s : Preserves d y) (i j k l : X)
    (e : Proper (d i) (d j) (d k) (d l)) : Proper (y i) (y j) (y k) (y l) := by
  rw [proper_iff] at e ⊢
  exact ⟨keep (s i j k) (s i j l) e.1,keep (s k l i) (s k l j) e.2⟩

theorem Preserves.pair (s : Preserves d y) (i j k l : X) :
    mark (Proper (d i) (d j) (d k) (d l)) ≤ mark (Proper (y i) (y j) (y k) (y l)) := by
  unfold mark
  split
  · rw [if_pos (s.proper i j k l ‹_›)]
  · exact mark_nn _

variable [Fintype E]
theorem Preserves.scores (s : Preserves d y) (G : E → X × X) (w : E → ℕ) :
    Precision.crossings G d ≤ Precision.crossings G y ∧
    Weighted.score G w d ≤ Weighted.score G w y := by
  constructor
  · exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => sum_le_sum fun j _ =>
      s.pair (G i).1 (G i).2 (G j).1 (G j).2) (by norm_num)
  · exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (s.pair (G i).1 (G i).2 (G j).1 (G j).2)
        (show (0:ℝ) ≤ (w i:ℝ)*w j by positivity)) (by norm_num)

theorem budget {h N b L : ℕ} (a : h ≤ 2^b) (c : N ≤ 2^L) :
    42*(h:ℝ)^2*(N:ℝ)^5 ≤ (2:ℝ)^(6+2*b+5*L) := by
  have p : (h:ℝ) ≤ (2:ℝ)^b := by exact_mod_cast a
  have q : (N:ℝ) ≤ (2:ℝ)^L := by exact_mod_cast c
  rw [pow_add,pow_add,mul_comm 2 b,mul_comm 5 L,pow_mul,pow_mul]
  gcongr
  norm_num

theorem as_grid {bits : ℕ} {p : Pt} (ip : Integral p) (bp : Box (2^bits) p) :
    Height.small (2^bits) p.1 ∧ Height.small (2^bits) p.2 := by
  obtain ⟨x,y,rfl⟩ := ip
  have u : |((1:ℤ):ℝ)| ≤ 2^bits := by simpa using (one_le_pow₀ (n:=bits) (show (1:ℝ) ≤ 2 by norm_num))
  exact ⟨⟨x,1,by decide,bp.1,u,by simp⟩,⟨y,1,by decide,bp.2,u,by simp⟩⟩

/-- A single placement works for all edge lists and weights at once. -/
theorem grid_scores [Fintype X] (d : X → Pt) (h b L : ℕ) (hn : 1 ≤ h)
    (hp : h ≤ 2^b) (pos : 1 ≤ Fintype.card X) (np : Fintype.card X ≤ 2^L)
    (ints : ∀ i, Integral (d i)) (box : ∀ i, Box h (d i)) :
    ∃ y : X → Pt, Generic y ∧ (∀ i, Integral (y i)) ∧ Record.Grid y (6+2*b+5*L) ∧
      ∀ (A : Type) [Fintype A] (G : A → X × X) (w : A → ℕ),
        Precision.crossings G d ≤ Precision.crossings G y ∧
        Weighted.score G w d ≤ Weighted.score G w y := by
  obtain ⟨y,g,m,s⟩ := grid d h hn pos ints box
  refine ⟨y,g,fun i => (m i).1,?_,fun _ _ G w => s.scores G w⟩
  intro i
  obtain ⟨ip,x,z⟩ := m i
  exact as_grid ip ⟨x.trans (budget hp np),z.trans (budget hp np)⟩
end MRCN.Lattice
