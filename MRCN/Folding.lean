import MRCN.FoldPairs
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace MRCN.Split.Fold
open Finset Graph Lattice
open scoped Classical
variable {X I : Type}

variable [Fintype X]
theorem realize_order (r : X → ℕ) :
    ∃ d : X → Pt, Generic d ∧ curve r d := by
  obtain ⟨y,g,p,_⟩ := Sample.universal (parabola r)
  exact ⟨y,g,fun a b c u v => (p a b c).1 (parabolic r a b c u v)⟩

variable {X : Type} [Fintype I] (G : I → Pair X)
def total (w : I → ℝ) (T : Test X) :=
  (∑ i, ∑ j, w i*w j*mark (T (G i) (G j))) / 2

theorem total_weight (w : I → ℕ) (d : X → Pt) :
    total G (fun i => w i) (geom d) = Weighted.score G w d := by
  simp only [total,Weighted.score,proper_iff,geom]

theorem total_unit (T : Test X) (a : Law T) :
    total G (fun _ => 1) T = score G T := by
  have e (p : Prop) : mark p = (tick p : ℝ) := by by_cases h : p <;> simp [mark,tick,h]
  have t := congrArg Nat.cast (α:=ℕ) (β:=ℝ) (double G a)
  push_cast at t
  simp only [total,one_mul,e]
  linarith

theorem average {B : Type} [Fintype B] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (T : Test X) (D : B → X → Pt) (k : ℝ) (hk : 0 ≤ k)
    (h : ∀ i j, T (G i) (G j) →
      (Fintype.card B : ℝ) ≤ k * ∑ b, mark (geom (D b) (G i) (G j))) :
    (Fintype.card B : ℝ) * total G w T ≤ k * ∑ b, total G w (geom (D b)) := by
  let f (b : B) (i j : I) := w i*w j*mark (geom (D b) (G i) (G j))
  have ex : (∑ b, ∑ i, ∑ j, f b i j) = ∑ i, ∑ j, ∑ b, f b i j := by
    rw [sum_comm];exact sum_congr rfl fun i _ => sum_comm
  unfold total
  rw [← sum_div,← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  dsimp [f] at ex
  rw [ex]
  simp only [mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  have p := mul_nonneg (hw i) (hw j)
  rw [← mul_sum,← mul_sum]
  by_cases t : T (G i) (G j)
  · have l := mul_le_mul_of_nonneg_left (h i j t) p
    simp only [mark,t,if_true,mul_one] at *
    linarith only [l]
  · rw [show mark (T (G i) (G j)) = 0 from if_neg t,mul_zero,mul_zero]
    exact mul_nonneg hk (mul_nonneg p (sum_nonneg fun _ _ => mark_nn _))

theorem choose_good {B : Type} [Fintype B] [Nonempty B] {s k : ℝ} (f : B → ℝ)
    (a : (Fintype.card B : ℝ)*s ≤ k*∑ b, f b) : ∃ b, s ≤ k*f b := by
  by_contra! h
  have t := sum_lt_sum_of_nonempty (univ_nonempty (α:=B)) (fun b _ => h b)
  rw [← mul_sum,sum_const,card_univ,nsmul_eq_mul] at t
  exact t.not_ge a

theorem folding [Fintype X] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    {r : X → ℕ} {T : Test X} (s : Sweeps r T) :
    ∃ d : X → Pt, Generic d ∧ (∃ q, Function.Injective q ∧ curve q d) ∧
      total G w T ≤ 2 * total G w (geom d) := by
  choose D g c using fun b => realize_order (key r b)
  have a := average G w hw T D 2 (by norm_num) (fun i j => pair_half c s (G i) (G j))
  obtain ⟨b,l⟩ := choose_good (fun b => total G w (geom (D b))) a
  exact ⟨D b,g b,⟨_,key_inj r b s.1,c b⟩,l⟩

theorem straight_weighted [Fintype X] (w : I → ℕ) (d : X → Pt) :
    ∃ y : X → Pt, Generic y ∧ (∃ q, Function.Injective q ∧ curve q y) ∧
      Weighted.score G w d ≤ 2 * Weighted.score G w y := by
  simp_rw [← total_weight]
  exact folding G _ (fun _ => Nat.cast_nonneg _) (straight_sweep d)

theorem half_opt [Fintype X] : opt straight G ≤ 2 * opt convex G := by
  obtain ⟨_,⟨d,_,rfl⟩,e⟩ := attained straight G
  obtain ⟨y,g,t,a⟩ := folding G (fun _ => 1) (by simp) (straight_sweep d)
  rw [total_unit _ _ (geom_law d),total_unit _ _ (geom_law y),e] at a
  have l := le_opt convex G (R:=geom y) ⟨y,⟨g,t⟩,rfl⟩
  exact (show opt straight G ≤ 2*score G (geom y) by exact_mod_cast a).trans (Nat.mul_le_mul_left _ l)
end MRCN.Split.Fold
