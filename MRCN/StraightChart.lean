import MRCN.XMonoChart
import MRCN.Generic

/-! # Straight supports for generic configurations
For every finite generic placement, build a uniform XMono chart with the
same signs. This supplies the lower witness in Theorem 3.7 for every simple graph.
Diagonal inputs reuse an incident support whenever another vertex exists.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace MRCN.Split.Pseudolinear
open Lattice

namespace StraightChart
variable {X : Type} [Fintype X] {d : X → Pt}

private def partner (a b : X) : X := by
  classical
  exact if a = b then (if h : ∃ c, a ≠ c then h.choose else a) else b

private theorem ordinary {a b : X} (ne : a ≠ b) : partner a b = b := by
  simp [partner,ne]

private theorem different [Nontrivial X] (a b : X) : a ≠ partner a b := by
  by_cases h : a = b
  · have t : ∃ c, a ≠ c := exists_ne a |>.imp (fun _ w => w.symm)
    unfold partner
    rw [if_pos h,dif_pos t]
    exact t.choose_spec
  rw [ordinary h]
  exact h

private def support (d : X → Pt) (e : Pair X) : C(ℝ,ℝ) :=
  ⟨level (d e.1) (d (partner e.1 e.2)),by unfold level; fun_prop⟩

private theorem reverse {p q : Pt} (h : p.1 ≠ q.1) (x : ℝ) :
    level p q x = level q p x := by
  unfold level
  rw [Lattice.swap q]
  linarith [delta h]

variable (g : Generic d)
include g in
private theorem ordered [Nontrivial X] (e : Pair X) :
    ∃ i j, tag i < tag j ∧ ∀ x, support d e x = level (d i) (d j) x := by
  have ne := different e.1 e.2
  rcases lt_or_gt_of_ne (show tag e.1 ≠ tag (partner e.1 e.2) from fun h => ne (tags h)) with h|h
  · exact ⟨_,_,h,fun _ => rfl⟩
  · exact ⟨_,_,h,fun x => reverse (g.distinct.ne ne) x⟩

include g in
private theorem affine {e f : Pair X} (hne : support d e ≠ support d f) :
    ∃ m b : ℝ, m ≠ 0 ∧ ∀ x, support d f x - support d e x = m*x + b := by
  rcases subsingleton_or_nontrivial X with h|h
  · exact (hne (congrArg (support d) (Subsingleton.elim e f))).elim
  obtain ⟨i,j,ij,u⟩ := ordered g e
  obtain ⟨k,l,kl,v⟩ := ordered g f
  have ne : k ≠ i ∨ l ≠ j := by
    by_contra! q
    apply hne
    ext x
    rw [u,v,q.1,q.2]
  refine ⟨_,support d f 0 - support d e 0,sub_ne_zero.mpr (g.nonparallel k l i j kl ij ne),?_⟩
  intro x
  rw [u,v,u,v]
  unfold level
  ring

def model : XMono X where
  pt := d
  x_inj := g.distinct
  fn := support d
  swap := by
    rintro ⟨a,b⟩
    by_cases h : a = b
    · subst b
      rfl
    ext x
    simp only [support,ContinuousMap.coe_mk,Prod.fst_swap,Prod.snd_swap,ordinary h,ordinary (Ne.symm h)]
    exact reverse (g.distinct.ne (Ne.symm h)) x
  through e := by simp [support,level]
  meet e f ne := by
    obtain ⟨m,b,n,w⟩ := affine g ne
    refine ⟨-b / m,Eq.symm (sub_eq_zero.mp ?_)⟩
    rw [w,mul_div_cancel₀ _ n,neg_add_cancel]
  mono e f ne := by
    obtain ⟨m,b,n,w⟩ := affine g ne
    rcases lt_or_gt_of_ne n with h|h
    · right
      intro x y xy
      simp only [w]
      exact add_lt_add_right (mul_lt_mul_of_neg_left xy h) _
    · left
      intro x y xy
      simp only [w]
      exact add_lt_add_right (mul_lt_mul_of_pos_left xy h) _

theorem determinant {a b : X} (h : a ≠ b) (c : X) :
    det (d a) (d b) (d c) =
      ((d b).1 - (d a).1) * ((model g).chart.side (a,b) ((model g).chart.vertex c)) := by
  change det (d a) (d b) (d c) = _ * ((d c).2 - support d (a,b) (d c).1)
  simp only [support,ContinuousMap.coe_mk,ordinary h,level,det,join,Form.val]
  linear_combination ((d a).1 - (d c).1) * delta (p:=d a) (q:=d b) (g.distinct.ne h)

theorem uniform : (model g).chart.Uniform := by
  intro a b c nd z
  simp at nd
  apply g.gp.2 a b c nd.1.1 nd.2 nd.1.2
  rw [determinant g nd.1.1,z,mul_zero]

theorem compatible : (model g).chart.Compatible (Turns.euclidean g.gp) := by
  intro a b
  refine ⟨signBit ((d b).1 - (d a).1),?_⟩
  intro c nd hz
  simp at nd
  rw [bit_mul (sub_ne_zero.mpr (g.distinct.ne (Ne.symm nd.1.1))) hz,← determinant g nd.1.1]
  rfl

theorem realizes {I : Type} (G : I → Pair X) (simple : Graph.Simple G) :
    Represents G (drawn G) (Turns.euclidean g.gp) :=
  represents G simple _ (model g) (compatible g) (uniform g)

end StraightChart
end MRCN.Split.Pseudolinear
