import MRCN.ConvexFour
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace MRCN.Split.Fold
open Finset Graph Lattice
open scoped Classical
variable {X I : Type}

variable [Fintype X] [DecidableEq X]
def switch (a b : X) : Equiv.Perm (Equiv.Perm X) where
  toFun σ := (Equiv.swap a b).trans σ
  invFun σ := (Equiv.swap a b).trans σ
  left_inv σ := by ext; simp
  right_inv σ := by ext; simp

theorem three_pairs {d : X → Pt} {r : X → ℕ} (g : curve r d) (inj : Function.Injective r)
    {x y z w : X} (a : x ≠ y) (b : z ≠ w) (e : separate (x,y) (z,w)) :
    (Fintype.card (Equiv.Perm X) : ℝ) ≤
      3 * ∑ σ : Equiv.Perm X, cr (d (σ x)) (d (σ y)) (d (σ z)) (d (σ w)) := by
  let f := fun σ : Equiv.Perm X => cr (d (σ x)) (d (σ y)) (d (σ z)) (d (σ w))
  have h (σ : Equiv.Perm X) (_ : σ ∈ univ) :
      1 ≤ f σ + f (switch y z σ) + f (switch y w σ) := by
    have p : x ≠ z := e.1
    have q : x ≠ w := e.2.1
    have t := four_points g inj (σ.injective.ne a) (σ.injective.ne b)
      ⟨σ.injective.ne p,σ.injective.ne q,σ.injective.ne e.2.2.1,σ.injective.ne e.2.2.2⟩
    have l : Equiv.swap y z x = x := Equiv.swap_apply_of_ne_of_ne a p
    have u : Equiv.swap y w x = x := Equiv.swap_apply_of_ne_of_ne a q
    have v : Equiv.swap y z w = w := Equiv.swap_apply_of_ne_of_ne (Ne.symm e.2.2.2) b.symm
    have s : Equiv.swap y w z = z := Equiv.swap_apply_of_ne_of_ne (Ne.symm e.2.2.1) b
    simp only [switch,Equiv.coe_fn_mk,Equiv.trans_apply,f,l,u,v,s,
      Equiv.swap_apply_left,Equiv.swap_apply_right]
    rw [cr_rev (d (σ x)) (d (σ w))]
    exact t
  have k := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp (switch y z) f,
    Equiv.sum_comp (switch y w) f,sum_const,card_univ,nsmul_eq_mul,mul_one] at k
  change _ ≤ 3 * ∑ σ, f σ
  linarith only [k]

variable [Fintype I] (G : I → Pair X)
theorem random (g : Graph.Simple G) {d : X → Pt} {r : X → ℕ}
    (c : curve r d) (p : Function.Injective r) :
    (Fintype.card (Equiv.Perm X) : ℝ) * independent G ≤
      3 * ∑ σ : Equiv.Perm X, Precision.crossings G (d ∘ σ) := by
  have h := average G (fun _ => 1) (by simp) separate
    (fun σ : Equiv.Perm X => d ∘ σ) 3 (by norm_num)
    (fun i j e => three_pairs c p (g.1 i) (g.1 j) e)
  have b : total G (fun _ => 1) separate = independent G := by
    simp only [total,one_mul,Hub.counted_pairs]
    ring
  have f (σ : Equiv.Perm X) :
      total G (fun _ => 1) (geom (d ∘ σ)) = Precision.crossings G (d ∘ σ) := by
    rw [total_unit _ _ (geom_law _),counted]
  simp_rw [b,f] at h
  exact h

theorem random_bound (g : Graph.Simple G) {d : X → Pt} {r : X → ℕ}
    (c : curve r d) (p : Function.Injective r) {s : ℝ}
    (h : (∑ σ : Equiv.Perm X, Precision.crossings G (d ∘ σ)) ≤
        (Fintype.card (Equiv.Perm X):ℝ)*s) : (independent G:ℝ)/3 ≤ s := by
  have t : 0 < (Fintype.card (Equiv.Perm X):ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ t
  linarith only [random G g c p,h]
end MRCN.Split.Fold
