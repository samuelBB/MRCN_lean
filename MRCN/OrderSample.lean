import MRCN.RoundArea
import MRCN.AllBands
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace MRCN.Sample
open Lattice Strip
variable {V : Type} [Fintype V] (d : V → Pt)

abbrev Triples := {t : V × V × V // 0 < det (d t.1) (d t.2.1) (d t.2.2)}

def prebits (N : ℕ) := 7+2*exponent (2*N)

theorem order_sample :
    ∃ y : V → Pt, (∀ i, Integral (y i) ∧ Box (2^prebits (Fintype.card V)) (y i)) ∧
      Preserves d y := by
  classical
  let n := 2*Fintype.card V
  let P (e : Triples d) := turn e.val.1 e.val.2.1 e.val.2.2
  let f (e : Triples d) := det (d e.val.1) (d e.val.2.1) (d e.val.2.2)
  have u : Fintype.card (Vars V) ≤ n := by simp [Vars,n,two_mul]
  have v : Fintype.card (Triples d) ≤ n^3 := by
    apply le_trans (Fintype.card_subtype_le _)
    rw [Fintype.card_prod,Fintype.card_prod]
    have h : Fintype.card V ≤ n := by unfold n;omega
    simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using Nat.pow_le_pow_left h 3
  obtain ⟨t,_,ht,a⟩ := pick (both (P:=fun t => 1 < t) ⟨1,fun _ h => h⟩
    (allLarge fun e : Triples d => dominate (show 0 < f e from e.property) 1))
  let w : Vars V → ℝ := Sum.elim (fun i => t*(d i).1) (fun i => t*(d i).2)
  have unit (e) : 1 ≤ (P e).eval w := by
    have l := a e
    have eq : (P e).eval w = t*(t*f e) := by
      simp only [P,turn,f,det,point,join,Form.val,w,Sum.elim_inl,Sum.elim_inr];ring
    rw [eq]
    exact one_le_mul_of_one_le_of_one_le ht.le l.le
  obtain ⟨z,b,g⟩ := sample P u v w unit
  let H := (2:ℝ)^exponent n
  let D := 64*H
  let y := point (rounded D ∘ z)
  have hp : 1 ≤ H := one_le_pow₀ (by norm_num)
  have dp : 0 ≤ D := by unfold D;linarith
  have size (i) : |rounded D (z i)| ≤ (2:ℝ)^prebits (Fintype.card V) := by
    have e : (2:ℝ)^prebits (Fintype.card V) = 128*H^2 := by
      unfold prebits H n
      rw [pow_add,mul_comm 2 (exponent _),pow_mul];norm_num
    rw [e]
    apply (coord_size dp (b i)).trans
    change 1+64*H*H ≤ _
    linarith only [one_le_pow₀ (n:=2) hp]
  have keeps (i j k) (p : 0 < det (d i) (d j) (d k)) : 0 < det (y i) (y j) (y k) :=
    round_area hp (show D = 64*H from rfl) b i j k (g ⟨(i,j,k),p⟩)
  refine ⟨y,fun i => ⟨⟨_,_,rfl⟩,size _,size _⟩,fun i j k => ⟨keeps i j k,?_⟩⟩
  intro e
  rw [det_swap] at e ⊢
  exact neg_neg_of_pos (keeps j i k (neg_neg_iff_pos.mp e))
end MRCN.Sample
