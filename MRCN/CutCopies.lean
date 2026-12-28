import MRCN.CubicTransfer
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace MRCN.Split.Chain
open Finset Band
open scoped Classical
variable {V I : Type} (G : I → Pair V)

variable (n : ℕ)

def copies (a : Fin n × I) : Pair (Fin n × V) :=
  ((a.1,(G a.2).1),(a.1,(G a.2).2))

theorem copies_simple (g : Graph.Simple G) : Graph.Simple (copies G n) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨i,j⟩ e
    exact g.1 j (congrArg Prod.snd e)
  · rintro ⟨i,j⟩ ⟨k,l⟩ e
    simp [copies] at e
    exact Prod.ext e.1.1 (g.2.1 (Prod.ext e.1.2 e.2.2))
  · rintro ⟨i,j⟩ ⟨k,l⟩ e
    simp [copies] at e
    exact g.2.2 j l (Prod.ext e.1.2 e.2.2)

variable [Fintype I]
theorem copies_degree (v : Fin n × V) : degree (copies G n) v = degree G v.2 := by
  rcases v with ⟨a,x⟩
  rw [degree,Fintype.sum_prod_type,Fintype.sum_eq_single a]
  · simp [copies,degree,touches]
  · intro i h
    simp [copies,touches,h,off]

theorem copies_cut (u : Fin n × V → Bool) :
    cut (copies G n) u = ∑ i : Fin n, cut G (fun v => u (i,v)) := by
  simp only [cut,Fintype.sum_prod_type,copies]

theorem copies_mc : mc (copies G n) = n * mc G := by
  apply le_antisymm
  · obtain ⟨u,e⟩ := best (copies G n)
    rw [← e,copies_cut]
    simpa using sum_le_sum (s:=univ) (fun i _ => le_mc G (fun v => u (i,v)))
  · obtain ⟨u,e⟩ := best G
    have h := le_mc (copies G n) (fun x => u x.2)
    rw [copies_cut] at h
    simpa [e] using h

theorem nodes_bound [Fintype V] (pos : ∀ v, 0 < degree G v) :
    Fintype.card V ≤ 2*Fintype.card I := by
  let f : Bool × I → V := fun a => if a.1 then (G a.2).1 else (G a.2).2
  have surj : Function.Surjective f := by
    intro x
    have t : ∃ i, touches x (G i) := by
      by_contra! h
      have r : degree G x = 0 := sum_eq_zero fun i _ => no (h i)
      exact (pos x).ne' r
    obtain ⟨i,h|h⟩ := t
    · exact ⟨(true,i),h⟩
    · exact ⟨(false,i),h⟩
  simpa [Fintype.card_prod] using Fintype.card_le_of_surjective f surj

variable {G : I → Pair V}
theorem padded_gap {k u v : ℕ} (gap : k*v + Fintype.card I ≤ k*u) :
    k*(n*v) + Fintype.card (Fin n × I) ≤ k*(n*u) := by
  rw [Fintype.card_prod,Fintype.card_fin]
  linarith only [Nat.mul_le_mul_left n gap]
end MRCN.Split.Chain
