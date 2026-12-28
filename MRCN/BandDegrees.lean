import MRCN.CubicScore
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace MRCN.Split
open Finset
open scoped Classical
variable {X I J : Type}

def touches (x : X) (e : Pair X) := e.1 = x ∨ e.2 = x
def degree [Fintype I] (G : I → Pair X) (x : X) := ∑ i, tick (touches x (G i))
def linked (G : I → Pair X) := ∀ P : X → Prop,
  (∀ i, P (G i).1 ↔ P (G i).2) → ∀ x y, P x ↔ P y

theorem degree_split [Fintype I] [Fintype J] (G : I → Pair X) (S : J → Pair X) (x : X) :
    degree (Sum.elim G S) x = degree G x + degree S x := by
  simp only [degree,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

theorem few_except {I : Type} [Fintype I] {s : ℕ} (f : I → Fin s)
    (sz : Fintype.card I = 3*s-1) (p : 0 < s)
    (h : ∀ i, ∑ j, tick (i = f j) ≤ 3)
    (z : ∑ j, tick ((⟨0,p⟩ : Fin s) = f j) ≤ 2) :
    ∀ i, (∑ j, tick (i = f j)) + tick (i.val = 0) = 3 := by
  let g := fun i => (∑ j, tick (i = f j)) + tick (i.val = 0)
  have b (i) (_ : i ∈ univ) : g i ≤ 3 := by
    unfold g
    by_cases e : i.val = 0
    · have a : i = ⟨0,p⟩ := Fin.ext e
      subst i;rw [yes rfl];omega
    · rw [no e,add_zero];exact h i
  have r (j) : ∑ i, tick (i = f j) = 1 := by
    rw [Fintype.sum_eq_single (f j) (fun i e => no e)];exact yes rfl
  have u : ∑ i : Fin s, tick (i.val = 0) = 1 := by
    rw [Fintype.sum_eq_single ⟨0,p⟩ (fun i e => no fun h => e (Fin.ext h))];exact yes rfl
  have a : ∑ i, g i = ∑ _ : Fin s, (3:ℕ) := by
    unfold g
    rw [sum_add_distrib,u,sum_comm]
    simp only [r,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,sz];omega
  exact fun i => (sum_eq_sum_iff_of_le b).mp a i (mem_univ _)

namespace Band
variable {s : ℕ}

theorem top_degrees (hs : 3 ≤ s) :
    ∀ i : Fin s, (∑ j : Edges s, tick (i = top j)) + tick (i.val = 0) = 3 := by
  apply few_except top (size hs) (by omega)
  · intro i
    exact few _ (fun j => (step j).val) (fun j _ => (step j).isLt)
      (fun _ _ a b e => ext (congrArg Fin.val (a.symm.trans b)) e)
  · have u (j : Edges s) (e : (top j).val = 0) : 0 < (step j).val := by
      have h : (top j).val+(step j).val ≠ 0 := j.property
      omega
    apply few _ (fun j => (step j).val - 1)
    · intros;omega
    · intro j k a b e
      have fj := u j (congrArg Fin.val a.symm)
      have fk := u k (congrArg Fin.val b.symm)
      apply ext (congrArg Fin.val (a.symm.trans b))
      omega

theorem bot_degrees (hs : 3 ≤ s) :
    ∀ i : Fin s, (∑ j : Edges s, tick (i = bot j)) + tick (i.val = 0) = 3 := by
  have inj {j k : Edges s} (h : bot j = bot k) (g : (step j).val = (step k).val) : j = k := by
    have e := congrArg Fin.val h
    rw [bottom hs,bottom hs] at e
    apply ext _ g
    unfold raw at e;split_ifs at e <;> omega
  apply few_except bot (size hs) (by omega)
  · intro i
    exact few _ (fun j => (step j).val) (fun j _ => (step j).isLt)
      (fun _ _ a b e => inj (a.symm.trans b) e)
  · have u (j : Edges s) (e : (bot j).val = 0) : 0 < (step j).val := by
      have h : (top j).val+(step j).val ≠ 0 := j.property
      rw [bottom hs] at e
      unfold raw at e;split at e <;> omega
    apply few _ (fun j => (step j).val - 1)
    · intros;omega
    · intro j k a b e
      have fj := u j (congrArg Fin.val a.symm)
      have fk := u k (congrArg Fin.val b.symm)
      apply inj (a.symm.trans b)
      omega
end Band
end MRCN.Split
