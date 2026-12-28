import MRCN.PlanarForce

/-! # Matching the joint representative ceiling to the displayed fan terms -/
set_option autoImplicit false
namespace MRCN.Planar.Bundle
open Finset Red
variable {I J P Q : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype P] [Fintype Q] (g : P → I) (h : Q → J)

omit [Fintype I] [Fintype J] in
theorem mass_map (i : I ⊕ J) :
    mass (Sum.map g h) i = Sum.elim (mass g) (mass h) i := by
  cases i <;> simp [mass,Fiber,Fintype.card_subtype,card_filter,Fintype.sum_sum_type,-sum_boole]

theorem within_map : withinCap (Sum.map g h) = withinCap g + withinCap h := by
  unfold withinCap
  simp only [← mass.eq_1,Fintype.sum_sum_type,mass_map,Sum.elim_inl,Sum.elim_inr]

variable {K : ℕ} {w : I → ℕ} {u : J → ℕ}

theorem scale_limit (o : I) (sizes : ∀ i, mass g i = K * w i) :
    K^2 * limit w o = limit (mass g) o := by
  unfold limit tally
  simp only [sizes,← mul_sum,← Nat.mul_sub_left_distrib]
  rw [mul_add]
  congr 1
  · simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split <;> ring
  · ring

theorem scale_ceiling (o : I) (p : J)
    (sa : ∀ i, mass g i = K * w i) (sb : ∀ j, mass h j = K * u j) :
    withinCap (Sum.map g h) + K^2 * ceiling w u o p =
      (withinCap g + limit (mass g) o) + (withinCap h + limit (mass h) p) +
      8 * (Fintype.card P * Fintype.card Q) := by
  rw [within_map,ceiling,mul_add,mul_add,scale_limit g o sa,scale_limit h p sb,
    ← mass_sum g,← mass_sum h]
  simp only [sa,sb,← mul_sum]
  ring

variable {n t : ℕ} (b : Fin n → ℕ) (top : ∀ i, b i ≤ t)

def index (i : Fin n) : Fin (t+1) := ⟨b i, Nat.lt_succ_of_le (top i)⟩

theorem mass_index (i : Fin (t+1)) :
    mass (index b top) i = sz b i.val := by
  unfold mass Fiber sz
  rw [Fintype.card_subtype,card_filter]
  exact sum_congr rfl fun j _ => if_congr Fin.ext_iff rfl rfl

theorem indexed_cap (o : Fin (t+1)) :
    withinCap (index b top) + limit (mass (index b top)) o =
      2 * (n.choose 2 + sz b o.val * (n - sz b o.val)) +
        ∑ i, ∑ j, if b i ≠ b j then 1 else 0 := by
  rw [cap_eq,Fintype.card_fin,mass_index]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    if_congr (not_congr Fin.ext_iff) rfl rfl)

end MRCN.Planar.Bundle
