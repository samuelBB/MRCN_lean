import MRCN.Compact
import MRCN.CellCount

/-! # Odd paths in place of weights (Theorem 1.2, soundness for one candidate)

Every noncore edge of the weighted gadget is replaced by a path
with an odd number of edges. A segment ab crosses all edges of such a path
only if the ends of the path lie strictly on opposite sides of the line ab.
`external` and `internal` bound the number of fully crossed paths of one row,
and equality in its own row reads the signs of the row. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Girth
open Finset Arrangement
open scoped Classical

/-- Strictly on opposite sides of the line ab. -/
def Opp (a b x y : Pt) : Prop := det a b x * det a b y < 0

theorem Opp.symm {a b x y : Pt} (h : Opp a b x y) : Opp a b y x := by unfold Opp; rw [mul_comm]; exact h

theorem Opp.no_triangle {a b x y z : Pt} (h : Opp a b x y) (g : Opp a b x z) : ¬Opp a b y z :=
  fun e => (strict_same h g).not_gt e

theorem not_opp_end (a b x : Pt) : ¬Opp a b a x := by simp [Opp]

/-- Sides alternate along a path that is crossed in every edge. -/
theorem alternate {a b : Pt} (p : ℕ → Pt) (h : ℕ) (all : ∀ k < 2*h+1, Opp a b (p k) (p (k+1))) :
    Opp a b (p 0) (p (2*h+1)) := by
  induction h with
  | zero => exact all 0 (by omega)
  | succ h ih =>
    have e := ih fun k hk => all k (by omega)
    have f := all (2*h+1) (by omega)
    have g := all (2*h+2) (by omega)
    unfold Opp at *
    rw [show 2*(h+1)+1 = 2*h+2+1 by ring]
    rcases mul_neg_iff.mp e with u | u <;> rcases mul_neg_iff.mp f with v | v <;> rcases mul_neg_iff.mp g with w | w <;>
      first | (exfalso; linarith [u.1, u.2, v.1, v.2, w.1, w.2]) | (apply mul_neg_iff.mpr; first | (left; exact ⟨u.1, w.2⟩) | (right; exact ⟨u.1, w.2⟩))

/-- Lemma (odd paths): at most 2h of the 2h+1 edges are crossed, unless all are. -/
theorem path_le {a b : Pt} (p : ℕ → Pt) (h : ℕ) :
    ∑ k ∈ range (2*h+1), cr a b (p k) (p (k+1)) ≤ 2*h + mark (∀ k < 2*h+1, Cross a b (p k) (p (k+1))) := by
  by_cases all : ∀ k < 2*h+1, Cross a b (p k) (p (k+1))
  · refine (sum_le_card_nsmul _ _ 1 fun k _ => mark_le _).trans ?_
    rw [mark, if_pos all]; simp
  · push_neg at all
    obtain ⟨k, hk, no⟩ := all
    have z : cr a b (p k) (p (k+1)) = 0 := by simp [cr, mark, no]
    rw [← add_sum_erase _ _ (mem_range.mpr hk), z, zero_add]
    refine (sum_le_card_nsmul _ _ 1 fun k _ => mark_le _).trans ?_
    rw [card_erase_of_mem (mem_range.mpr hk), card_range]
    simp only [add_tsub_cancel_right, nsmul_eq_mul, mul_one, Nat.cast_mul, Nat.cast_ofNat]
    linarith [mark_nn (∀ k < 2*h+1, Cross a b (p k) (p (k+1)))]

theorem ends_opp {a b : Pt} {p : ℕ → Pt} {h : ℕ} (all : ∀ k < 2*h+1, Cross a b (p k) (p (k+1))) :
    Opp a b (p 0) (p (2*h+1)) := alternate p h fun k hk => (all k hk).1

/-! ## The noncore paths of one row -/

/-- Direct paths to each port in t copies, the polarity path, and two reader
paths for each witness. -/
abbrev Kind (V : Type) (t : ℕ) := (Bool × Fin t) ⊕ (Unit ⊕ V × Bool)

section
variable {V X : Type} {t : ℕ} (c : X) (P : Bool → X) (q : V → X) (pos : V → Bool)

/-- The first vertex of a path is the center c or a port of its row. -/
def src : Kind V t → X
  | .inl (s, _) => P s
  | .inr (.inl _) => P false
  | .inr (.inr (_, false)) => c
  | .inr (.inr (v, true)) => P (pos v)

def dst : Kind V t → X
  | .inl _ => c
  | .inr (.inl _) => P true
  | .inr (.inr (v, _)) => q v
end

variable {V : Type} [Fintype V] {t : ℕ} (c : Pt) (P : Bool → Pt) (q : V → Pt) (pos : V → Bool) {a b : Pt}

theorem kind_sum (β : Kind V t → ℝ) : ∑ κ, β κ = (∑ i, β (.inl (false, i)) + ∑ i, β (.inl (true, i))) +
    (β (.inr (.inl ())) + ∑ v, (β (.inr (.inr (v, false))) + β (.inr (.inr (v, true))))) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique]
  rw [add_comm (∑ i, β (.inl (true, i)))]
  congr 2
  exact sum_congr rfl fun v _ => add_comm _ _

theorem marks_le {ι : Type} [Fintype ι] (β : ι → Prop) : ∑ i, mark (β i) ≤ Fintype.card ι := by
  refine (sum_le_card_nsmul _ _ 1 fun k _ => mark_le _).trans ?_
  simp

/-- A line meets at most 3m+2 paths of a row in all their edges. -/
theorem external (β : Kind V (Fintype.card V + 1) → Prop) (h : ∀ κ, β κ → Opp a b (src c P pos κ) (dst c P q κ)) :
    ∑ κ, mark (β κ) ≤ 3*(Fintype.card V : ℝ) + 2 := by
  rw [kind_sum]
  have m1 := marks_le fun i => β (.inl (false, i))
  have m2 := marks_le fun i => β (.inl (true, i))
  rw [Fintype.card_fin] at m1 m2
  push_cast at m1 m2
  have pol := mark_le (β (.inr (.inl ())))
  by_cases both : ∀ s, ∃ i, β (.inl (s, i))
  · have o (s) : Opp a b c (P s) := by obtain ⟨i, hi⟩ := both s; exact (h (.inl (s, i)) hi).symm
    have z : mark (β (.inr (.inl ()))) = 0 := by
      refine if_neg fun hb => (o false).no_triangle (o true) (h (.inr (.inl ())) hb)
    have r (v : V) : mark (β (.inr (.inr (v, false)))) + mark (β (.inr (.inr (v, true)))) ≤ 1 := by
      by_cases x : β (.inr (.inr (v, false)))
      · rw [show mark (β (.inr (.inr (v, true)))) = 0 from if_neg fun y =>
          (o (pos v)).no_triangle (h (.inr (.inr (v, false))) x) (h (.inr (.inr (v, true))) y), add_zero]
        exact mark_le _
      · rw [show mark (β (.inr (.inr (v, false)))) = 0 from if_neg x, zero_add]
        exact mark_le _
    have s := sum_le_card_nsmul univ _ 1 fun v _ => r v
    simp only [card_univ, nsmul_eq_mul, mul_one] at s
    linarith
  · push_neg at both
    obtain ⟨s, none⟩ := both
    have z : ∑ i, mark (β (.inl (s, i))) = 0 := sum_eq_zero fun i _ => if_neg (none i)
    have r (v : V) : mark (β (.inr (.inr (v, false)))) + mark (β (.inr (.inr (v, true)))) ≤ 2 := by
      linarith [mark_le (β (.inr (.inr (v, false)))), mark_le (β (.inr (.inr (v, true))))]
    have s := sum_le_card_nsmul univ _ 2 fun v _ => r v
    simp only [card_univ, nsmul_eq_mul] at s
    cases ‹Bool› <;> linarith

/-- The polarity path and one reader path for each witness are met in all edges. -/
def Full (β : Kind V t → Prop) : Prop := β (.inr (.inl ())) ∧ ∀ v, β (.inr (.inr (v, true)))

/-- A line through the center meets at most m+1 paths of the row in all their
edges, and it loses one unless it meets the polarity path and all readers. -/
theorem internal (β : Kind V t → Prop) (h : ∀ κ, β κ → Opp a b (src a P pos κ) (dst a P q κ)) :
    ∑ κ, mark (β κ) + (if Full β then 0 else 1) ≤ (Fintype.card V : ℝ) + 1 := by
  have n1 (s) (i : Fin t) : mark (β (.inl (s, i))) = 0 := if_neg fun x => not_opp_end a b (P s) (h (.inl (s, i)) x).symm
  have n2 (v : V) : mark (β (.inr (.inr (v, false)))) = 0 := if_neg fun x => not_opp_end a b (q v) (h (.inr (.inr (v, false))) x)
  rw [kind_sum]
  simp only [n1, n2, sum_const_zero, zero_add]
  have p1 := mark_le (β (.inr (.inl ())))
  have m1 := marks_le fun v => β (.inr (.inr (v, true)))
  split
  · linarith
  · rename_i bad
    unfold Full at bad
    by_cases g : β (.inr (.inl ()))
    · have n : ¬∀ v, β (.inr (.inr (v, true))) := fun y => bad ⟨g, y⟩
      push_neg at n
      obtain ⟨v, hv⟩ := n
      have e : ∑ v, mark (β (.inr (.inr (v, true)))) ≤ (Fintype.card V : ℝ) - 1 := by
        rw [← add_sum_erase _ _ (mem_univ v), show mark (β (.inr (.inr (v, true)))) = 0 from if_neg hv, zero_add]
        refine (sum_le_card_nsmul _ _ 1 fun k _ => mark_le _).trans ?_
        have : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
        rw [card_erase_of_mem (mem_univ v), card_univ, nsmul_eq_mul, mul_one, Nat.cast_sub this]
        simp
      linarith
    · rw [show mark (β (.inr (.inl ()))) = 0 from if_neg g]
      linarith

omit [Fintype V] in
/-- The oriented line ab has all prescribed signs. -/
theorem reads {β : Kind V t → Prop} (h : ∀ κ, β κ → Opp a b (src a P pos κ) (dst a P q κ)) (f : Full β) :
    Source.Genuine (oriented a b (P false)) ∧ ∀ v, Strict (pos v) ((oriented a b (P false)).val (q v)) := by
  have g : Opp a b (P false) (P true) := h (.inr (.inl ())) f.1
  refine ⟨Slots.genuine (p := P true) (q := P false) ?_ ?_, fun v => ?_⟩
  · rw [oriented_value]; exact g
  · rw [oriented_value]; exact mul_self_pos.mpr (nonzero_end g)
  · have u : Opp a b (P (pos v)) (q v) := h (.inr (.inr (v, true))) (f.2 v)
    rw [oriented_value]
    cases e : pos v
    · rw [e] at u; exact u
    · rw [e] at u
      have := strict_same (g.symm : Opp a b (P true) (P false)) u
      simpa [Strict, mul_comm] using this
end MRCN.Girth
