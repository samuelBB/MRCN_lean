import MRCN.Geometry
import MRCN.Auxiliary
set_option autoImplicit false
noncomputable section
namespace MRCN.Split
open Finset
open scoped Classical
variable {X I J : Type}
abbrev Pair (X : Type) := X × X
abbrev Test (X : Type) := Pair X → Pair X → Prop
def separate (e f : Pair X) := e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2
theorem separate_comm (e f : Pair X) : separate e f ↔ separate f e := by
  unfold separate
  exact ⟨fun h => ⟨h.1.symm,h.2.2.1.symm,h.2.1.symm,h.2.2.2.symm⟩,
    fun h => ⟨h.1.symm,h.2.2.1.symm,h.2.1.symm,h.2.2.2.symm⟩⟩

structure Law (R : Test X) : Prop where
  symm : ∀ e f, R e f ↔ R f e
  disjoint : ∀ e f, R e f → separate e f
  slice : ∀ e, ∃ c : X → Bool, ∀ f, R e f → c f.1 ≠ c f.2

def tick (p : Prop) : ℕ := if p then 1 else 0
theorem yes {p : Prop} (h : p) : tick p = 1 := if_pos h
theorem no {p : Prop} (h : ¬p) : tick p = 0 := if_neg h
theorem unit (p : Prop) : tick p ≤ 1 := by unfold tick;split <;> omega
theorem mono {p q : Prop} (e : p → q) : tick p ≤ tick q := by
  by_cases h : p
  · rw [yes h,yes (e h)]
  · rw [no h];exact Nat.zero_le _

variable [Fintype I] [Fintype J]
def tally (a : I → I → Prop) := ∑ i, ∑ j, tick (a i j)
def pairs (a : I → I → Prop) := tally a / 2

/-- The division by two is exact even when edge labels have no supplied order. -/
theorem twice (a : I → I → Prop) (symm : ∀ i j, a i j ↔ a j i) (ir : ∀ i, ¬a i i) :
    2*pairs a = tally a := by
  let u := Fintype.equivFin I
  let b (i j) := if u i < u j then tick (a i j) else 0
  have h (i j) : tick (a i j) = b i j + b j i := by
    rcases lt_trichotomy (u i) (u j) with e|e|e
    · simp [b,e,e.not_gt]
    · have t := u.injective e
      subst j; simp [b,no (ir i)]
    · simp [b,e,e.not_gt,← symm i j]
  have eq : tally a = 2*(∑ i, ∑ j, b i j) := by
    unfold tally
    simp only [h,sum_add_distrib]
    rw [two_mul]
    exact congrArg (_ + ·) (sum_comm (f:=fun i j => b j i))
  unfold pairs
  rw [eq,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

def score (G : I → Pair X) (R : Test X) := pairs (fun i j => R (G i) (G j))
def independent (G : I → Pair X) := score G separate
def mixed (G : I → Pair X) (S : J → Pair X) (R : Test X) :=
  ∑ j, ∑ i, tick (R (S j) (G i))

theorem double (G : I → Pair X) {R : Test X} (a : Law R) :
    2*score G R = ∑ i, ∑ j, tick (R (G i) (G j)) :=
  twice _ (fun _ _ => a.symm _ _) (fun _ h => (a.disjoint _ _ h).1 rfl)

theorem split_score (G : I → Pair X) (S : J → Pair X) {R : Test X} (a : Law R) :
    score (Sum.elim G S) R = score G R + score S R + mixed G S R := by
  have h : (∑ i, ∑ j, tick (R (G i) (S j))) = mixed G S R := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ =>
      congrArg tick (propext (a.symm _ _))
  have t := double (Sum.elim G S) a
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_add_distrib,h] at t
  have r := double G a
  have s := double S a
  unfold mixed at *
  omega

def choose2 (n : ℕ) := n*(n-1)/2
theorem all_pairs (I : Type) [Fintype I] :
    (∑ i : I, ∑ j : I, tick (i ≠ j)) = Fintype.card I * (Fintype.card I-1) := by
  have r (i : I) : ∑ j : I, tick (i ≠ j) = Fintype.card I-1 := by
    rw [← add_sum_erase _ _ (mem_univ i),no (by simp : ¬ i ≠ i),zero_add]
    calc
      _ = ∑ _ ∈ univ.erase i, 1 := sum_congr rfl fun j h => yes (mem_erase.mp h).1.symm
      _ = _ := by simp [card_erase_of_mem]
  simp [r]
theorem cap (G : I → Pair X) {R : Test X} (a : Law R) :
    score G R ≤ choose2 (Fintype.card I) := by
  unfold choose2
  rw [← all_pairs]
  exact Nat.div_le_div_right (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mono (fun e h => (a.disjoint _ _ e).1 (congrArg (fun t => (G t).1) h)))
end MRCN.Split
