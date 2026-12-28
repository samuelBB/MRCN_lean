import MRCN.Layers
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace MRCN
variable {I V : Type} [Fintype I] (T : I → Row V) (z : V → Pt) (p m : V)

/-- Totals use both orders with a factor 1/2. There is no assumption
that crossings are in general position; adjacent pairs contribute zero. -/
def controlled :=
  (∑ i, (within (T i) + own (T i) z p m)) +
  (∑ i, ∑ j, if i = j then 0 else between (T i) (T j) z) / 2

def target :=
  (∑ i, (withinMax (T i) + ownMax (T i))) +
  (∑ i, ∑ j, if i = j then 0 else betweenMax (T i) (T j)) / 2

def Fits : Prop := ∀ i j, i ≠ j → coeff (T i) + coeff (T j) ≤ 1

theorem defect (hf : Fits T) : controlled T z p m +
    (∑ i, penalty (T i) z p m) ≤ target T := by
  have hw : (∑ i, (within (T i) + own (T i) z p m)) + (∑ i, penalty (T i) z p m) ≤
      (∑ i, (withinMax (T i) + ownMax (T i))) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [add_assoc]
    exact add_le_add (internal_bound _) (own_bound _ _ _ _)
  unfold controlled target
  rw [add_right_comm]
  refine add_le_add hw (div_le_div_of_nonneg_right ?_ (by norm_num))
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  split
  · exact le_rfl
  · exact foreign_cap _ _ _ (hf _ _ ‹_›)

theorem bad_row (hf : Fits T) (i : I) (hb : ¬Good (T i) z p m) :
    controlled T z p m + ((T i).k : ℝ)^2 ≤ target T := by
  have e := summand (fun j => penalty (T j) z p m) (fun j => penalty_nn _ _ _ _) (mem_univ i)
  have g : penalty (T i) z p m = ((T i).k : ℝ)^2 := if_neg hb
  dsimp only at e
  rw [g] at e
  exact (add_le_add le_rfl e).trans (defect T z p m hf)

abbrev Edge := Pt × Pt
def hit (e f : Edge) := cr e.1 e.2 f.1 f.2
/-- A distinct edge label for each leg even if the coordinates coincide. -/
abbrev ReaderLabel (T : I → Row V) := Σ i : I, ↥(T i).R × Bool
abbrev Residual (T : I → Row V) := Option (ReaderLabel T)

def edge : Residual T → Edge
  | none => (z p,z m)
  | some ⟨i,v,a⟩ => (z v.val, if a then (T i).A (port (T i) v.val)
                                    else (T i).B (port (T i) v.val))

def residual := (∑ e, ∑ f, hit (edge T z p m e) (edge T z p m f))/2
def readers := ∑ i, ((T i).R.card : ℝ)
def budget (R : ℝ) := (2*R+1)*R
def score := controlled T z p m + residual T z p m
def Realizes : Prop := ∃ F : I → Form, ∀ i, Realized (T i) z (F i)

theorem residual_cap : residual T z p m ≤ budget (readers T) := by
  have h (e f : Residual T) :
      hit (edge T z p m e) (edge T z p m f) ≤ 1 - (if f = e then (1:ℝ) else 0) := by
    by_cases he : f = e
    · subst f; simp [hit]
    · rw [if_neg he, sub_zero]; exact mark_le _
  have g := sum_le_sum (s:=univ) fun e _ => sum_le_sum (s:=univ) fun f _ => h e f
  have c : (Fintype.card (Residual T) : ℝ) = 2*readers T + 1 := by
    simp [Residual,ReaderLabel,Fintype.card_sigma,readers,← sum_mul,mul_comm]
  simp only [sum_sub_distrib,sum_ite_eq',mem_univ,if_true,sum_const,card_univ,
    nsmul_eq_mul, mul_one,c] at g
  unfold residual budget
  linarith only [g]

theorem defect_budget (hf : Fits T) {L : ℝ} (hu : target T - L ≤ score T z p m) :
    (∑ i, penalty (T i) z p m) ≤ budget (readers T) + L := by
  unfold score at hu
  linarith only [hu,defect T z p m hf,residual_cap T z p m]

omit [Fintype I] in
theorem extract (valid : ∀ i, Valid (T i) p m)
    (all : ∀ i, Good (T i) z p m) : Realizes T z := by
  have h : ∀ i, ∃ f, Realized (T i) z f := by
    intro i
    obtain ⟨a,b,hab⟩ := decode _ _ _ _ (valid i) (all i)
    exact ⟨_,hab⟩
  exact Classical.skolem.mp h

theorem gap (valid : ∀ i, Valid (T i) p m) (hf : Fits T)
    (hn : ¬Realizes T z) :
    ∃ i, score T z p m ≤ target T + budget (readers T) - ((T i).k:ℝ)^2 := by
  have h : ¬∀ i, Good (T i) z p m := fun ha => hn (extract T z p m valid ha)
  obtain ⟨i,hi⟩ := not_forall.mp h
  refine ⟨i,?_⟩
  unfold score
  linarith only [bad_row T z p m hf i hi,residual_cap T z p m]

theorem simultaneous (valid : ∀ i, Valid (T i) p m) (hf : Fits T)
    (hq : ∀ i, budget (readers T) < ((T i).k:ℝ)^2)
    (hu : target T ≤ score T z p m) : Realizes T z := by
  by_contra hn
  obtain ⟨i,hi⟩ := gap T z p m valid hf hn
  linarith only [hi,hu,hq i]

theorem readers_nn : 0 ≤ readers T :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

/-- Uniform graph q = 2R+3; k counts nonports. -/
theorem uniform_fit (h : ∀ i, ((T i).k:ℝ) = 2*readers T + 1) : Fits T := by
  intro i j ne
  have hp : ((T i).R.card:ℝ) + (T j).R.card ≤ readers T := by
    have inc : ({i,j} : Finset I) ⊆ univ := subset_univ _
    have e := sum_le_sum_of_subset_of_nonneg (f:=fun a => ((T a).R.card:ℝ))
      inc (fun _ _ _ => Nat.cast_nonneg _)
    rw [sum_pair ne] at e
    exact e
  unfold coeff q
  rw [h i,h j, ← add_div, div_le_iff₀ (by linarith [readers_nn T] : 0 < 2*readers T+1+2)]
  linarith

theorem uniform_gap (valid : ∀ i, Valid (T i) p m)
    (h : ∀ i, ((T i).k:ℝ) = 2*readers T + 1) (hn : ¬Realizes T z) :
    score T z p m ≤ target T - (2 * readers T ^ 2 + 3 * readers T + 1) := by
  obtain ⟨i,hi⟩ := gap T z p m valid (uniform_fit T h) hn
  rw [h i] at hi
  unfold budget at hi
  linarith only [hi]

theorem dense_sound (valid : ∀ i, Valid (T i) p m)
    (h : ∀ i, ((T i).k:ℝ) = 2*readers T + 1) (hu : target T ≤ score T z p m) :
    Realizes T z := by
  by_contra hn
  linarith only [uniform_gap T z p m valid h hn, readers_nn T, sq_nonneg (readers T),hu]
end MRCN
