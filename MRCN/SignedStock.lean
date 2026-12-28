import MRCN.SampleSize
import MRCN.FixedBands
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace MRCN.Sample
open Obstruction Strip Record
variable {I V : Type} (L : I → Form) (v : V → Pt)

abbrev Slots (I V : Type) := I ⊕ I ⊕ V ⊕ V
abbrev Queries := {e : I × V // (L e.1).val (v e.2) ≠ 0}

def test (e : Queries L v) : Test (Slots I V) where
  y := .inr (.inr (.inr e.val.2))
  a := .inl e.val.1
  x := .inr (.inr (.inl e.val.2))
  c := .inr (.inl e.val.1)
  pos := decide (0 < (L e.val.1).val (v e.val.2))

def assign (a c : I → ℝ) (x y : V → ℝ) : Slots I V → ℝ
  | .inl i => a i
  | .inr (.inl i) => c i
  | .inr (.inr (.inl j)) => x j
  | .inr (.inr (.inr j)) => y j

theorem orient (P M : Pt) (sep : ∀ i, 0 < (L i).val P ∧ (L i).val M < 0) :
    ∃ (a c : I → ℝ) (x y : V → ℝ), ∀ e, 0 < (test L v e).eval (assign a c x y) := by
  by_cases h : Nonempty I
  · obtain ⟨i⟩ := h
    have diff : P ≠ M := by
      intro u
      exact (sep i).2.not_ge (by rw [← u];exact (sep i).1.le)
    obtain ⟨X,Y,p⟩ := verticalize diff
    choose a c q using fun j => p (L j) (sep j).2 (sep j).1
    refine ⟨a,c,X ∘ v,Y ∘ v,?_⟩
    rintro ⟨⟨j,k⟩,ne⟩
    change (L j).val (v k) ≠ 0 at ne
    have d := sub_pos.mpr ((sep j).2.trans (sep j).1)
    rcases ne.lt_or_gt with t|t
    · have g := fromNeg d (q j (v k)) t
      simp [Test.eval,test,Test.s,assign,t.not_gt]
      linarith
    · have g := fromPos d (q j (v k)) t
      simp [Test.eval,test,Test.s,assign,t]
      linarith
  · exact ⟨0,0,0,0,fun e => (h ⟨e.val.1⟩).elim⟩

variable [Fintype I] [Fintype V]

theorem unit_input (P M : Pt) (sep : ∀ i, 0 < (L i).val P ∧ (L i).val M < 0) :
    ∃ z, ∀ e, 1 ≤ (test L v e).eval z := by
  classical
  obtain ⟨a,c,x,y,s⟩ := orient L v P M sep
  obtain ⟨d,_,u⟩ := pick (allLarge fun e => dominate (s e) 1)
  refine ⟨assign (fun i => d*a i) (fun i => d*c i) x (fun j => d*y j),fun e => ?_⟩
  refine (u e).le.trans_eq ?_
  simp only [Test.eval,test,assign]
  ring

theorem strict_sign {u r : ℝ} (s : Bool) (e : Strict s u)
    (p : 0 < (if 0 < u then (1:ℝ) else -1)*r) : Strict s r := by
  cases s <;> simp [Strict] at e ⊢
  · simpa [e.not_gt] using p
  · simpa [e] using p
end MRCN.Sample
