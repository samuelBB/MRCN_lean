import MRCN.OrderSample
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace MRCN.Sample
open Lattice Graph
variable {V : Type} [Fintype V]

theorem overhead {N : ℕ} (p : 1 ≤ N) :
    6+2*prebits N+5*N ≤ 2^(30*N) := by
  have u : N < 2^(20*N+6) :=
    lt_of_le_of_lt (show N ≤ 20*N+6 by omega) Nat.lt_two_pow_self
  have q : 2^(20*N+6+4) ≤ (2:ℕ)^(30*N) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add] at q
  unfold prebits exponent
  rw [show 2*(5*(2*N)+1)+4 = 20*N+6 by omega]
  have r : 2^2 ≤ (2:ℕ)^(20*N+6) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Proposition 6.1, also preserving the strict orientation of every triple.
The same output works for all edge lists, thresholds and weights. -/
theorem universal (d : V → Pt) :
    ∃ y : V → Pt, Generic y ∧ Preserves d y ∧
      (∀ i, Integral (y i) ∧ Box (2^(2^(30*Fintype.card V) : ℕ)) (y i)) ∧
      Record.Grid y (2^(30*Fintype.card V)) ∧
      ∀ (E : Type) [Fintype E] (G : E → V × V) (w : E → ℕ),
        Precision.crossings G d ≤ Precision.crossings G y ∧
        Weighted.score G w d ≤ Weighted.score G w y := by
  classical
  rcases isEmpty_or_nonempty V with e|e
  · have g : Generic d := ⟨⟨fun {i} => isEmptyElim i,fun i => isEmptyElim i⟩,
      fun {i} => isEmptyElim i,fun i => isEmptyElim i,fun i => isEmptyElim i⟩
    exact ⟨d,g,fun i => isEmptyElim i,fun i => isEmptyElim i,fun i => isEmptyElim i,
      fun _ _ _ _ => ⟨le_rfl,le_rfl⟩⟩
  let N := Fintype.card V
  have n : 1 ≤ N := Fintype.card_pos
  obtain ⟨p,h,s⟩ := order_sample d
  let H := 2^prebits N
  have b (i) : Box (H:ℝ) (p i) := by
    unfold H;push_cast;exact (h i).2
  obtain ⟨y,g,a,r⟩ := grid p H (Nat.one_le_pow _ _ (by decide)) n (fun i => (h i).1) b
  have f : Preserves d y := fun i j k =>
    ⟨(r i j k).1 ∘ (s i j k).1,(r i j k).2 ∘ (s i j k).2⟩
  have size : 42*(H:ℝ)^2*(N:ℝ)^5 ≤ 2^(2^(30*N) : ℕ) :=
    (Lattice.budget (h:=H) (b:=prebits N) le_rfl (Nat.lt_two_pow_self (n:=N)).le).trans
      (pow_le_pow_right₀ (by norm_num) (overhead n))
  have box (i) : Box (2^(2^(30*N) : ℕ)) (y i) :=
    ⟨(a i).2.1.trans size,(a i).2.2.trans size⟩
  exact ⟨y,g,f,fun i => ⟨(a i).1,box i⟩,fun i => as_grid (a i).1 (box i),
    fun _ _ => f.scores⟩

theorem threshold {E : Type} [Fintype E] (G : E → V × V) {K : ℝ}
    (attain : ∃ d, K ≤ Precision.crossings G d) :
    ∃ y, Generic y ∧ K ≤ Precision.crossings G y ∧
      ∀ i, Integral (y i) ∧ Box (2^(2^(30*Fintype.card V) : ℕ)) (y i) := by
  obtain ⟨d,m⟩ := attain
  obtain ⟨y,g,_,h,_,s⟩ := universal d
  exact ⟨y,g,m.trans (s E G (fun _ => 1)).1,h⟩
end MRCN.Sample
