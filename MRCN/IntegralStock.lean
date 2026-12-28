import MRCN.SignedStock
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace MRCN.Sample
open Lattice Expansion Record
variable {I V : Type} [Fintype I] [Fintype V] (L : I → Form) (v : V → Pt)

def budget (n : ℕ) := 9+3*exponent n

theorem integer_stock (P M : Pt) (sep : ∀ i, 0 < (L i).val P ∧ (L i).val M < 0)
    {n : ℕ} (size : 2*(Fintype.card I + Fintype.card V) ≤ n) :
    ∃ (a c : I → ℝ) (w : V → Pt),
    (∀ i, Z (a i) ∧ Z (c i) ∧ |a i| ≤ 2^budget n ∧ |c i| ≤ 2^budget n) ∧
    (∀ j, Integral (w j) ∧ Box (2^budget n) (w j)) ∧
    ∀ i j s, Strict s ((L i).val (v j)) → Strict s ((w j).2 - a i*(w j).1 - c i) := by
  classical
  have u : Fintype.card (Slots I V) ≤ n := by simp only [Slots,Fintype.card_sum];omega
  have e : Fintype.card (Queries L v) ≤ n^2 := by
    apply le_trans (Fintype.card_subtype_le _)
    rw [Fintype.card_prod,sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have q : n^2 ≤ n^3 := by
    by_cases t : n = 0
    · simp [t]
    · exact Nat.pow_le_pow_right (Nat.one_le_iff_ne_zero.mpr t) (by decide)
  obtain ⟨a,h⟩ := unit_input L v P M sep
  obtain ⟨z,b,m⟩ := sample (line ∘ test L v) u (e.trans q) a h
  let H : ℝ := 2^exponent n
  let D : ℝ := 16*H
  have hp : 1 ≤ H := one_le_pow₀ (by norm_num)
  have eq : (2:ℝ)^budget n = 512*H^3 := by
    unfold budget H
    rw [pow_add,mul_comm 3,pow_mul];norm_num
  have bounds (i) := round_size hp (show D = 16*H from rfl) (b i)
  rw [eq]
  refine ⟨fun i => rounded D (z (.inl i)),fun i => rounded (D^2) (z (.inr (.inl i))),
    fun j => (rounded D (z (.inr (.inr (.inl j)))),rounded (D^2) (z (.inr (.inr (.inr j))))),
    fun i => ⟨⟨_,rfl⟩,⟨_,rfl⟩,(bounds _).1,(bounds _).2⟩,
    fun j => ⟨⟨_,_,rfl⟩,(bounds _).1,(bounds _).2⟩,?_⟩
  intro i j s st
  have ne : (L i).val (v j) ≠ 0 := by
    unfold Strict at st;split at st
    · exact st.ne'
    · exact st.ne
  let f : Queries L v := ⟨(i,j),ne⟩
  let p := test L v f
  have sign : |p.s| = 1 := by unfold Test.s;split <;> norm_num
  have g := round_gap hp (show D = 16*H from rfl) (b p.a) (b p.x) (c:=z p.c)
    (y:=z p.y) sign (m f)
  apply strict_sign s st
  simpa only [p,f,test,Test.s,decide_eq_true_eq] using g
end MRCN.Sample
