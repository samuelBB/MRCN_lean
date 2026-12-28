import MRCN.Arranged
set_option autoImplicit false
noncomputable section
namespace MRCN.Weighted
open Finset
open scoped Classical
variable {I V : Type} (W : I → Row V) (w : I → ℕ) (d : Node I V → Pt)

def support (i : I) := oriented (a d i) (b d i) (p d i false)

theorem exact_read {i : I} (h : seen W d i) :
    Source.Genuine (support d i) ∧ Realized (W i) (z d) (support d i) := by
  have u := h.1.1
  refine ⟨Slots.genuine (p:=p d i true) (q:=p d i false) ?_ ?_,read _ _ _ _ _ h⟩
  · rw [support,oriented_value]; exact u
  · rw [support,oriented_value]; exact mul_self_pos.mpr (nonzero_end u)

theorem charge_nn (i : I) : 0 ≤ charge W w d i := by
  unfold charge;split <;> simp

variable [Fintype I]

theorem forced (s : reference W w ≤ score (graph W) (weights W w) d)
    (big : ∀ i, mass (rate W)^2 < (w i:ℝ)) : Feasible W := by
  refine ⟨z d,support d,fun i => exact_read W d ?_⟩
  by_contra e
  have q := summand _ (charge_nn W w d) (mem_univ i)
  have f : charge W w d i = (w i:ℝ) := if_neg e
  linarith only [q,s,f,big i,deficit W w d]

/-- Exact four-vertex-per-row test for arbitrary strict partial signs.
There are no polarity assumptions on the input, nor any common pole vertices. -/
theorem compact [Fintype V] (big : ∀ i, mass (rate W)^2 < (w i:ℝ)) :
    Graph.Simple (graph W) ∧ (∀ e, 0 < weights W w e) ∧
    Fintype.card (Node I V) = Fintype.card V + Fintype.card I * 4 ∧
    Fintype.card (Label W) = 4*Fintype.card I + 2*(∑ i, (W i).R.card) ∧
    (Feasible W ↔ ∃ d, Graph.gp d ∧ reference W w ≤ score (graph W) (weights W w) d) := by
  have hw (i) : 0 < w i := by exact_mod_cast (sq_nonneg _).trans_lt (big i)
  exact ⟨simple W,positive W w hw,vertices,edges W,completeness W w,
    fun ⟨d,_,s⟩ => forced W w d s big⟩

def uniformFee : ℕ := (4*(∑ i, (W i).R.card)+3*Fintype.card I)^2+1

theorem uniform_ok : mass (rate W)^2 < (uniformFee W:ℝ) := by
  rw [light_mass]
  simp only [readers,uniformFee,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sum,
    Nat.cast_ofNat,Nat.cast_one]
  linarith
end MRCN.Weighted
