import MRCN.Costs
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace MRCN.Bypass
variable {I V : Type} [Fintype I] (W : I → Row V) (z : V → Pt) (p m : V)
  (h : ℕ) (owner : I → Option ℕ)

/-- None marks a protected row. A comparator is owned by its head. -/
def deleted (v : ℕ) : Bool :=
  decide (∃ i, owner i = some v ∧ ¬Good (W i) z p m)

def Priced (B : ℝ) := (∀ i, owner i = none → 2*B < ((W i).k:ℝ)^2) ∧
  ∀ i v, owner i = some v → 32*B*price h v ≤ 2^h * ((W i).k:ℝ)^2

theorem pay (B : ℝ) (pr : Priced W h owner B)
    (hp : (∑ i, penalty (W i) z p m) ≤ B+B) :
    (∀ i, owner i = none → Good (W i) z p m) ∧
    32*B*(loss h (deleted W z p m owner) : ℝ) ≤ 2^h*(B+B) := by
  let f := fun i => penalty (W i) z p m
  have nn (i) : 0 ≤ f i := penalty_nn _ _ _ _
  constructor
  · intro i hi
    by_contra hg
    have e := (summand f nn (mem_univ i)).trans hp
    dsimp only [f] at e
    rw [penalty,if_neg hg] at e
    linarith only [e,pr.1 i hi]
  let g := fun v i => if owner i = some v then f i else 0
  have nn' (v i) : 0 ≤ g v i := by unfold g; split; exact nn _; exact le_rfl
  let s := range (last h+1)
  have col (i) : (∑ v ∈ s, g v i) ≤ f i := by
    cases e : owner i with
    | none => simpa [g,e] using nn i
    | some x =>
      simp only [g,e,Option.some.injEq,sum_ite_eq]
      split <;> first | exact le_rfl | exact nn _
  have tot : (∑ v ∈ s, ∑ i, g v i) ≤ B+B := by
    rw [sum_comm]
    exact (sum_le_sum fun i _ => col i).trans hp
  have row (v) : 32*B*((if deleted W z p m owner v then price h v else 0 : ℕ):ℝ)
      ≤ 2^h * (∑ i, g v i) := by
    split
    · rename_i he
      obtain ⟨i,ei,hi⟩ := of_decide_eq_true he
      have e := summand (g v) (nn' v) (mem_univ i)
      change (if owner i = some v then penalty (W i) z p m else 0) ≤ _ at e
      rw [if_pos ei,penalty,if_neg hi] at e
      exact (pr.2 i v ei).trans (mul_le_mul_of_nonneg_left e (by positivity))
    · simp only [Nat.cast_zero,mul_zero]
      exact mul_nonneg (by positivity) (sum_nonneg (fun i _ => nn' v i))
  have paid := sum_le_sum (s:=s) fun v _ => row v
  rw [← mul_sum,← mul_sum] at paid
  unfold loss
  rw [← sum_charge,Nat.cast_sum]
  exact paid.trans (mul_le_mul_of_nonneg_left tot (by positivity))

open Height
def Ratio (H t : ℝ) := ∃ a b c d : Pt, meet H a ∧ meet H b ∧ meet H c ∧ meet H d ∧
    c ≠ d ∧ t = len a b / len c d

theorem ratio_bound {H t : ℝ} (r : Ratio H t) : 0 ≤ t ∧ t ≤ 2^11*H^24 := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,n,rfl⟩ := r
  exact ⟨div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),(span_ratio ha hb hc hd n).le⟩

/-- Geometric interface to Appendix A. It does not assert its own existence.
The two ratios are endpoint envelopes for the axis cross ratio. -/
def Recovered (H : ℝ) := ∃ (x : ℕ → ℝ) (u v : ℝ),
    Squares h (deleted W z p m owner) x ∧ 2 < x 0 ∧
    Ratio H u ∧ Ratio H v ∧ x (last h) ≤ u*v

theorem finite_precision (B : ℝ) (bdef : B = budget (readers W)) (hb : 0 < B)
    (hf : Fits W) (pr : Priced W h owner B) (threshold : target W - B ≤ score W z p m)
    (bits : ℕ) (recovery :
      (∀ i, owner i = none → Good (W i) z p m) →
      16*loss h (deleted W z p m owner) ≤ 2^h → Recovered W z p m h owner (2^bits)) :
    2^((7*2^h)/8) < 22+48*bits := by
  have hp := defect_budget W z p m hf threshold
  rw [← bdef] at hp
  obtain ⟨prot,paid⟩ := pay W z p m h owner B pr hp
  have low : (16:ℝ) * loss h (deleted W z p m owner) ≤ 2^h :=
    le_of_mul_le_mul_left (by linarith only [paid]) hb
  have l : 16*loss h (deleted W z p m owner) ≤ 2^h := by exact_mod_cast low
  obtain ⟨x,u,v,sq,start,r,s,e⟩ := recovery prot l
  obtain ⟨_,hu⟩ := ratio_bound r
  obtain ⟨nv,hv⟩ := ratio_bound s
  have ub : x (last h) ≤ (2^11*((2:ℝ)^bits)^24)^2 := by
    rw [pow_two]
    exact e.trans (mul_le_mul hu hv nv (by positivity))
  exact budget_to_bits x sq start B hb paid bits _ (2^bits) ub (by positivity) le_rfl
    (by positivity) le_rfl
end MRCN.Bypass
