import MRCN.Bands
set_option autoImplicit false
noncomputable section
namespace MRCN.Bypass
open Cells Envelopes Finset
variable {h i j d n : ℕ} {g : ℕ → Bool}

theorem live_ends (e : Path h g i j d) : Live h g i ∧ Live h g j := by
  induction e with
  | edge a u v => exact ⟨⟨(ordered a).1.le.trans (ordered a).2,u⟩,⟨(ordered a).2,v⟩⟩
  | append _ _ p q => exact ⟨p.1,q.2⟩

theorem local_bits (bits : ℕ) (P : Program ((2:ℝ)^bits) h g) (a : Path h g i j d) :
    2^d < 22+48*bits := by
  obtain ⟨x,sq,r⟩ := arithmetic P
  obtain ⟨u,v⟩ := live_ends a
  obtain ⟨t⟩ := (r j v).2
  obtain ⟨f,k,ef,ek,e⟩ := terminal_bound t
  obtain ⟨_,hf⟩ := ratio_bound ef
  obtain ⟨nk,hk⟩ := ratio_bound ek
  have b := (r i u).1
  have l : (2:ℝ)^(2^d : ℕ) < x j := lt_of_le_of_lt
    (pow_le_pow_left₀ (by norm_num) b.le _) (path_growth x sq a (by linarith))
  have y : (2:ℝ)^(2^d : ℕ) < (2^11*((2:ℝ)^bits)^24)^2 :=
    l.trans_le (e.trans (by rw [pow_two];exact mul_le_mul hf hk nk (by positivity)))
  rw [← pow_mul,← pow_add,← pow_mul,pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)] at y
  omega

theorem all_bands (bits : ℕ) (P : Program ((2:ℝ)^bits) h g)
    (size : n ≤ h) (bill : 16*(n+1)*loss h g ≤ 2^h*(h+1)) :
    2^(2^n / 2) < 22+48*bits := by
  obtain ⟨i,j,d,a,u⟩ := band_path size bill
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) (local_bits bits P a)

variable {I : Type} [Fintype I] (owner : I → Option ℕ)
open scoped Classical

theorem cost_of_erasure (f : I → ℝ) (nn : ∀ i, 0 ≤ f i)
    {B : ℝ} (pos : 0 < B)
    (mapped : ∀ v, g v = true → ∃ i, owner i = some v ∧
      32*B*price h v ≤ (2:ℝ)^h*f i)
    (bound : (n+1:ℝ)*(∑ i, f i) ≤ 2*B*(h+1:ℝ)) :
    16*(n+1)*loss h g ≤ 2^h*(h+1) := by
  let F := fun v i => if owner i = some v then f i else 0
  let s := range (last h+1)
  have nn' (v i) : 0 ≤ F v i := by unfold F;split;exact nn _;exact le_rfl
  have col (i) : (∑ v ∈ s, F v i) ≤ f i := by
    cases e : owner i with
    | none => simpa [F,e] using nn i
    | some x =>
      simp only [F,e,Option.some.injEq,sum_ite_eq]
      split;exact le_rfl;exact nn i
  have row (v) : 32*B*((if g v then price h v else 0 : ℕ):ℝ) ≤ 2^h*∑ i, F v i := by
    split
    · obtain ⟨i,ei,hi⟩ := mapped v ‹_›
      have u := summand (F v) (nn' v) (mem_univ i)
      rw [show F v i = f i by simp [F,ei]] at u
      exact hi.trans (mul_le_mul_of_nonneg_left u (by positivity))
    · simp only [Nat.cast_zero,mul_zero]
      exact mul_nonneg (by positivity) (sum_nonneg (fun i _ => nn' v i))
  have spent : 32*B*(loss h g:ℝ) ≤ 2^h * ∑ i, f i := by
    have t := sum_le_sum (s:=s) fun v _ => row v
    rw [← mul_sum,← mul_sum,sum_comm] at t
    unfold loss
    rw [← sum_charge,Nat.cast_sum]
    exact t.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => col i) (by positivity))
  have r : 16*(n+1:ℝ)*loss h g ≤ 2^h*(h+1:ℝ) := by
    apply le_of_mul_le_mul_left _ pos
    linarith only [mul_le_mul_of_nonneg_left spent (show (0:ℝ) ≤ n+1 by positivity),
      mul_le_mul_of_nonneg_left bound (show (0:ℝ) ≤ 2^h by positivity)]
  exact_mod_cast r
end MRCN.Bypass
