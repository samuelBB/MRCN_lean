import MRCN.IncidenceBits

/-! Size bounds including the binary weights and the doubled cutoff. -/
set_option autoImplicit false
namespace MRCN.Incidence.Wiring
open Compute

def volume (d : Input) := d.witnesses + d.lines + d.signs.length

private theorem square_fee {x c : ℕ} (h : x < c) : x^2 + 1 ≤ c^2 := by
  nlinarith

private theorem cutoff_bound {m s w c : ℕ} (h : 4*s+3*m < c) (hw : w ≤ c^2) :
    twiceThreshold m s w ≤ 5 * c^6 := by
  have hc : 1 ≤ c := by omega
  have h2 : c ≤ c^2 := by nlinarith
  have h4 : c^4 ≤ c^6 := Nat.pow_le_pow_right hc (by decide)
  calc
    twiceThreshold m s w ≤ c*c*(c^2)^2 + 2*c^2*(c^2+c*c) := by
      unfold twiceThreshold
      gcongr <;> omega
    _ = c^6 + 4*c^4 := by ring
    _ ≤ 5*c^6 := by omega

/-- A uniform field width that is linear in the bit width of the input counts. -/
def fieldWidth (k : ℕ) := (k+13)*6+3

theorem output_fields (d : Input) (bounded : (compile d).Bounded)
    (k : ℕ) (h : volume d < 2^k) :
    (compile d).vertices < 2^fieldWidth k ∧
    (compile d).twiceCutoff < 2^fieldWidth k ∧
    ∀ e ∈ (compile d).edges, e.1 < 2^fieldWidth k ∧ e.2.1 < 2^fieldWidth k ∧
      e.2.2 < 2^fieldWidth k := by
  let c := 2^(k+13)
  have ec : c = 2^k * 8192 := by unfold c; rw [pow_add]; rfl
  have big : 5*c^6 < 2^fieldWidth k := by
    rw [fieldWidth,pow_add,pow_mul]
    change 5*c^6 < c^6*8
    have : 0 < c := by unfold c; positivity
    nlinarith [show 0 < c^6 by positivity]
  have hc : 1 ≤ c := by unfold c; exact Nat.one_le_pow _ _ (by decide)
  have h2 : c^2 < 2^fieldWidth k := by
    have := Nat.pow_le_pow_right hc (show 2 ≤ 6 by decide)
    omega
  unfold volume at h
  have hv : 51*(compile d).vertices < c := by rw [vertex_count]; omega
  have hv' : (compile d).vertices < 2^fieldWidth k := by
    have : c ≤ c^2 := by nlinarith
    omega
  refine ⟨hv',?_,?_⟩
  · have m := table_count d
    rw [test_count] at m
    have s := table_signs_le d
    have small : 4*weightSum (table d)+3*(table d).length < c := by omega
    exact lt_of_le_of_lt (cutoff_bound small (square_fee small)) big
  · obtain ⟨ok,w,_,_,hw,wt⟩ := bounded
    intro e he
    have ends := ok e he
    refine ⟨ends.1.trans hv',ends.2.trans hv',?_⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp he
    have hw' := (wt ⟨i,hi⟩).2
    unfold Output.weight at hw'
    have bound := square_fee hv
    rw [mul_pow] at bound
    have : 13 < c^2 := by have : 13 < c := by omega
                          nlinarith
    dsimp only at hw'
    omega

theorem output_size (d : Input) (bounded : (compile d).Bounded)
    (k : ℕ) (h : volume d < 2^k) :
    (outputBits (compile d)).length ≤
      (504*(d.lines+d.signs.length)*3+2)*(2*fieldWidth k+2)+1 := by
  obtain ⟨v,cut,edges⟩ := output_fields d bounded k h
  refine (packed_size id (compile d).edges _ _ _ v cut edges).trans ?_
  have := edge_count_le d
  gcongr

theorem source_size (d : Input) (wf : d.WellFormed) (k : ℕ)
    (h : volume d + 1 < 2^k) :
    (sourceBits d).length ≤ (d.signs.length*3+2)*(2*k+2)+1 := by
  unfold volume at h
  refine packed_size signCode d.signs _ _ k (by omega) (by omega) ?_
  rintro ⟨i,v,b⟩ mem
  have := wf i v b mem
  have bit : b.toNat ≤ 1 := by cases b <;> decide
  simp only [signCode]
  omega

end MRCN.Incidence.Wiring
