import MRCN.ETRWeighted

/-!
# MRCN is in ∃ℝ, packaged (2.1)

Complexity classes are relative to explicit syntax, not Turing machines.
`ETRMember P size` says there is a map to `ETR.Form` that is correct
(`P a ↔ Holds (F a)`) with output size at most `c·(size a + 1)^d`. The map's
computation cost is not part of this definition; the formula builder is a
direct structural recursion. `FormulaTape` gives the map on a Turing machine.

`mrcn_member`: the threshold problem on encoded inputs is in this class.
The instance is `(g, K)` with `g` well formed and `K ≤ maxrcr`. Its size is
`g.size + log₂ K`, the input bits plus the threshold bit length. The bound
is `400·(s+1)^3`. The lower bounds `labels_lt` and `edges_le` read
everything from the input bits.
-/

set_option autoImplicit false
noncomputable section
namespace MRCN.ETR
open Split.Encoded

/-- Membership in ∃ℝ relative to the explicit syntax `ETR.Form`. -/
def ETRMember {α : Type} (P : α → Prop) (size : α → ℕ) : Prop :=
  ∃ F : α → Form, ∃ c d : ℕ, (∀ a, P a ↔ Holds (F a)) ∧ ∀ a, (F a).size ≤ c * (size a + 1) ^ d

/-- The rectilinear threshold problem on encoded inputs. -/
def MRCN (a : Input × ℕ) : Prop :=
  ∃ h : Arrangement.Serial.Wf a.1, (a.2 : ℝ) ≤ Split.opt Split.straight (Arrangement.Serial.graph a.1 h)

/-- Input bits plus the bit length of the threshold. -/
def isize (a : Input × ℕ) : ℕ := a.1.size + Nat.log 2 a.2

theorem lt_two_pow_bits : ∀ x : ℕ, x < 2 ^ x.bits.length
  | 0 => by simp
  | x + 1 => by
    have ih := lt_two_pow_bits ((x + 1) / 2)
    rcases Nat.mod_two_eq_zero_or_one (x + 1) with h2 | h2
    · have q0 : (x + 1) / 2 ≠ 0 := by omega
      have hx : x + 1 = 2 * ((x + 1) / 2) := by omega
      rw [hx, Nat.bit0_bits _ q0, List.length_cons, pow_succ]
      omega
    · have hx : x + 1 = 2 * ((x + 1) / 2) + 1 := by omega
      rw [hx, Nat.bit1_bits, List.length_cons, pow_succ]
      omega
  decreasing_by omega

theorem natField_bits (x : ℕ) : x.bits.length ≤ (Input.natField x).length := by
  simp [Input.natField]

theorem edgeFields_ge : ∀ es : List (ℕ × ℕ), es.length ≤ (Input.edgeFields es).length ∧
    ∀ e ∈ es, e.1.bits.length ≤ (Input.edgeFields es).length ∧
      e.2.bits.length ≤ (Input.edgeFields es).length
  | [] => by simp [Input.edgeFields]
  | e :: es => by
    obtain ⟨l, r⟩ := edgeFields_ge es
    have a := natField_bits e.1
    have b := natField_bits e.2
    simp only [Input.edgeFields, List.length_cons, List.length_append, List.mem_cons]
    refine ⟨by omega, ?_⟩
    rintro f (rfl | hf)
    · omega
    · have := r f hf
      omega

theorem edges_le (g : Input) : g.edges.length ≤ g.size := by
  have := (edgeFields_ge g.edges).1
  simp only [Input.size, Input.bits, List.length_append]
  omega

theorem labels_lt (g : Input) : ∀ e ∈ g.edges, e.1 < 2 ^ g.size ∧ e.2 < 2 ^ g.size := by
  intro e he
  have := (edgeFields_ge g.edges).2 e he
  have s : (Input.edgeFields g.edges).length ≤ g.size := by
    simp only [Input.size, Input.bits, List.length_append]
    omega
  exact ⟨(lt_two_pow_bits _).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)),
    (lt_two_pow_bits _).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))⟩

theorem log_double (K : ℕ) : Nat.log 2 (2 * K) ≤ Nat.log 2 K + 1 := by
  have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) K
  have l := log_lt_of_lt (n := 2 * K) (t := Nat.log 2 K + 2)
    (by rw [pow_succ]; omega) (by omega)
  omega

/-- The rectilinear threshold problem is in ∃ℝ (explicit-syntax model). -/
theorem mrcn_member : ETRMember MRCN isize := by
  classical
  refine ⟨fun a => if Arrangement.Serial.Wf a.1 then formula a.1 a.2 else .lt (.const 0),
    400, 3, fun a => ?_, fun a => ?_⟩
  · by_cases h : Arrangement.Serial.Wf a.1
    · simp only [MRCN, h, if_true, exists_true_left]
      exact member a.1 h a.2
    · simp only [h, if_false]
      constructor
      · rintro ⟨w, _⟩
        exact absurd w h
      · rintro ⟨x, hx⟩
        simp [Form.eval, Poly.eval] at hx
  · show (if Arrangement.Serial.Wf a.1 then formula a.1 a.2 else Form.lt (Poly.const 0)).size ≤ _
    split
    · set s := isize a
      have hM := edges_le a.1
      have hm : a.1.edges.length ≤ 2 ^ a.1.size :=
        hM.trans (Nat.lt_two_pow_self).le
      have b := formula_size a.1 a.1.size a.1.size a.2 (labels_lt a.1) hm
      have hl := log_double a.2
      have hs : a.1.size + Nat.log 2 a.2 = s := rfl
      have hMs : a.1.edges.length ≤ s := by omega
      have hgs : a.1.size ≤ s := by omega
      have key : a.1.edges.length * a.1.edges.length * (52 * (a.1.size + 2 * a.1.size + 2) + 50) ≤
          s * s * (156 * s + 154) := by
        have := Nat.mul_le_mul hMs hMs
        exact Nat.mul_le_mul this (by omega)
      have cube : s * s * (156 * s + 154) + s + 7 ≤ 400 * (s + 1) ^ 3 := by
        nlinarith [Nat.zero_le s]
      omega
    · simp [Form.size, Poly.size]
      nlinarith [Nat.zero_le (isize a), Nat.one_le_pow 3 (isize a + 1) (by omega)]

end MRCN.ETR
