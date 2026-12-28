import MRCN.StackReader

/-! The decoder as one machine. From the raw bits on a stack it reads the
fields, checks that they spell a wiring diagram and leaves the header, the
number of swaps and the table bits in registers. It accepts exactly the
inputs that decodeDiagram accepts, in cubic time on every input. -/
set_option autoImplicit false
namespace MRCN.Machines.Wire
open Prog Incidence.Wiring Arrangement.Sweep.Raw
open Reg

/-- The input alone, low index on top of the third work stack. -/
def input (x : List Bool) : Stacks (Work Reg) Cell := Function.update (enc blank) (.inr 2) (word x)

theorem input_eq (x : List Bool) : input x = rd [] [] [] (word x) := by
  have := enc_lay blank (a := F) (b := D) (by decide) (word x)
  exact this.symm

theorem rd_loaded (l : List ℕ) : rd l [] [] [] = enc (Function.update blank F l) := by
  have := enc_lay (Function.update blank F l) (a := F) (b := D) (by decide) []
  have z : Function.update (enc (Function.update blank F l)) (.inr 2 : Work Reg) [] = enc (Function.update blank F l) :=
    Function.update_eq_self (Sum.inr 2 : Work Reg) (enc (Function.update blank F l))
  rw [z] at this
  rw [← this]
  funext k
  rcases k with k | i
  · cases k <;> simp [lay, blank, row]
  · fin_cases i <;> rfl

def decoder : Machine Bool := reader.bind fun a => if a = true then diagram else ret false

/-- Bound on the clock for input length m. -/
def decoderTime (m : ℕ) : ℕ := 13*m + 14 + (20*(m*m) + 80*m + 50) * unit (2*m + 4)

theorem field_small {x : ℕ} {xs : List ℕ} (h : x ∈ xs) : x.bits.length ≤ (encodeFields xs).length := by
  induction xs with
  | nil => simp at h
  | cons y xs ih =>
    rw [fields_cons]
    rcases List.mem_cons.mp h with rfl | h
    · simp [Split.Encoded.Input.natField]; omega
    · have := ih h; simp; omega

theorem lt_pow_bits (x : ℕ) : x < 2^x.bits.length := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases h : x = 0
    · subst h; simp
    · rw [bits_pos h, List.length_cons, pow_succ]
      have := ih (x/2) (by omega)
      omega

theorem decoder_runs (x : List Bool) :
    ∃ ok s', Runs decoder (input x) ok s' (decoderTime x.length) ∧
      (ok = true ↔ ∃ (n : ℕ) (D : Diagram n), x = diagramBits D) ∧
      ∀ (n : ℕ) (D : Diagram n), x = diagramBits D →
        s' = enc (checked n (ranks D.initial ++ D.word.map Subtype.val)) := by
  rw [input_eq]
  rcases reader_runs x with ⟨xs, e, r⟩ | ⟨no, s', r⟩
  · have hl : xs.length ≤ x.length := by rw [e, encodeFields_eq]; exact Split.Encoded.Input.vertexFields_length xs
    have hx : ∀ y ∈ xs, y ≤ 2^x.length := fun y h =>
      (lt_pow_bits y).le.trans (Nat.pow_le_pow_right (by norm_num) (by rw [e]; exact field_small h))
    have hL : x.length ≤ 2^x.length := Nat.lt_two_pow_self.le
    have hM : (2^x.length + 2)*(2^x.length + 2) ≤ 2^(2*x.length + 4) := by
      have p : 1 ≤ 2^x.length := Nat.one_le_two_pow
      have q : 2^(2*x.length + 4) = 16*(2^x.length*2^x.length) := by rw [pow_add, two_mul, pow_add]; ring
      rw [q]
      nlinarith
    obtain ⟨ok, v', d, a, g⟩ := diagram_does xs hx hl hL hM
    rw [rd_loaded] at r
    refine ⟨ok, enc v', Runs.to (p := decoder) (Runs.bind r d.run) rfl rfl le_rfl, a.trans ?_, ?_⟩
    · constructor
      · rintro ⟨n, ys, rfl, s⟩
        obtain ⟨D, rfl⟩ := (spells_iff ys).mp s
        exact ⟨n, D, e⟩
      · rintro ⟨n, D, h⟩
        exact ⟨n, _, fields_injective (e.symm.trans h), (spells_iff _).mpr ⟨D, rfl⟩⟩
    · intro n D h
      have e' := fields_injective (e.symm.trans h)
      rw [g n _ e' (a.mpr ⟨n, _, e', (spells_iff _).mpr ⟨D, rfl⟩⟩)]
  · refine ⟨false, s', Runs.to (p := decoder) (Runs.bind r (Runs.ret _ _)) rfl rfl
      (by unfold decoderTime; exact Nat.le_add_right _ _), ?_, ?_⟩
    · simp only [Bool.false_eq_true, false_iff]
      rintro ⟨n, D, h⟩
      exact no _ h
    · intro n D h; exact absurd h (no _)

/-- Acceptance is success of decodeDiagram. -/
theorem decoder_decides (x : List Bool) :
    ∃ s', Runs decoder (input x) (decodeDiagram x).isSome s' (decoderTime x.length) := by
  obtain ⟨ok, s', r, a, -⟩ := decoder_runs x
  refine ⟨s', r.to ?_ rfl le_rfl⟩
  rw [Bool.eq_iff_iff, a, Option.isSome_iff_exists]
  constructor
  · rintro ⟨n, D, h⟩; exact ⟨⟨n, D⟩, (decodeDiagram_iff x D).mpr h⟩
  · rintro ⟨⟨n, D⟩, h⟩; exact ⟨n, D, (decodeDiagram_iff x D).mp h⟩

end MRCN.Machines.Wire
