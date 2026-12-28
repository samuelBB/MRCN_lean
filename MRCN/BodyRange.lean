import MRCN.HeaderGuard

/-! Declared layer for the first body step after the header guard. With
the header f (value n), skipFields n rank fields by counting a copy of f down,
then check every word field k against n − 1, i.e. k + 1 < n. This is
exactly readWord's bodyRange condition. The counter and comparisons are
binary; no work is sized by n beyond the n fields actually present. -/
set_option autoImplicit false
namespace MRCN.Incidence.Wiring.Header
open Split.InputParser

/-- Decrement a low-bit-first numeral; none on value zero. The charge is
one more than the number of trailing zeros popped. -/
def dec : List Bool → Option (List Bool) × ℕ
  | [] => (none, 1)
  | true :: bs => (some (false :: bs), 1)
  | false :: bs => let r := dec bs; (r.1.map (true :: ·), r.2 + 1)

theorem dec_none (bs : List Bool) : (dec bs).1 = none ↔ payloadNat bs = 0 := by
  induction bs with
  | nil => simp [dec, payloadNat]
  | cons b bs ih =>
    cases b
    · simp [dec, ih, payloadNat, Nat.bit_val]
    · simp [dec, payloadNat, Nat.bit_val]

theorem dec_some (bs c : List Bool) (h : (dec bs).1 = some c) :
    payloadNat c + 1 = payloadNat bs ∧ c.length = bs.length ∧
      (dec bs).2 + c.count false = bs.count false + 2 := by
  induction bs generalizing c with
  | nil => simp [dec] at h
  | cons b bs ih =>
    cases b
    · simp only [dec, Option.map_eq_some_iff] at h
      obtain ⟨c', e, rfl⟩ := h
      obtain ⟨v, l, p⟩ := ih c' e
      simp only [dec, payloadNat, Nat.bit_val, List.length_cons, List.count_cons, e] at v l p ⊢
      simp
      omega
    · simp only [dec, Option.some.injEq] at h
      subst h
      simp [dec, payloadNat, Nat.bit_val]
      omega

theorem dec_charge (bs : List Bool) : (dec bs).2 ≤ bs.length + 1 := by
  induction bs with
  | nil => simp [dec]
  | cons b bs ih => cases b <;> simp [dec]; omega

/-- Skip as many fields as the counter's value, moving 2|f|+1 cells each. -/
def skipFields : List Bool → List Field → List Field × ℕ
  | _, [] => ([], 1)
  | c, f :: fs =>
    match dec c with
    | (none, d) => (f :: fs, d + 1)
    | (some c', d) => let r := skipFields c' fs; (r.1, r.2 + d + 2*f.length + 2)

theorem skipFields_spec (c : List Bool) (fs : List Field) : (skipFields c fs).1 = fs.drop (payloadNat c) := by
  induction fs generalizing c with
  | nil => simp [skipFields]
  | cons f fs ih =>
    rcases e : dec c with ⟨_ | c', d⟩
    · have z := (dec_none c).mp (by rw [e])
      simp [skipFields, e, z]
    · obtain ⟨v, -, -⟩ := dec_some c c' (by rw [e])
      simp only [skipFields, e, ih]
      rw [← v]
      rfl

theorem skipFields_charge (c : List Bool) (fs : List Field) :
    (skipFields c fs).2 ≤ c.count false + c.length + 4*fs.length + 2*(fs.map List.length).sum + 2 := by
  induction fs generalizing c with
  | nil => simp [skipFields]
  | cons f fs ih =>
    rcases e : dec c with ⟨_ | c', d⟩
    · have := dec_charge c
      rw [e] at this
      simp only [skipFields, e, List.length_cons, List.map_cons, List.sum_cons]
      omega
    · obtain ⟨-, l, p⟩ := dec_some c c' (by rw [e])
      rw [e] at p
      have := ih c'
      simp only [skipFields, e, List.length_cons, List.map_cons, List.sum_cons]
      omega

/-- Check k + 1 ≤ d for every field, restoring d after each comparison. -/
def words (d : List Bool) : List Field → Bool × ℕ
  | [] => (true, 1)
  | k :: ks =>
    let r := leq false k d
    if r.1 then let s := words d ks; (s.1, s.2 + 2*r.2) else (false, 2*r.2)

theorem words_spec (d : List Bool) (ks : List Field) :
    (words d ks).1 = true ↔ ∀ k ∈ ks, payloadNat k + 1 ≤ payloadNat d := by
  induction ks with
  | nil => simp [words]
  | cons k ks ih =>
    have l := leq_spec false k d
    simp only [Bool.not_false, Bool.toNat_true] at l
    by_cases h : (leq false k d).1 = true
    · simp [words, h, ih, l.mp h]
    · simp only [words, h, if_false, Bool.false_eq_true, false_iff, List.mem_cons, not_forall]
      exact ⟨k, Or.inl rfl, fun q => h (l.mpr q)⟩

theorem words_charge (d : List Bool) (ks : List Field) :
    (words d ks).2 ≤ 2*(ks.map List.length).sum + 2*ks.length*(d.length + 1) + 1 := by
  induction ks with
  | nil => simp [words]
  | cons k ks ih =>
    have c := leq_charge false k d
    have mx : max k.length d.length ≤ k.length + d.length := by omega
    simp only [words, List.map_cons, List.sum_cons, List.length_cons]
    split <;> nlinarith [ih, c, mx]

/-- The body bodyRange step: skipFields n rank fields, then check every word field
against n − 1. Charges: copy the header (2|f|), skipFields, one decrement, words. -/
def bodyRange (f : Field) (rest : List Field) : Bool × ℕ :=
  let s := skipFields f rest
  match dec f with
  | (none, d) => (s.1.isEmpty, 2*f.length + s.2 + d)
  | (some n', d) => let w := words n' s.1; (w.1, 2*f.length + s.2 + d + w.2)

theorem readWord_isSome (n : ℕ) (xs : List ℕ) :
    (readWord n xs).isSome = true ↔ ∀ k ∈ xs, k + 1 < n := by
  unfold readWord
  split <;> simp_all

theorem bodyRange_spec (f : Field) (rest : List Field) :
    (bodyRange f rest).1 = (readWord (payloadNat f) ((rest.map payloadNat).drop (payloadNat f))).isSome := by
  rw [Bool.eq_iff_iff, readWord_isSome, ← List.map_drop]
  unfold bodyRange
  rcases e : dec f with ⟨_ | n', d⟩
  · have z := (dec_none f).mp (by rw [e])
    simp only [skipFields_spec, z, List.drop_zero, List.isEmpty_iff, List.mem_map, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂]
    constructor
    · rintro rfl; simp
    · intro h
      rcases rest with _ | ⟨g, rest⟩
      · rfl
      · exact absurd (h g (by simp)) (by omega)
  · obtain ⟨v, -, -⟩ := dec_some f n' (by rw [e])
    simp only [words_spec, skipFields_spec, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    constructor <;> intro h k hk <;> have := h k hk <;> omega

/-- A failed range check is a sound early rejection of the decoder. -/
theorem decode_range (bits : List Bool) (f : Field) (rest : List Field)
    (h : FieldMachine.orderedFields bits = some (f :: rest, []))
    (r : (bodyRange f rest).1 = false) : decodeDiagram bits = none := by
  have w : readWord (payloadNat f) ((rest.map payloadNat).drop (payloadNat f)) = none := by
    have := bodyRange_spec f rest
    rw [r] at this
    cases e : readWord (payloadNat f) ((rest.map payloadNat).drop (payloadNat f)) with
    | none => rfl
    | some x => rw [e] at this; simp at this
  have b : readBody (payloadNat f) (rest.map payloadNat) = none := by
    unfold readBody
    simp [w]
  rw [decodeDiagram_guarded, h]
  dsimp only
  rw [guard_spec]
  dsimp only
  by_cases hp : payloadNat f ≤ bits.length
  · rw [if_pos hp]
    simp only [b]
  · rw [if_neg hp]

theorem drop_sum_le (n : ℕ) (l : List ℕ) : (l.drop n).sum ≤ l.sum := by
  induction l generalizing n with
  | nil => simp
  | cons x l ih =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [List.drop_succ_cons, List.sum_cons]
      have := ih n
      omega

/-- Quadratic declared charge on inputs whose fields fit in m cells. -/
theorem bodyRange_charge (f : Field) (rest : List Field) (m : ℕ) (hf : f.length ≤ m)
    (hr : rest.length ≤ m) (hs : (rest.map List.length).sum ≤ m) :
    (bodyRange f rest).2 ≤ 2*m*m + 15*m + 6 := by
  have sk := skipFields_charge f rest
  have cf : f.count false ≤ f.length := List.count_le_length
  have dc := dec_charge f
  unfold bodyRange
  rcases e : dec f with ⟨_ | n', d⟩
  · rw [e] at dc
    simp only at dc
    dsimp only
    nlinarith
  · obtain ⟨-, l, -⟩ := dec_some f n' (by rw [e])
    rw [e] at dc
    simp only at dc
    have w := words_charge n' (skipFields f rest).1
    rw [skipFields_spec] at w
    have dl : (rest.drop (payloadNat f)).length ≤ m := by simp; omega
    have ds : ((rest.drop (payloadNat f)).map List.length).sum ≤ m := by
      rw [List.map_drop]
      exact (drop_sum_le _ _).trans hs
    dsimp only
    have : (rest.drop (payloadNat f)).length * (n'.length + 1) ≤ m * (m + 1) :=
      Nat.mul_le_mul dl (by omega)
    rw [skipFields_spec]
    linarith [this, w, sk, cf, dc, ds, dl, hf, hr, hs]

end MRCN.Incidence.Wiring.Header
