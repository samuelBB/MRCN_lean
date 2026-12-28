import MRCN.BodyRange

/-! The rank segment after the guard. readRanks never rejects an
out-of-range rank (it falls back to the index and leaves the rejection to
the final re-encoding comparison), so the decision that matters is whether
the first n field values form a permutation list of 0, …, n−1. This file
proves that a permutation list is read back exactly, that every accepted
input has one, and declares a stack-friendly check equal to that
condition: enough fields, every rank below n, and pairwise distinct
values compared under any spelling. -/
set_option autoImplicit false
namespace MRCN.Incidence.Wiring.Header
open Split.InputParser Arrangement.Sweep.Raw

/-- The first n values form a permutation list of 0, …, n−1. -/
def IsPerm (n : ℕ) (ys : List ℕ) : Prop := ys.length = n ∧ ys.Nodup ∧ ∀ y ∈ ys, y < n

theorem ranks_isPerm {n : ℕ} (σ : Fin n ≃ Fin n) : IsPerm n (ranks σ) := by
  refine ⟨ranks_length σ, ?_, ?_⟩
  · exact List.nodup_ofFn.mpr (Fin.val_injective.comp σ.injective)
  · intro y hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
    exact (σ i).isLt

/-- A permutation list is read back as the permutation it spells. -/
theorem perm_readRanks {n : ℕ} {ys : List ℕ} (h : IsPerm n ys) :
    ∃ σ : Fin n ≃ Fin n, readRanks n ys = some σ ∧ ranks σ = ys := by
  obtain ⟨rfl, nd, lt⟩ := h
  let f : Fin ys.length → Fin ys.length := fun i => ⟨ys.get i, lt _ (List.get_mem ys i)⟩
  have inj : Function.Injective f := by
    intro i j e
    exact (List.Nodup.get_inj_iff nd).mp (congrArg Fin.val e)
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  have r : ranks σ = ys := by
    show List.ofFn (fun i => ys.get i) = ys
    exact List.ofFn_get ys
  have v := readRanks_value σ
  rw [r] at v
  exact ⟨σ, v, r⟩

/-- Every accepted input has a permutation list in its rank fields. -/
theorem decode_ranks (bits : List Bool) (f : Field) (rest : List Field)
    (h : FieldMachine.orderedFields bits = some (f :: rest, [])) {k : ℕ} {D : Diagram k}
    (d : decodeDiagram bits = some ⟨k, D⟩) :
    IsPerm (payloadNat f) ((rest.take (payloadNat f)).map payloadNat) := by
  have e := (decodeDiagram_iff bits D).mp d
  have r := readFields_ordered bits
  rw [h, e, diagramBits, readFields_value] at r
  simp only [List.map_cons, List.cons.injEq] at r
  obtain ⟨rfl, r⟩ := r
  rw [List.map_take, ← r, List.take_left' (ranks_length _)]
  exact ranks_isPerm _

/-! The declared check. -/

/-- Counting a copy of the header down one field at a time: true exactly
when there are at least n fields. -/
def enough : List Bool → List Field → Bool
  | c, fs => match (dec c).1, fs with
    | none, _ => true
    | some _, [] => false
    | some c', _ :: fs' => enough c' fs'

theorem enough_spec (c : List Bool) (fs : List Field) :
    enough c fs = true ↔ payloadNat c ≤ fs.length := by
  induction fs generalizing c with
  | nil =>
    rcases e : (dec c).1 with _ | c'
    · simp [enough, e, (dec_none c).mp e]
    · obtain ⟨v, -, -⟩ := dec_some c c' e
      simp [enough, e]
      omega
  | cons g fs ih =>
    rcases e : (dec c).1 with _ | c'
    · simp [enough, e, (dec_none c).mp e]
    · obtain ⟨v, -, -⟩ := dec_some c c' e
      unfold enough
      simp only [e]
      rw [ih, List.length_cons]
      omega

private theorem pn_nil : payloadNat [] = 0 := rfl

private theorem pn_cons (b : Bool) (bs : List Bool) :
    payloadNat (b :: bs) = 2 * payloadNat bs + b.toNat := Nat.bit_val _ _

/-- Equality of values under any spelling, low bit first. -/
def same : List Bool → List Bool → Bool
  | [], bs => bs.all (· = false)
  | as, [] => as.all (· = false)
  | a :: as, b :: bs => (a == b) && same as bs

theorem all_false (bs : List Bool) : bs.all (· = false) = true ↔ payloadNat bs = 0 := by
  induction bs with
  | nil => simp [payloadNat]
  | cons b bs ih =>
    rw [List.all_cons, Bool.and_eq_true, ih, pn_cons]
    cases b <;> simp

theorem same_spec (as bs : List Bool) : same as bs = true ↔ payloadNat as = payloadNat bs := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => simp [same, payloadNat]
    | cons b bs => rw [same, all_false, pn_nil]; omega
  | cons a as ih =>
    cases bs with
    | nil =>
      rw [same]
      · rw [all_false, pn_nil]
      · simp
    | cons b bs =>
      rw [same, Bool.and_eq_true, ih, pn_cons, pn_cons]
      cases a <;> cases b <;> simp <;> omega

/-- Every rank differs in value from each later rank. -/
def distinct : List Field → Bool
  | [] => true
  | r :: rs => rs.all (fun s => !same r s) && distinct rs

theorem distinct_spec (rs : List Field) : distinct rs = true ↔ (rs.map payloadNat).Nodup := by
  induction rs with
  | nil => simp [distinct]
  | cons r rs ih =>
    simp only [distinct, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', ih, List.map_cons,
      List.nodup_cons, List.mem_map, not_exists, not_and]
    constructor
    · rintro ⟨a, b⟩
      refine ⟨fun s hs e => ?_, b⟩
      have := a s hs
      rw [Bool.eq_false_iff] at this
      exact this ((same_spec r s).mpr e.symm)
    · rintro ⟨a, b⟩
      refine ⟨fun s hs => ?_, b⟩
      rw [Bool.eq_false_iff]
      intro q
      exact a s hs ((same_spec r s).mp q).symm

/-- Enough fields, each of the first n below n, pairwise distinct. -/
def rankCheck (f : Field) (rest : List Field) : Bool :=
  let rs := rest.take (payloadNat f)
  enough f rest && rs.all (fun r => (leq false r f).1) && distinct rs

theorem rankCheck_spec (f : Field) (rest : List Field) :
    rankCheck f rest = true ↔ IsPerm (payloadNat f) ((rest.take (payloadNat f)).map payloadNat) := by
  have below : ∀ r, (leq false r f).1 = true ↔ payloadNat r < payloadNat f := by
    intro r
    rw [leq_spec]
    simp only [Bool.not_false, Bool.toNat_true]
    omega
  simp only [rankCheck, Bool.and_eq_true, enough_spec, List.all_eq_true, below, distinct_spec, IsPerm,
    List.length_map, List.length_take, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  constructor
  · rintro ⟨⟨a, b⟩, c⟩
    exact ⟨by omega, c, b⟩
  · rintro ⟨a, c, b⟩
    exact ⟨⟨by omega, b⟩, c⟩

/-- A failed rank check is a sound early rejection of the decoder. -/
theorem decode_rankCheck (bits : List Bool) (f : Field) (rest : List Field)
    (h : FieldMachine.orderedFields bits = some (f :: rest, [])) (r : rankCheck f rest = false) :
    decodeDiagram bits = none := by
  cases d : decodeDiagram bits with
  | none => rfl
  | some p =>
    obtain ⟨k, D⟩ := p
    have := (rankCheck_spec f rest).mpr (decode_ranks bits f rest h d)
    rw [r] at this
    cases this

end MRCN.Incidence.Wiring.Header
