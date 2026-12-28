import MRCN.HeaderGuard

/-! A five-stack machine for the header guard. Each transition inspects
the control and stack tops and makes at most one edit on each stack.
Stacks: the ordered field stack, the unread original bits, the read
original bits (retained, reversed), a low-bit-first counter and a scratch
stack. Phase one counts the original bits; phase two compares the header
with the counter. The header value never sizes any work. -/
set_option autoImplicit false
namespace MRCN.Incidence.Wiring.Header.Machine
open Split.InputParser

inductive St where
  | count | carry | setOne | unload
  | scan (acc : Bool) | bit (acc : Bool) | ctrBit (acc a : Bool) | tail (acc : Bool)
  | accept | reject
  deriving DecidableEq, Repr

structure Cfg where
  state : St
  fields : List Bool
  orig : List Bool
  seen : List Bool
  ctr : List Bool
  tmp : List Bool

open St

def step (c : Cfg) : Cfg :=
  match c.state with
  | count => match c.orig with
    | [] => ⟨scan true, c.fields, [], c.seen, c.ctr, c.tmp⟩
    | b :: o => ⟨carry, c.fields, o, b :: c.seen, c.ctr, c.tmp⟩
  | carry => match c.ctr with
    | true :: r => ⟨carry, c.fields, c.orig, c.seen, r, false :: c.tmp⟩
    | false :: r => ⟨setOne, c.fields, c.orig, c.seen, r, c.tmp⟩
    | [] => ⟨setOne, c.fields, c.orig, c.seen, [], c.tmp⟩
  | setOne => ⟨unload, c.fields, c.orig, c.seen, true :: c.ctr, c.tmp⟩
  | unload => match c.tmp with
    | b :: r => ⟨unload, c.fields, c.orig, c.seen, b :: c.ctr, r⟩
    | [] => ⟨count, c.fields, c.orig, c.seen, c.ctr, []⟩
  | scan acc => match c.fields with
    | [] => ⟨reject, [], c.orig, c.seen, c.ctr, c.tmp⟩
    | false :: r => ⟨tail acc, r, c.orig, c.seen, c.ctr, c.tmp⟩
    | true :: r => ⟨bit acc, r, c.orig, c.seen, c.ctr, c.tmp⟩
  | bit acc => match c.fields with
    | [] => ⟨reject, [], c.orig, c.seen, c.ctr, c.tmp⟩
    | a :: r => ⟨ctrBit acc a, r, c.orig, c.seen, c.ctr, a :: c.tmp⟩
  | ctrBit acc a => match c.ctr with
    | [] => ⟨scan (acc && !a), c.fields, c.orig, c.seen, [], c.tmp⟩
    | b :: r => ⟨scan (if a = b then acc else b), c.fields, c.orig, c.seen, r, c.tmp⟩
  | tail acc => match c.ctr with
    | [] => ⟨if acc then accept else reject, c.fields, c.orig, c.seen, [], c.tmp⟩
    | b :: r => ⟨tail (acc || b), c.fields, c.orig, c.seen, r, c.tmp⟩
  | accept => c
  | reject => c

/-- Exactly n transitions lead from a to b. A structure, so that
unification never unfolds the iterate. -/
structure Reach (a b : Cfg) (n : ℕ) : Prop where
  run : step^[n] a = b

theorem Reach.one (a : Cfg) : Reach a (step a) 1 := ⟨rfl⟩

theorem Reach.trans {a b c : Cfg} {m n : ℕ} (p : Reach a b m) (q : Reach b c n) :
    Reach a c (m+n) := ⟨by rw [Nat.add_comm, Function.iterate_add_apply, p.run, q.run]⟩

theorem Reach.cast {a b : Cfg} {m n : ℕ} (p : Reach a b m) (e : m = n) : Reach a b n :=
  e ▸ p

/-- Total stack cells. The control state is finite. -/
def space (c : Cfg) : ℕ :=
  c.fields.length + c.orig.length + c.seen.length + c.ctr.length + c.tmp.length

/-- Every configuration among the first n transitions from a uses at most B cells. -/
structure Stays (a : Cfg) (n B : ℕ) : Prop where
  bound : ∀ i ≤ n, space (step^[i] a) ≤ B

theorem Stays.mono {a : Cfg} {n B B' : ℕ} (h : Stays a n B) (e : B ≤ B') : Stays a n B' :=
  ⟨fun i hi => (h.bound i hi).trans e⟩

theorem Stays.cast {a : Cfg} {m n B : ℕ} (h : Stays a m B) (e : m = n) : Stays a n B :=
  e ▸ h

theorem Stays.one (a : Cfg) (B : ℕ) (h0 : space a ≤ B) (h1 : space (step a) ≤ B) :
    Stays a 1 B :=
  ⟨fun i hi => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
    · exact h0
    · exact h1⟩

theorem Stays.join {a b : Cfg} {m n B : ℕ} (p : Reach a b m) (h1 : Stays a m B)
    (h2 : Stays b n B) : Stays a (m+n) B :=
  ⟨fun i hi => by
    by_cases hm : i ≤ m
    · exact h1.bound i hm
    · obtain ⟨j, rfl⟩ : ∃ j, i = m + j := ⟨i - m, by omega⟩
      rw [Nat.add_comm, Function.iterate_add_apply, p.run]
      exact h2.bound j (by omega)⟩

/-- One transition, then a bounded run. -/
theorem Stays.first (a : Cfg) {n B : ℕ} (h0 : space a ≤ B) (h1 : space (step a) ≤ B)
    (h : Stays (step a) n B) : Stays a (1+n) B :=
  Stays.join (Reach.one a) (Stays.one a B h0 h1) h

/-- After a halting configuration the bound holds forever. -/
theorem always {a c : Cfg} {n B : ℕ} (p : Reach a c n) (h : Stays a n B) (hc : step c = c)
    (i : ℕ) : space (step^[i] a) ≤ B := by
  by_cases hi : i ≤ n
  · exact h.bound i hi
  · obtain ⟨j, rfl⟩ : ∃ j, i = n + j := ⟨i - n, by omega⟩
    rw [Nat.add_comm, Function.iterate_add_apply, p.run, Function.iterate_fixed hc]
    have := h.bound n le_rfl
    rwa [p.run] at this

/-! Phase one. -/

theorem unload_run (fs o s ctr : List Bool) (k : ℕ) :
    Reach ⟨unload, fs, o, s, ctr, List.replicate k false⟩
      ⟨count, fs, o, s, List.replicate k false ++ ctr, []⟩ (k+1) := by
  induction k generalizing ctr with
  | zero => exact ⟨rfl⟩
  | succ k ih =>
    have h := (Reach.one ⟨unload, fs, o, s, ctr, List.replicate (k+1) false⟩).trans (ih (false :: ctr))
    have e : List.replicate k false ++ false :: ctr = List.replicate (k+1) false ++ ctr := by
      simp [List.replicate_succ']
    rw [e] at h
    exact h.cast (by omega)

theorem carry_run (fs o s ctr : List Bool) (k : ℕ) :
    Reach ⟨carry, fs, o, s, ctr, List.replicate k false⟩
      ⟨count, fs, o, s, List.replicate k false ++ (inc ctr).1, []⟩ (2*(inc ctr).2 + k + 1) := by
  induction ctr generalizing k with
  | nil =>
    have h := ((Reach.one ⟨carry, fs, o, s, [], List.replicate k false⟩).trans
      (Reach.one ⟨setOne, fs, o, s, [], List.replicate k false⟩)).trans
      (unload_run fs o s [true] k)
    exact h.cast (by simp only [inc]; omega)
  | cons b r ih =>
    cases b with
    | false =>
      have h := ((Reach.one ⟨carry, fs, o, s, false :: r, List.replicate k false⟩).trans
        (Reach.one ⟨setOne, fs, o, s, r, List.replicate k false⟩)).trans
        (unload_run fs o s (true :: r) k)
      exact h.cast (by simp only [inc]; omega)
    | true =>
      have h := (Reach.one ⟨carry, fs, o, s, true :: r, List.replicate k false⟩).trans (ih (k+1))
      have e : List.replicate (k+1) false ++ (inc r).1 =
          List.replicate k false ++ (inc (true :: r)).1 := by
        simp [inc, List.replicate_succ']
      rw [e] at h
      exact h.cast (by simp only [inc]; omega)

theorem unload_stays (fs o s ctr : List Bool) (k : ℕ) :
    Stays ⟨unload, fs, o, s, ctr, List.replicate k false⟩ (k+1)
      (fs.length + o.length + s.length + ctr.length + k) := by
  induction k generalizing ctr with
  | zero => exact Stays.one _ _ (by simp [space]) (by simp [space, step])
  | succ k ih =>
    exact (Stays.first ⟨unload, fs, o, s, ctr, List.replicate (k+1) false⟩
      (by simp [space]) (by simp [space, step, List.replicate_succ]; omega)
      ((ih (false :: ctr)).mono (by simp; omega))).cast (by omega)

theorem carry_stays (fs o s ctr : List Bool) (k : ℕ) :
    Stays ⟨carry, fs, o, s, ctr, List.replicate k false⟩ (2*(inc ctr).2 + k + 1)
      (fs.length + o.length + s.length + ctr.length + k + 1) := by
  induction ctr generalizing k with
  | nil =>
    exact (Stays.first ⟨carry, fs, o, s, [], List.replicate k false⟩
      (by simp [space]) (by simp [space, step])
      (Stays.first ⟨setOne, fs, o, s, [], List.replicate k false⟩
        (by simp [space]) (by simp [space, step]; omega)
        ((unload_stays fs o s [true] k).mono (by simp; omega)))).cast
      (by simp only [inc]; omega)
  | cons b r ih =>
    cases b with
    | false =>
      exact (Stays.first ⟨carry, fs, o, s, false :: r, List.replicate k false⟩
        (by simp [space]) (by simp [space, step]; omega)
        (Stays.first ⟨setOne, fs, o, s, r, List.replicate k false⟩
          (by simp [space]; omega) (by simp [space, step])
          ((unload_stays fs o s (true :: r) k).mono (by simp)))).cast
        (by simp only [inc]; omega)
    | true =>
      exact (Stays.first ⟨carry, fs, o, s, true :: r, List.replicate k false⟩
        (by simp [space]) (by simp [space, step]; omega)
        ((ih (k+1)).mono (by simp; omega))).cast (by simp only [inc]; omega)

theorem count_run (fs : List Bool) (o s : List Bool) (j : ℕ) :
    ∃ n, Reach ⟨count, fs, o, s, j.bits, []⟩ ⟨scan true, fs, [], o.reverse ++ s, (j+o.length).bits, []⟩ n ∧
      n + 2*(countUp j).2 = 2*(countUp (j+o.length)).2 + 2*o.length + 1 ∧
      Stays ⟨count, fs, o, s, j.bits, []⟩ n (fs.length + o.length + s.length + j + o.length) := by
  induction o generalizing j s with
  | nil =>
    have := bits_length_le j
    exact ⟨1, ⟨rfl⟩, by simp only [List.length_nil, Nat.add_zero]; omega,
      Stays.one _ _ (by simp [space]; omega) (by simp [space, step]; omega)⟩
  | cons b o ih =>
    obtain ⟨n, p, e, st⟩ := ih (b :: s) (j+1)
    have lj := bits_length_le j
    have sq := Stays.first ⟨count, fs, b :: o, s, j.bits, []⟩
      (B := fs.length + (b :: o).length + s.length + j + (b :: o).length)
      (by simp [space]; omega) (by simp [space, step]; omega)
      ((carry_stays fs o (b :: s) j.bits 0).mono (by simp; omega))
    have q := (Reach.one ⟨count, fs, b :: o, s, j.bits, []⟩).trans (carry_run fs o (b :: s) j.bits 0)
    simp only [List.replicate_zero, List.nil_append, inc_bits] at q
    have st' := Stays.join q sq (st.mono (by simp; omega))
    have c : (countUp (j+1)).2 = (countUp j).2 + (inc j.bits).2 := by
      simp [countUp, countUp_bits]
    have r : (b :: o).reverse ++ s = o.reverse ++ b :: s := by simp
    have l : j + (b :: o).length = j + 1 + o.length := by simp only [List.length_cons]; omega
    rw [r, l]
    refine ⟨_, q.trans p, ?_, st'⟩
    simp only [List.length_cons] at e ⊢
    omega

/-! Phase two. -/

/-- The ordered stack spelling of one field. -/
def enc : Field → List Bool
  | [] => [false]
  | b :: f => true :: b :: enc f

theorem tail_run (fs o s ctr t : List Bool) (acc : Bool) :
    Reach ⟨tail acc, fs, o, s, ctr, t⟩
      ⟨if (leq acc [] ctr).1 then accept else reject, fs, o, s, [], t⟩ (ctr.length + 1) := by
  induction ctr generalizing acc with
  | nil => cases acc <;> exact ⟨by simp [step, leq]⟩
  | cons b r ih =>
    have h := (Reach.one ⟨tail acc, fs, o, s, b :: r, t⟩).trans (ih (acc || b))
    have e : (leq acc [] (b :: r)).1 = (leq (acc || b) [] r).1 := by simp only [leq]
    rw [e]
    exact h.cast (by simp only [List.length_cons]; omega)

theorem cmp_run (f rest o s ctr t : List Bool) (acc : Bool) :
    Reach ⟨scan acc, enc f ++ rest, o, s, ctr, t⟩
      ⟨if (leq acc f ctr).1 then accept else reject, rest, o, s, [], f.reverse ++ t⟩
      (3*f.length + (ctr.length - f.length) + 2) := by
  induction f generalizing acc ctr t with
  | nil =>
    have h := (Reach.one ⟨scan acc, enc [] ++ rest, o, s, ctr, t⟩).trans (tail_run rest o s ctr t acc)
    exact h.cast (by simp only [List.length_nil]; omega)
  | cons a f ih =>
    have two := (Reach.one ⟨scan acc, enc (a :: f) ++ rest, o, s, ctr, t⟩).trans
      (Reach.one ⟨bit acc, a :: (enc f ++ rest), o, s, ctr, t⟩)
    cases ctr with
    | nil =>
      have h := (two.trans (Reach.one ⟨ctrBit acc a, enc f ++ rest, o, s, [], a :: t⟩)).trans
        (ih [] (a :: t) (acc && !a))
      have e1 : (leq acc (a :: f) []).1 = (leq (acc && !a) f []).1 := by simp only [leq]
      have e2 : (a :: f).reverse ++ t = f.reverse ++ a :: t := by simp
      rw [e1, e2]
      exact h.cast (by simp only [List.length_cons, List.length_nil]; omega)
    | cons b r =>
      have h := (two.trans (Reach.one ⟨ctrBit acc a, enc f ++ rest, o, s, b :: r, a :: t⟩)).trans
        (ih r (a :: t) (if a = b then acc else b))
      have e1 : (leq acc (a :: f) (b :: r)).1 = (leq (if a = b then acc else b) f r).1 := by
        simp only [leq]
      have e2 : (a :: f).reverse ++ t = f.reverse ++ a :: t := by simp
      rw [e1, e2]
      exact h.cast (by simp only [List.length_cons]; omega)

theorem enc_length (f : Field) : (enc f).length = 2*f.length + 1 := by
  induction f with
  | nil => rfl
  | cons b f ih => simp [enc, ih]; omega

theorem tail_stays (fs o s ctr t : List Bool) (acc : Bool) :
    Stays ⟨tail acc, fs, o, s, ctr, t⟩ (ctr.length + 1)
      (fs.length + o.length + s.length + ctr.length + t.length) := by
  induction ctr generalizing acc with
  | nil => exact Stays.one _ _ le_rfl (by cases acc <;> simp [space, step])
  | cons b r ih =>
    exact (Stays.first ⟨tail acc, fs, o, s, b :: r, t⟩ le_rfl (by simp [space, step])
      ((ih (acc || b)).mono (by simp [space]))).cast (by simp only [List.length_cons]; omega)

/-- Phase two never grows the stacks. -/
theorem scan_stays (f rest o s ctr t : List Bool) (acc : Bool) :
    Stays ⟨scan acc, enc f ++ rest, o, s, ctr, t⟩ (3*f.length + (ctr.length - f.length) + 2)
      ((enc f ++ rest).length + o.length + s.length + ctr.length + t.length) := by
  induction f generalizing acc ctr t with
  | nil =>
    exact (Stays.first ⟨scan acc, enc [] ++ rest, o, s, ctr, t⟩ le_rfl
      (by simp [space, step, enc])
      ((tail_stays rest o s ctr t acc).mono (by simp [space, enc]))).cast
      (by simp only [List.length_nil]; omega)
  | cons a f ih =>
    have L := enc_length f
    cases ctr with
    | nil =>
      exact (Stays.first ⟨scan acc, enc (a :: f) ++ rest, o, s, [], t⟩ le_rfl
        (by simp [space, step, enc])
        (Stays.first ⟨bit acc, a :: (enc f ++ rest), o, s, [], t⟩
          (by simp [space, enc]) (by simp [space, step, enc]; omega)
          (Stays.first ⟨ctrBit acc a, enc f ++ rest, o, s, [], a :: t⟩
            (by simp [space, enc]; omega) (by simp [space, step, enc]; omega)
            ((ih [] (a :: t) (acc && !a)).mono (by simp [space, enc]; omega))))).cast
        (by simp only [List.length_cons, List.length_nil]; omega)
    | cons b r =>
      exact (Stays.first ⟨scan acc, enc (a :: f) ++ rest, o, s, b :: r, t⟩ le_rfl
        (by simp [space, step, enc])
        (Stays.first ⟨bit acc, a :: (enc f ++ rest), o, s, b :: r, t⟩
          (by simp [space, enc]) (by simp [space, step, enc]; omega)
          (Stays.first ⟨ctrBit acc a, enc f ++ rest, o, s, b :: r, a :: t⟩
            (by simp [space, enc]; omega) (by simp [space, step, enc]; omega)
            ((ih r (a :: t) (if a = b then acc else b)).mono (by simp [space, enc]; omega))))).cast
        (by simp only [List.length_cons]; omega)

/-! The whole guard on an ordered field stack and the original bits. -/

def start (bits : List Bool) (fs : List Field) : Cfg :=
  ⟨count, fs.flatMap enc, bits, [], [], []⟩

/-- Exact transition count on a present header f with m = bits.length. -/
def presentTime (m : ℕ) (f : Field) : ℕ :=
  2*(countUp m).2 + 2*m + 1 + (3*f.length + (m.bits.length - f.length) + 2)

theorem run_absent (bits : List Bool) :
    Reach (start bits []) ⟨reject, [], [], bits.reverse, bits.length.bits, []⟩
      (2*(countUp bits.length).2 + 2*bits.length + 2) := by
  obtain ⟨n, p, e, -⟩ := count_run [] bits [] 0
  simp only [Nat.zero_add, List.append_nil, Nat.zero_bits] at p e
  have h := p.trans (Reach.one ⟨scan true, [], [], bits.reverse, bits.length.bits, []⟩)
  have c0 : (countUp 0).2 = 0 := rfl
  exact h.cast (by omega)

theorem run_present (bits : List Bool) (f : Field) (rest : List Field) :
    Reach (start bits (f :: rest))
      ⟨if payloadNat f ≤ bits.length then accept else reject, rest.flatMap enc, [],
        bits.reverse, [], f.reverse⟩ (presentTime bits.length f) := by
  obtain ⟨n, p, e, -⟩ := count_run ((f :: rest).flatMap enc) bits [] 0
  simp only [Nat.zero_add, List.append_nil, Nat.zero_bits] at p e
  have q := cmp_run f (rest.flatMap enc) [] bits.reverse bits.length.bits [] true
  have d : (leq true f bits.length.bits).1 = decide (payloadNat f ≤ bits.length) := by
    rw [Bool.eq_iff_iff, leq_iff, payloadNat_bits]; simp
  rw [d, List.append_nil] at q
  simp only [decide_eq_true_eq] at q
  rw [List.flatMap_cons] at p
  have h := p.trans q
  have c0 : (countUp 0).2 = 0 := rfl
  refine h.cast ?_
  unfold presentTime
  omega

/-- The machine accepts exactly when the declared guard succeeds; on
acceptance the header bits, the remaining fields and the original bits
are all retained. -/
theorem run_guard (bits : List Bool) (fs : List Field) :
    ∃ c n, Reach (start bits fs) c n ∧
      (c.state = accept ↔ (guard bits.length fs).1.isSome) ∧
      c.seen = bits.reverse ∧
      (∀ f rest, fs = f :: rest → c.state = accept →
        c.tmp = f.reverse ∧ c.fields = rest.flatMap enc) ∧
      n ≤ 7*bits.length + 3*(fs.head?.map List.length).getD 0 + 3 := by
  have cb := countUp_charge bits.length
  have lb := bits_length_le bits.length
  cases fs with
  | nil =>
    refine ⟨_, _, run_absent bits, by simp [guard_absent], rfl, by simp, by simp; omega⟩
  | cons f rest =>
    refine ⟨_, _, run_present bits f rest, ?_, rfl, ?_, ?_⟩
    · rw [guard_spec]
      by_cases h : payloadNat f ≤ bits.length <;> simp [h]
    · intro f' rest' e _
      simp only [List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨rfl, rfl⟩
    · simp only [List.head?_cons, Option.map_some, Option.getD_some]
      unfold presentTime
      omega

/-- Storage at every time index: the field stack plus 2m cells. -/
theorem storage (bits : List Bool) (fs : List Field) (i : ℕ) :
    space (step^[i] (start bits fs)) ≤ (fs.flatMap enc).length + 2*bits.length := by
  obtain ⟨n, p, -, st⟩ := count_run (fs.flatMap enc) bits [] 0
  simp only [Nat.zero_add, List.append_nil, Nat.zero_bits, List.length_nil, Nat.add_zero] at p st
  have lb := bits_length_le bits.length
  cases fs with
  | nil =>
    have q := Reach.one ⟨scan true, [], [], bits.reverse, bits.length.bits, []⟩
    have sq := Stays.one ⟨scan true, [], [], bits.reverse, bits.length.bits, []⟩
      ((([] : List Field).flatMap enc).length + 2*bits.length)
      (by simp [space]; omega) (by simp [space, step]; omega)
    exact always (p.trans q) (Stays.join p (st.mono (by omega)) sq) rfl i
  | cons f rest =>
    have hL : ((f :: rest).flatMap enc).length = (enc f ++ rest.flatMap enc).length := by
      rw [List.flatMap_cons]
    have q := cmp_run f (rest.flatMap enc) [] bits.reverse bits.length.bits [] true
    have sq := scan_stays f (rest.flatMap enc) [] bits.reverse bits.length.bits [] true
    exact always (p.trans q) (Stays.join p (st.mono (by omega))
      (sq.mono (by simp only [List.length_nil, List.length_reverse]; omega))) (by split <;> rfl) i

/-! Link to the ordered field stack of FieldOrder. -/

private theorem push_layout (f : Field) (o : List Bool) :
    (FieldMachine.pushField f o).reverse = o.reverse ++ enc f := by
  induction f generalizing o with
  | nil => simp [FieldMachine.pushField, enc]
  | cons b f ih => simp [FieldMachine.pushField, ih, enc]

private theorem all_layout (fs : List Field) (o : List Bool) :
    (FieldMachine.pushAll o fs).reverse = o.reverse ++ fs.flatMap enc := by
  induction fs generalizing o with
  | nil => simp [FieldMachine.pushAll]
  | cons f fs ih =>
    change (FieldMachine.pushAll (FieldMachine.pushField f o) fs).reverse = _
    rw [ih, push_layout, List.append_assoc, List.flatMap_cons]

/-- On acceptance the ordered machine leaves exactly the field encodings. -/
theorem ordered_input (bits : List Bool) (fs : List Field)
    (h : FieldMachine.orderedFields bits = some (fs, [])) :
    FieldMachine.ordered bits = ⟨FieldMachine.State.accept, fs.flatMap enc, [], []⟩ := by
  have r := FieldMachine.run_spec bits
  rw [FieldMachine.orderedFields_eq, FieldMachine.fields_eq] at h
  rw [FieldMachine.ordered_eq]
  rcases e : (records readField bits bits).1 with _ | ⟨fs', _ | ⟨b, s⟩⟩ <;>
    simp only [e] at h r
  · simp at h
  · simp only [Option.some.injEq, Prod.mk.injEq, and_true] at h
    subst h
    rw [r]
    simp [all_layout]
  · simp at h

theorem stack_length (bits : List Bool) (fs : List Field)
    (h : FieldMachine.orderedFields bits = some (fs, [])) :
    (fs.flatMap enc).length ≤ 7*bits.length + 2 := by
  have a := FieldMachine.ordered_storage bits (FieldMachine.orderedTime bits)
  change FieldMachine.space (FieldMachine.ordered bits) ≤ _ at a
  rw [ordered_input bits fs h] at a
  simpa [FieldMachine.space] using a

/-- The guard after ordered framing: linear time and storage on every bit
list whose fields frame, with acceptance exactly the declared guard. The
guard machine reads its own copy of the input on the orig stack. -/
theorem guard_after_order (bits : List Bool) (fs : List Field)
    (h : FieldMachine.orderedFields bits = some (fs, [])) :
    (∀ i, space (step^[i] (start bits fs)) ≤ 9*bits.length + 2) ∧
    ∃ c n, Reach (start bits fs) c n ∧ step c = c ∧
      (c.state = accept ↔ (guard bits.length fs).1.isSome) ∧
      c.seen = bits.reverse ∧ n ≤ 18*bits.length + 5 := by
  have L := stack_length bits fs h
  refine ⟨fun i => (storage bits fs i).trans (by omega), ?_⟩
  have cb := countUp_charge bits.length
  cases fs with
  | nil =>
    exact ⟨_, _, run_absent bits, rfl, by simp [guard_absent], rfl, by omega⟩
  | cons f rest =>
    refine ⟨_, _, run_present bits f rest, by split <;> rfl, ?_, rfl, ?_⟩
    · rw [guard_spec]
      by_cases hp : payloadNat f ≤ bits.length <;> simp [hp]
    · have lb := bits_length_le bits.length
      simp only [List.flatMap_cons, List.length_append, enc_length] at L
      unfold presentTime
      omega

end MRCN.Incidence.Wiring.Header.Machine
