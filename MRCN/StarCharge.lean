import MRCN.ChargeBound
import MRCN.StarOutput
import MRCN.HeaderGuard

/-! # A charged program for the star reduction

The program works on bit fields only. Every comparison, increment, addition,
list step and written bit is counted, including validation of the input. The
counts are declared charges, not machine transitions. -/
set_option autoImplicit false
namespace MRCN.StarOut
open Split Split.InputParser Split.ScorerRuntime DenseOut Incidence.Wiring Incidence.Wiring.Header

/-! ## Numbers in bits -/

/-- Low-bit-first addition with a carry. -/
def add : Bool → Field → Field → Field × ℕ
  | false, [], ys => (ys, 1)
  | true, [], ys => let r := inc ys; (r.1, r.2 + 1)
  | false, xs, [] => (xs, 1)
  | true, xs, [] => let r := inc xs; (r.1, r.2 + 1)
  | c, x :: xs, y :: ys =>
    let r := add (x && y || x && c || y && c) xs ys
    ((x ^^ y ^^ c) :: r.1, r.2 + 1)

theorem bits_zero_iff (n : ℕ) : n.bits = [] ↔ n = 0 := by
  constructor
  · intro h
    exact bits_injective (h.trans (by simp))
  · rintro rfl
    simp

theorem bit_split (n : ℕ) (h : n ≠ 0) : n.bits = (n % 2 == 1) :: (n / 2).bits := by
  have e : Nat.bit (n % 2 == 1) (n / 2) = n := by
    rw [Nat.bit_val]
    rcases Nat.mod_two_eq_zero_or_one n with a | a <;> simp [a] <;> omega
  have := Nat.bits_append_bit (n / 2) (n % 2 == 1) (by
    intro z
    rcases Nat.mod_two_eq_zero_or_one n with a | a
    · omega
    · simp [a])
  rwa [e] at this

theorem add_bits (c : Bool) (a b : ℕ) : (add c a.bits b.bits).1 = (a + b + c.toNat).bits := by
  induction a using Nat.strong_induction_on generalizing b c with
  | _ a ih =>
    by_cases ha : a = 0
    · subst ha
      cases c <;> simp [add, inc_bits]
    by_cases hb : b = 0
    · subst hb
      have f (xs : Field) : (add false xs []).1 = xs := by cases xs <;> rfl
      have t (xs : Field) : (add true xs []).1 = (inc xs).1 := by cases xs <;> rfl
      cases c
      · simp [f]
      · simp [t, inc_bits]
    rw [bit_split a ha, bit_split b hb, bit_split (a + b + c.toNat) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one a with x | x <;> rcases Nat.mod_two_eq_zero_or_one b with y | y <;>
      cases c <;> simp only [add, x, y] <;> rw [ih (a/2) (by omega)] <;>
      refine List.cons_eq_cons.mpr ⟨?_, congrArg Nat.bits ?_⟩ <;> simp <;> omega

theorem inc_cost (xs : Field) : (inc xs).2 ≤ xs.length + 1 := by
  induction xs with
  | nil => simp [inc]
  | cons b bs ih => cases b <;> simp [inc]; omega

theorem add_cost (c : Bool) (xs ys : Field) : (add c xs ys).2 ≤ xs.length + ys.length + 2 := by
  induction xs generalizing c ys with
  | nil =>
    have := inc_cost ys
    cases c <;> simp only [add, List.length_nil] <;> omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      have := inc_cost (x :: xs)
      cases c <;> simp only [add, List.length_nil] <;> omega
    | cons y ys =>
      have := ih (x && y || x && c || y && c) ys
      cases c <;> simp only [add, List.length_cons] <;> omega

/-- A field is the spelling of a number if it is empty or ends in a one. -/
def canon : Field → Bool × ℕ
  | [] => (true, 1)
  | [b] => (b, 1)
  | _ :: b :: bs => let r := canon (b :: bs); (r.1, r.2 + 1)

theorem canon_spec (f : Field) : (canon f).1 = true ↔ (payloadNat f).bits = f := by
  have pos (f : Field) (ne : f ≠ []) (h : (canon f).1 = true) : payloadNat f ≠ 0 := by
    fun_induction canon f with
    | case1 => contradiction
    | case2 b => simp only at h; subst h; decide
    | case3 a b bs r ih =>
      have := ih (by simp) h
      rw [payloadNat, Nat.bit_val]
      omega
  fun_induction canon f with
  | case1 => simp [payloadNat]
  | case2 b =>
    cases b
    · simp [payloadNat, show Nat.bit false 0 = 0 from rfl]
    · simp [payloadNat]
  | case3 a b bs r ih =>
    simp only
    constructor
    · intro h
      rw [payloadNat, Nat.bits_append_bit _ _ (fun z => absurd z (pos _ (by simp) h)), ih.mp h]
    · intro h
      refine ih.mpr ?_
      rw [payloadNat] at h
      by_cases z : payloadNat (b :: bs) = 0
      · rw [z] at h
        cases a
        · rw [show Nat.bit false 0 = 0 from rfl, Nat.zero_bits] at h
          contradiction
        · rw [show Nat.bit true 0 = 1 from rfl, Nat.one_bits] at h
          simp at h
      · rw [Nat.bits_append_bit _ _ (fun e => absurd e z)] at h
        exact (List.cons_eq_cons.mp h).2

theorem canon_cost (f : Field) : (canon f).2 ≤ f.length + 1 := by
  fun_induction canon f with
  | case1 => simp
  | case2 => simp
  | case3 _ _ _ r ih => simp only [r, List.length_cons] at ih ⊢; omega

/-! ## Counted loops -/

/-- Conjunction over a list. Every entry is tested. -/
def every {α : Type} (f : α → Bool × ℕ) : List α → Bool × ℕ
  | [] => (true, 1)
  | a :: as => let x := f a; let r := every f as; (x.1 && r.1, x.2 + r.2 + 1)

theorem every_spec {α : Type} (f : α → Bool × ℕ) (l : List α) :
    (every f l).1 = true ↔ ∀ a ∈ l, (f a).1 = true := by
  induction l with
  | nil => simp [every]
  | cons a l ih => simp [every, ih]

theorem every_cost {α : Type} (f : α → Bool × ℕ) (l : List α) (B : ℕ) (h : ∀ a ∈ l, (f a).2 ≤ B) :
    (every f l).2 ≤ l.length * (B + 1) + 1 := by
  induction l with
  | nil => simp [every]
  | cons a l ih =>
    have := h a (by simp)
    have := ih fun b hb => h b (by simp [hb])
    simp only [every, List.length_cons, Nat.succ_mul]
    omega

/-- One ticket for each entry that passes the test. -/
def collect {α : Type} (f : α → Bool × ℕ) : List α → List Unit × ℕ
  | [] => ([], 1)
  | a :: as => let x := f a; let r := collect f as; (if x.1 then () :: r.1 else r.1, x.2 + r.2 + 1)

theorem collect_length {α : Type} (f : α → Bool × ℕ) (l : List α) :
    (collect f l).1.length = l.countP fun a => (f a).1 := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : (f a).1 <;> simp [collect, h, ih]

theorem collect_cost {α : Type} (f : α → Bool × ℕ) (l : List α) (B : ℕ) (h : ∀ a ∈ l, (f a).2 ≤ B) :
    (collect f l).2 ≤ l.length * (B + 1) + 1 := by
  induction l with
  | nil => simp [collect]
  | cons a l ih =>
    have := h a (by simp)
    have := ih fun b hb => h b (by simp [hb])
    simp only [collect, List.length_cons, Nat.succ_mul]
    omega

/-- Concatenate the ticket lists of a loop. Copying is charged. -/
def gather {α : Type} (f : α → List Unit × ℕ) : List α → List Unit × ℕ
  | [] => ([], 1)
  | a :: as => let x := f a; let r := gather f as; (x.1 ++ r.1, x.2 + x.1.length + r.2 + 1)

theorem gather_length {α : Type} (f : α → List Unit × ℕ) (l : List α) :
    (gather f l).1.length = (l.map fun a => (f a).1.length).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [gather, ih]

theorem gather_cost {α : Type} (f : α → List Unit × ℕ) (l : List α) (B : ℕ)
    (h : ∀ a ∈ l, (f a).2 + (f a).1.length ≤ B) : (gather f l).2 ≤ l.length * (B + 1) + 1 := by
  induction l with
  | nil => simp [gather]
  | cons a l ih =>
    have := h a (by simp)
    have := ih fun b hb => h b (by simp [hb])
    simp only [gather, List.length_cons, Nat.succ_mul]
    omega

/-! ## Edge tests -/

abbrev Edge := Field × Field

def spell (e : ℕ × ℕ) : Edge := (e.1.bits, e.2.bits)

def differ (a b : Field) : Bool × ℕ := let r := eqFields a b; (!r.1, r.2)

/-- Both ends are below N and they differ. -/
def sound (N : Field) (e : Edge) : Bool × ℕ :=
  let x := leq false e.1 N; let y := leq false e.2 N; let z := differ e.1 e.2
  (x.1 && y.1 && z.1, x.2 + y.2 + z.2)

/-- The four end comparisons. -/
def apartC (e f : Edge) : Bool × ℕ :=
  let a := differ e.1 f.1; let b := differ e.1 f.2; let c := differ e.2 f.1; let d := differ e.2 f.2
  (a.1 && b.1 && c.1 && d.1, a.2 + b.2 + c.2 + d.2)

/-- The edges differ as unordered pairs. -/
def freshC (e f : Edge) : Bool × ℕ :=
  let a := differ e.1 f.1; let b := differ e.2 f.2; let c := differ e.1 f.2; let d := differ e.2 f.1
  ((a.1 || b.1) && (c.1 || d.1), a.2 + b.2 + c.2 + d.2)

theorem differ_bits (a b : ℕ) : (differ a.bits b.bits).1 = (a != b) := by
  have h := eqFields_spec a.bits b.bits
  by_cases e : a = b
  · subst e; simp [differ, h.mpr rfl]
  · have : (eqFields a.bits b.bits).1 = false := by
      rw [← Bool.not_eq_true, h]
      exact fun q => e (bits_injective q)
    simp [differ, this, e]

theorem less_bits (a b : ℕ) : (leq false a.bits b.bits).1 = true ↔ a < b := by
  rw [leq_spec, payloadNat_bits, payloadNat_bits]
  exact Iff.rfl

theorem sound_bits (N : ℕ) (e : ℕ × ℕ) :
    (sound N.bits (spell e)).1 = true ↔ (e.1 < N ∧ e.2 < N) ∧ e.1 ≠ e.2 := by
  simp only [sound, spell, differ_bits, Bool.and_eq_true, less_bits, bne_iff_ne]

theorem apart_bits (e f : ℕ × ℕ) : (apartC (spell e) (spell f)).1 = apart e f := by
  simp only [apartC, spell, differ_bits, apart]

theorem fresh_bits (e f : ℕ × ℕ) : (freshC (spell e) (spell f)).1 = true ↔ e ≠ f ∧ e ≠ f.swap := by
  simp only [freshC, spell, differ_bits, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, Prod.ext_iff,
    Prod.fst_swap, Prod.snd_swap]
  tauto

def Small (W : ℕ) (e : Edge) : Prop := e.1.length ≤ W ∧ e.2.length ≤ W

theorem differ_cost {W : ℕ} {a : Field} (b : Field) (h : a.length ≤ W) : (differ a b).2 ≤ 8*(W+1) :=
  (eqFields_cost a b).trans (by omega)

theorem sound_cost {W : ℕ} {N : Field} {e : Edge} (hN : N.length ≤ W) (he : Small W e) :
    (sound N e).2 ≤ 10*(W+1) := by
  have a := leq_charge false e.1 N
  have b := leq_charge false e.2 N
  have c := differ_cost e.2 he.1
  have := he.1
  have := he.2
  simp only [sound]
  omega

theorem apart_cost {W : ℕ} {e : Edge} (f : Edge) (he : Small W e) : (apartC e f).2 ≤ 32*(W+1) := by
  have a := differ_cost f.1 he.1
  have b := differ_cost f.2 he.1
  have c := differ_cost f.1 he.2
  have d := differ_cost f.2 he.2
  simp only [apartC]
  omega

theorem fresh_cost {W : ℕ} {e : Edge} (f : Edge) (he : Small W e) : (freshC e f).2 ≤ 32*(W+1) := by
  have a := differ_cost f.1 he.1
  have b := differ_cost f.2 he.1
  have c := differ_cost f.1 he.2
  have d := differ_cost f.2 he.2
  simp only [freshC]
  omega

/-! ## Loops over later edges -/

/-- Every two listed edges differ as unordered pairs. -/
def freshAll : List Edge → Bool × ℕ
  | [] => (true, 1)
  | e :: es => let x := every (freshC e) es; let r := freshAll es; (x.1 && r.1, x.2 + r.2 + 1)

/-- One ticket for each unordered independent pair. -/
def looseAll : List Edge → List Unit × ℕ
  | [] => ([], 1)
  | e :: es => let x := collect (apartC e) es; let r := looseAll es; (x.1 ++ r.1, x.2 + x.1.length + r.2 + 1)

theorem fresh_all (es : List (ℕ × ℕ)) (loop : ∀ e ∈ es, e.1 ≠ e.2) :
    (freshAll (es.map spell)).1 = true ↔ es.Nodup ∧ ∀ e ∈ es, e.swap ∉ es := by
  induction es with
  | nil => simp [freshAll]
  | cons e es ih =>
    have le := loop e (by simp)
    simp only [List.map_cons, freshAll, Bool.and_eq_true, every_spec, ih fun f hf => loop f (by simp [hf]),
      List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, fresh_bits, List.nodup_cons,
      List.mem_cons, not_or, forall_eq_or_imp]
    constructor
    · rintro ⟨a, nd, sw⟩
      refine ⟨⟨fun m => (a e m).1 rfl, nd⟩, ⟨fun q => le (congrArg Prod.snd q), fun m => ?_⟩, fun f m => ⟨fun q => ?_, sw f m⟩⟩
      · exact (a _ m).2 (by simp)
      · exact (a f m).2 q.symm
    · rintro ⟨⟨a, nd⟩, ⟨-, b⟩, c⟩
      exact ⟨fun f m => ⟨fun q => a (q ▸ m), fun q => (c f m).1 q.symm⟩, nd, fun f m => (c f m).2⟩

theorem apart_comm (e f : ℕ × ℕ) : apart e f = apart f e := by
  unfold apart
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, bne_iff_ne]
  constructor <;> rintro ⟨⟨⟨a, b⟩, c⟩, d⟩ <;> exact ⟨⟨⟨a.symm, c.symm⟩, b.symm⟩, d.symm⟩

theorem loose_cons (e : ℕ × ℕ) (es : List (ℕ × ℕ)) : loose (e :: es) = 2 * es.countP (apart e) + loose es := by
  have self : apart e e = false := by simp [apart]
  have swap : (es.map fun f => if apart f e = true then 1 else 0).sum = es.countP (apart e) := by
    induction es with
    | nil => rfl
    | cons f es ih => rw [List.map_cons, List.sum_cons, ih, List.countP_cons, apart_comm f e, Nat.add_comm]
  unfold loose
  simp only [List.map_cons, List.sum_cons, List.countP_cons, self, List.sum_map_add, swap]
  simp only [Bool.false_eq_true, if_false]
  omega

theorem loose_all (es : List (ℕ × ℕ)) : (looseAll (es.map spell)).1.length = loose es / 2 := by
  have h : 2 * (looseAll (es.map spell)).1.length = loose es := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [loose_cons, ← ih]
      simp only [List.map_cons, looseAll, List.length_append, collect_length, List.countP_map]
      have : ((fun a => (apartC (spell e) a).1) ∘ spell) = apart e := funext fun f => apart_bits e f
      rw [this]
      omega
  omega

theorem freshAll_cost {W : ℕ} (es : List Edge) (h : ∀ e ∈ es, Small W e) :
    (freshAll es).2 ≤ es.length * (es.length * (32*(W+1) + 1) + 2) + 1 := by
  induction es with
  | nil => simp [freshAll]
  | cons e es ih =>
    have a := every_cost (freshC e) es _ fun f _ => fresh_cost f (h e (by simp))
    have b := ih fun f hf => h f (by simp [hf])
    simp only [freshAll, List.length_cons]
    nlinarith

theorem looseAll_length (es : List Edge) : (looseAll es).1.length ≤ es.length * es.length := by
  induction es with
  | nil => simp [looseAll]
  | cons e es ih =>
    have := List.countP_le_length (p := fun a => (apartC e a).1) (l := es)
    simp only [looseAll, List.length_append, collect_length, List.length_cons]
    nlinarith

theorem looseAll_cost {W : ℕ} (es : List Edge) (h : ∀ e ∈ es, Small W e) :
    (looseAll es).2 ≤ es.length * (es.length * (32*(W+1) + 2) + 2) + 1 := by
  induction es with
  | nil => simp [looseAll]
  | cons e es ih =>
    have a := collect_cost (apartC e) es _ fun f _ => apart_cost f (h e (by simp))
    have b := ih fun f hf => h f (by simp [hf])
    have := List.countP_le_length (p := fun a => (apartC e a).1) (l := es)
    simp only [looseAll, collect_length, List.length_cons]
    nlinarith

end MRCN.StarOut
