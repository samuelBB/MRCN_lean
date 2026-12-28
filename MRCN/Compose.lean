import Mathlib.Data.Nat.Find
import Mathlib.Logic.Function.Iterate

/-! Sequential composition of deterministic step machines. A machine is a
configuration type, a total step function and a storage measure. The
composite runs the first machine until a handoff function fires on one of
its fixed configurations, spends one transition relabelling, and then runs
the second machine. Halting, clocks and storage bounds compose. An idle
stack can be carried alongside a machine. -/
set_option autoImplicit false
namespace MRCN.Machines

structure Mach where
  Cfg : Type
  step : Cfg → Cfg
  space : Cfg → ℕ

/-- From a, the machine reaches the fixed configuration c within T
transitions and holds at most S cells at every time index. -/
structure Halts (M : Mach) (a c : M.Cfg) (T S : ℕ) : Prop where
  time : ∃ n ≤ T, M.step^[n] a = c
  fixed : M.step c = c
  space : ∀ i, M.space (M.step^[i] a) ≤ S

theorem stable {M : Mach} {a c : M.Cfg} {n k : ℕ} (r : M.step^[n] a = c) (f : M.step c = c)
    (le : n ≤ k) : M.step^[k] a = c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_comm, Function.iterate_add_apply, r, Function.iterate_fixed f]

theorem Halts.mono {M : Mach} {a c : M.Cfg} {T S T' S' : ℕ} (h : Halts M a c T S) (t : T ≤ T')
    (s : S ≤ S') : Halts M a c T' S' :=
  ⟨by obtain ⟨n, nT, r⟩ := h.time; exact ⟨n, Nat.le_trans nT t, r⟩, h.fixed, fun i => Nat.le_trans (h.space i) s⟩

/-- A halting run also halts from any later configuration of it. -/
theorem Halts.tail {M : Mach} {a c : M.Cfg} {T S : ℕ} (h : Halts M a c T S) (j : ℕ) :
    Halts M (M.step^[j] a) c T S := by
  obtain ⟨n, nT, r⟩ := h.time
  refine ⟨?_, h.fixed, fun i => ?_⟩
  · rcases le_total j n with le | le
    · refine ⟨n - j, by omega, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel le, r]
    · exact ⟨0, Nat.zero_le _, show M.step^[j] a = c from stable r h.fixed le⟩
  · rw [← Function.iterate_add_apply]
    exact h.space _

/-- Two fixed points of one run coincide. -/
theorem fixed_unique {M : Mach} {a c d : M.Cfg} {n k : ℕ} (r : M.step^[n] a = c) (f : M.step c = c)
    (q : M.step^[k] a = d) (g : M.step d = d) : c = d := by
  rcases le_total n k with le | le
  · exact (stable r f le).symm.trans q
  · exact r.symm.trans (stable q g le)

namespace Mach

variable (A B : Mach) (h : A.Cfg → Option B.Cfg)

def seqStep : A.Cfg ⊕ B.Cfg → A.Cfg ⊕ B.Cfg
  | .inl a => match h a with
    | some b => .inr b
    | none => .inl (A.step a)
  | .inr b => .inr (B.step b)

def seqSpace : A.Cfg ⊕ B.Cfg → ℕ
  | .inl a => A.space a
  | .inr b => B.space b

/-- Run A, hand off to B by h, then run B. -/
def seq : Mach := ⟨A.Cfg ⊕ B.Cfg, seqStep A B h, seqSpace A B⟩

/-- Carry an extra stack that the machine never touches. -/
def withStack (M : Mach) : Mach :=
  ⟨M.Cfg × List Bool, fun p => (M.step p.1, p.2), fun p => M.space p.1 + p.2.length⟩

variable {A B h}

theorem seq_none {a : A.Cfg} (e : h a = none) : (seq A B h).step (.inl a) = .inl (A.step a) := by
  simp [seq, seqStep, e]

theorem seq_some {a : A.Cfg} {b : B.Cfg} (e : h a = some b) : (seq A B h).step (.inl a) = .inr b := by
  simp [seq, seqStep, e]

theorem seq_right (b : B.Cfg) (k : ℕ) : (seq A B h).step^[k] (.inr b) = .inr (B.step^[k] b) := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply]; exact ih (B.step b)

theorem seq_left (a : A.Cfg) (n : ℕ) (hn : ∀ i < n, h (A.step^[i] a) = none) :
    (seq A B h).step^[n] (.inl a) = .inl (A.step^[n] a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (fun i hi => hn i (by omega)), Function.iterate_succ_apply',
      seq_none (hn n (by omega))]

/-- When the handoff fires only on fixed configurations, the first firing
on a run that reaches a firing configuration c happens at c itself. -/
theorem first_hit (fix : ∀ a b, h a = some b → A.step a = a) {a c : A.Cfg} {b : B.Cfg} {n : ℕ}
    (r : A.step^[n] a = c) (hc : h c = some b) :
    ∃ T ≤ n, A.step^[T] a = c ∧ ∀ i < T, h (A.step^[i] a) = none := by
  classical
  have hit : (h (A.step^[n] a)).isSome := by rw [r, hc]; rfl
  have ex : ∃ k, (h (A.step^[k] a)).isSome := ⟨n, hit⟩
  have le := Nat.find_min' ex hit
  refine ⟨Nat.find ex, le, ?_, fun i hi => ?_⟩
  · obtain ⟨b', e⟩ := Option.isSome_iff_exists.mp (Nat.find_spec ex)
    exact (stable rfl (fix _ _ e) le).symm.trans r
  · exact Option.not_isSome_iff_eq_none.mp (Nat.find_min ex hi)

/-- A hands off at its halting configuration and B halts afterwards. -/
theorem seq_halts (fix : ∀ a b, h a = some b → A.step a = a) {a c : A.Cfg} {b d : B.Cfg}
    {T U S : ℕ} (ha : Halts A a c T S) (hc : h c = some b) (hb : Halts B b d U S) :
    Halts (seq A B h) (.inl a) (.inr d) (T + 1 + U) S := by
  obtain ⟨n, nT, r⟩ := ha.time
  obtain ⟨T0, T0n, rT, pre⟩ := first_hit fix r hc
  have hand : (seq A B h).step^[T0+1] (.inl a) = .inr b := by
    rw [Function.iterate_succ_apply', seq_left a T0 pre, rT, seq_some hc]
  have after (j : ℕ) : (seq A B h).step^[T0+1+j] (.inl a) = .inr (B.step^[j] b) := by
    rw [Nat.add_comm, Function.iterate_add_apply, hand, seq_right]
  obtain ⟨k, kU, rb⟩ := hb.time
  refine ⟨⟨T0+1+k, by omega, by rw [after, rb]⟩, ?_, fun i => ?_⟩
  · show Sum.inr (B.step d) = _
    rw [hb.fixed]
  · by_cases le : i ≤ T0
    · rw [seq_left a i (fun j hj => pre j (by omega))]
      exact ha.space i
    · obtain ⟨j, rfl⟩ : ∃ j, i = T0 + 1 + j := ⟨i - (T0+1), by omega⟩
      rw [after]
      exact hb.space j

/-- A halts without handing off: the composite stays in A. -/
theorem seq_stays (fix : ∀ a b, h a = some b → A.step a = a) {a c : A.Cfg} {T S : ℕ}
    (ha : Halts A a c T S) (hc : h c = none) : Halts (seq A B h) (.inl a) (.inl c) T S := by
  obtain ⟨n, nT, r⟩ := ha.time
  have all : ∀ i, h (A.step^[i] a) = none := by
    intro i
    cases e : h (A.step^[i] a) with
    | none => rfl
    | some b =>
      have := fixed_unique rfl (fix _ _ e) r ha.fixed
      rw [this, hc] at e
      cases e
  refine ⟨⟨n, nT, by rw [seq_left a n (fun i _ => all i), r]⟩, ?_, fun i => ?_⟩
  · rw [seq_none hc, ha.fixed]
  · rw [seq_left a i (fun j _ => all j)]
    exact ha.space i

theorem withStack_iter (M : Mach) (a : M.Cfg) (s : List Bool) (k : ℕ) :
    (withStack M).step^[k] (a, s) = (M.step^[k] a, s) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply]; exact ih (M.step a)

theorem withStack_halts {M : Mach} {a c : M.Cfg} {T S : ℕ} (h : Halts M a c T S) (s : List Bool) :
    Halts (withStack M) (a, s) (c, s) T (S + s.length) := by
  obtain ⟨n, nT, r⟩ := h.time
  refine ⟨⟨n, nT, by rw [withStack_iter, r]⟩, ?_, fun i => ?_⟩
  · show (M.step c, s) = (c, s)
    rw [h.fixed]
  · rw [withStack_iter]
    exact Nat.add_le_add_right (h.space i) _

end Mach
end MRCN.Machines
