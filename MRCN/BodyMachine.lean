import MRCN.HeaderMachine
import MRCN.BodyRange

/-! A seven-stack machine for the body range step. Stacks: the field stack
F, the moved fields D, the header N (low bit on top, later n − 1), the
skip counter C, a trail T and a restore stack R. Each transition inspects
tops and makes at most one edit per stack. Phases: copy N to C, skip
fields while decrementing C, decrement N, then compare each word field
with N, restoring N after each comparison. -/
set_option autoImplicit false
namespace MRCN.Incidence.Wiring.Header.Body
open Split.InputParser
open Machine (enc enc_length)

inductive St where
  | cp1 | cp2 | sk | dz | dset | dun | mv | mvb | clr | nd | nset | nun
  | wm (acc : Bool) | wb (acc : Bool) | wc (acc a : Bool) | wt (acc : Bool) | wr (acc : Bool)
  | accept | reject
  deriving DecidableEq, Repr

structure Cfg where
  state : St
  F : List Bool
  D : List Bool
  N : List Bool
  C : List Bool
  T : List Bool
  R : List Bool

open St

def step (c : Cfg) : Cfg :=
  match c.state with
  | cp1 => match c.N with
    | b :: n => ⟨cp1, c.F, c.D, n, c.C, b :: c.T, c.R⟩
    | [] => ⟨cp2, c.F, c.D, [], c.C, c.T, c.R⟩
  | cp2 => match c.T with
    | b :: t => ⟨cp2, c.F, c.D, b :: c.N, b :: c.C, t, c.R⟩
    | [] => ⟨sk, c.F, c.D, c.N, c.C, [], c.R⟩
  | sk => match c.F with
    | [] => ⟨accept, [], c.D, c.N, c.C, c.T, c.R⟩
    | _ :: _ => ⟨dz, c.F, c.D, c.N, c.C, c.T, c.R⟩
  | dz => match c.C with
    | false :: r => ⟨dz, c.F, c.D, c.N, r, true :: c.T, c.R⟩
    | true :: r => ⟨dset, c.F, c.D, c.N, r, c.T, c.R⟩
    | [] => ⟨clr, c.F, c.D, c.N, [], c.T, c.R⟩
  | dset => ⟨dun, c.F, c.D, c.N, false :: c.C, c.T, c.R⟩
  | dun => match c.T with
    | b :: t => ⟨dun, c.F, c.D, c.N, b :: c.C, t, c.R⟩
    | [] => ⟨mv, c.F, c.D, c.N, c.C, [], c.R⟩
  | mv => match c.F with
    | true :: f => ⟨mvb, f, true :: c.D, c.N, c.C, c.T, c.R⟩
    | false :: f => ⟨sk, f, false :: c.D, c.N, c.C, c.T, c.R⟩
    | [] => ⟨reject, [], c.D, c.N, c.C, c.T, c.R⟩
  | mvb => match c.F with
    | b :: f => ⟨mv, f, b :: c.D, c.N, c.C, c.T, c.R⟩
    | [] => ⟨reject, [], c.D, c.N, c.C, c.T, c.R⟩
  | clr => match c.T with
    | _ :: t => ⟨clr, c.F, c.D, c.N, c.C, t, c.R⟩
    | [] => ⟨nd, c.F, c.D, c.N, c.C, [], c.R⟩
  | nd => match c.N with
    | false :: r => ⟨nd, c.F, c.D, r, c.C, true :: c.T, c.R⟩
    | true :: r => ⟨nset, c.F, c.D, r, c.C, c.T, c.R⟩
    | [] => ⟨reject, c.F, c.D, [], c.C, c.T, c.R⟩
  | nset => ⟨nun, c.F, c.D, false :: c.N, c.C, c.T, c.R⟩
  | nun => match c.T with
    | b :: t => ⟨nun, c.F, c.D, b :: c.N, c.C, t, c.R⟩
    | [] => ⟨wm false, c.F, c.D, c.N, c.C, [], c.R⟩
  | wm acc => match c.F with
    | [] => ⟨accept, [], c.D, c.N, c.C, c.T, c.R⟩
    | true :: f => ⟨wb acc, f, true :: c.D, c.N, c.C, c.T, c.R⟩
    | false :: f => ⟨wt acc, f, false :: c.D, c.N, c.C, c.T, c.R⟩
  | wb acc => match c.F with
    | a :: f => ⟨wc acc a, f, a :: c.D, c.N, c.C, c.T, c.R⟩
    | [] => ⟨reject, [], c.D, c.N, c.C, c.T, c.R⟩
  | wc acc a => match c.N with
    | b :: n => ⟨wm (if a = b then acc else b), c.F, c.D, n, c.C, c.T, b :: c.R⟩
    | [] => ⟨wm (acc && !a), c.F, c.D, [], c.C, c.T, c.R⟩
  | wt acc => match c.N with
    | b :: n => ⟨wt (acc || b), c.F, c.D, n, c.C, c.T, b :: c.R⟩
    | [] => ⟨wr acc, c.F, c.D, [], c.C, c.T, c.R⟩
  | wr acc => match c.R with
    | b :: r => ⟨wr acc, c.F, c.D, b :: c.N, c.C, c.T, r⟩
    | [] => ⟨if acc then wm false else reject, c.F, c.D, c.N, c.C, c.T, []⟩
  | accept => c
  | reject => c

structure Reach (a b : Cfg) (n : ℕ) : Prop where
  run : step^[n] a = b

theorem Reach.one (a : Cfg) : Reach a (step a) 1 := ⟨rfl⟩

theorem Reach.trans {a b c : Cfg} {m n : ℕ} (p : Reach a b m) (q : Reach b c n) :
    Reach a c (m+n) := ⟨by rw [Nat.add_comm, Function.iterate_add_apply, p.run, q.run]⟩

theorem Reach.cast {a b : Cfg} {m n : ℕ} (p : Reach a b m) (e : m = n) : Reach a b n := e ▸ p

/-! Storage by a potential that never increases. -/

def space (c : Cfg) : ℕ :=
  c.F.length + c.D.length + c.N.length + c.C.length + c.T.length + c.R.length

/-- Cells still to be pushed without a matching pop. -/
def pending (c : Cfg) : ℕ :=
  match c.state with
  | cp1 => c.N.length + c.T.length
  | cp2 => c.T.length
  | dset | nset => 1
  | _ => 0

theorem potential_step (c : Cfg) : space (step c) + pending (step c) ≤ space c + pending c := by
  obtain ⟨s, F, D, N, C, T, R⟩ := c
  cases s <;> simp only [step] <;> (repeat' split) <;> simp_all [space, pending] <;> omega

theorem potential_iter (c : Cfg) (i : ℕ) : space (step^[i] c) ≤ space c + pending c := by
  have : ∀ i, space (step^[i] c) + pending (step^[i] c) ≤ space c + pending c := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply']; exact (potential_step _).trans ih
  exact le_trans (Nat.le_add_right _ _) (this i)

/-! Copy. -/

theorem cp1_run (F D N C T R : List Bool) :
    Reach ⟨cp1, F, D, N, C, T, R⟩ ⟨cp2, F, D, [], C, N.reverse ++ T, R⟩ (N.length + 1) := by
  induction N generalizing T with
  | nil => exact ⟨rfl⟩
  | cons b N ih =>
    have q := (Reach.one ⟨cp1, F, D, b :: N, C, T, R⟩).trans (ih (b :: T))
    have e : N.reverse ++ b :: T = (b :: N).reverse ++ T := by simp
    rw [e] at q
    exact q.cast (by simp only [List.length_cons]; omega)

theorem cp2_run (F D N C T R : List Bool) :
    Reach ⟨cp2, F, D, N, C, T, R⟩ ⟨sk, F, D, T.reverse ++ N, T.reverse ++ C, [], R⟩ (T.length + 1) := by
  induction T generalizing N C with
  | nil => exact ⟨rfl⟩
  | cons b T ih =>
    have h := (Reach.one ⟨cp2, F, D, N, C, b :: T, R⟩).trans (ih (b :: N) (b :: C))
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact h.cast (by simp only [List.length_cons]; omega)

/-! Decrement of C with an unloading trail. -/

theorem dun_run (F D N C R : List Bool) (j : ℕ) :
    Reach ⟨dun, F, D, N, C, List.replicate j true, R⟩
      ⟨mv, F, D, N, List.replicate j true ++ C, [], R⟩ (j + 1) := by
  induction j generalizing C with
  | zero => exact ⟨rfl⟩
  | succ j ih =>
    have h := (Reach.one ⟨dun, F, D, N, C, List.replicate (j+1) true, R⟩).trans (ih (true :: C))
    have e : List.replicate j true ++ true :: C = List.replicate (j+1) true ++ C := by
      simp [List.replicate_succ']
    rw [e] at h
    exact h.cast (by omega)

theorem dz_some (F D N R : List Bool) (C c' : List Bool) (j : ℕ) (h : (dec C).1 = some c') :
    Reach ⟨dz, F, D, N, C, List.replicate j true, R⟩
      ⟨mv, F, D, N, List.replicate j true ++ c', [], R⟩ (2*(dec C).2 + j + 1) := by
  induction C generalizing c' j with
  | nil => simp [dec] at h
  | cons b r ih =>
    cases b with
    | true =>
      simp only [dec, Option.some.injEq] at h
      subst h
      have q := ((Reach.one ⟨dz, F, D, N, true :: r, List.replicate j true, R⟩).trans
        (Reach.one ⟨dset, F, D, N, r, List.replicate j true, R⟩)).trans
        (dun_run F D N (false :: r) R j)
      exact q.cast (by simp only [dec]; omega)
    | false =>
      simp only [dec, Option.map_eq_some_iff] at h
      obtain ⟨c'', e, rfl⟩ := h
      have q := (Reach.one ⟨dz, F, D, N, false :: r, List.replicate j true, R⟩).trans
        (ih c'' (j+1) e)
      have e2 : List.replicate (j+1) true ++ c'' = List.replicate j true ++ true :: c'' := by
        simp [List.replicate_succ']
      rw [e2] at q
      exact q.cast (by simp only [dec]; omega)

theorem dz_none (F D N R : List Bool) (C : List Bool) (j : ℕ) (h : (dec C).1 = none) :
    Reach ⟨dz, F, D, N, C, List.replicate j true, R⟩
      ⟨clr, F, D, N, [], List.replicate (j + C.length) true, R⟩ (C.length + 1) := by
  induction C generalizing j with
  | nil => exact ⟨rfl⟩
  | cons b r ih =>
    cases b with
    | true => simp [dec] at h
    | false =>
      simp only [dec, Option.map_eq_none_iff] at h
      have q := (Reach.one ⟨dz, F, D, N, false :: r, List.replicate j true, R⟩).trans (ih (j+1) h)
      have e : j + 1 + r.length = j + (false :: r).length := by simp only [List.length_cons]; omega
      rw [e] at q
      exact q.cast (by simp only [List.length_cons]; omega)

/-! Moving one field to D. -/

theorem mv_run (f : Field) (F D N C T R : List Bool) :
    Reach ⟨mv, enc f ++ F, D, N, C, T, R⟩ ⟨sk, F, (enc f).reverse ++ D, N, C, T, R⟩
      (2*f.length + 1) := by
  induction f generalizing D with
  | nil => exact ⟨rfl⟩
  | cons b f ih =>
    have q := ((Reach.one ⟨mv, enc (b :: f) ++ F, D, N, C, T, R⟩).trans
      (Reach.one ⟨mvb, b :: (enc f ++ F), true :: D, N, C, T, R⟩)).trans (ih (b :: true :: D))
    have e : (enc f).reverse ++ b :: true :: D = (enc (b :: f)).reverse ++ D := by
      simp [enc]
    rw [e] at q
    exact q.cast (by simp only [List.length_cons]; omega)

/-! Clearing the trail and decrementing N. -/

theorem clr_run (F D N C R : List Bool) (z : ℕ) :
    Reach ⟨clr, F, D, N, C, List.replicate z true, R⟩ ⟨nd, F, D, N, C, [], R⟩ (z + 1) := by
  induction z with
  | zero => exact ⟨rfl⟩
  | succ z ih => exact ((Reach.one ⟨clr, F, D, N, C, List.replicate (z+1) true, R⟩).trans ih).cast (by omega)

theorem nun_run (F D N C R : List Bool) (j : ℕ) :
    Reach ⟨nun, F, D, N, C, List.replicate j true, R⟩
      ⟨wm false, F, D, List.replicate j true ++ N, C, [], R⟩ (j + 1) := by
  induction j generalizing N with
  | zero => exact ⟨rfl⟩
  | succ j ih =>
    have h := (Reach.one ⟨nun, F, D, N, C, List.replicate (j+1) true, R⟩).trans (ih (true :: N))
    have e : List.replicate j true ++ true :: N = List.replicate (j+1) true ++ N := by
      simp [List.replicate_succ']
    rw [e] at h
    exact h.cast (by omega)

theorem nd_some (F D C R : List Bool) (N n' : List Bool) (j : ℕ) (h : (dec N).1 = some n') :
    Reach ⟨nd, F, D, N, C, List.replicate j true, R⟩
      ⟨wm false, F, D, List.replicate j true ++ n', C, [], R⟩ (2*(dec N).2 + j + 1) := by
  induction N generalizing n' j with
  | nil => simp [dec] at h
  | cons b r ih =>
    cases b with
    | true =>
      simp only [dec, Option.some.injEq] at h
      subst h
      have q := ((Reach.one ⟨nd, F, D, true :: r, C, List.replicate j true, R⟩).trans
        (Reach.one ⟨nset, F, D, r, C, List.replicate j true, R⟩)).trans
        (nun_run F D (false :: r) C R j)
      exact q.cast (by simp only [dec]; omega)
    | false =>
      simp only [dec, Option.map_eq_some_iff] at h
      obtain ⟨n'', e, rfl⟩ := h
      have q := (Reach.one ⟨nd, F, D, false :: r, C, List.replicate j true, R⟩).trans
        (ih n'' (j+1) e)
      have e2 : List.replicate (j+1) true ++ n'' = List.replicate j true ++ true :: n'' := by
        simp [List.replicate_succ']
      rw [e2] at q
      exact q.cast (by simp only [dec]; omega)

theorem nd_none (F D C R : List Bool) (N : List Bool) (j : ℕ) (h : (dec N).1 = none) :
    ∃ T', Reach ⟨nd, F, D, N, C, List.replicate j true, R⟩ ⟨reject, F, D, [], C, T', R⟩ (N.length + 1) := by
  induction N generalizing j with
  | nil => exact ⟨_, ⟨rfl⟩⟩
  | cons b r ih =>
    cases b with
    | true => simp [dec] at h
    | false =>
      simp only [dec, Option.map_eq_none_iff] at h
      obtain ⟨T', q⟩ := ih (j+1) h
      exact ⟨T', ((Reach.one ⟨nd, F, D, false :: r, C, List.replicate j true, R⟩).trans q).cast
        (by simp only [List.length_cons]; omega)⟩

/-! Skipping n fields. -/

theorem sk_go (f : Field) (G D N C T R : List Bool) :
    Reach ⟨sk, enc f ++ G, D, N, C, T, R⟩ ⟨dz, enc f ++ G, D, N, C, T, R⟩ 1 := by
  cases f <;> exact ⟨rfl⟩

theorem skip_run (fs : List Field) (c D N R : List Bool) :
    ∃ t, t ≤ 2*c.count false + c.length + 2*(fs.map List.length).sum + 7*fs.length + 2 ∧
      (fs.length ≤ payloadNat c → ∃ c'', Reach ⟨sk, fs.flatMap enc, D, N, c, [], R⟩
        ⟨accept, [], (fs.flatMap enc).reverse ++ D, N, c'', [], R⟩ t) ∧
      (payloadNat c < fs.length → ∃ z ≤ c.length, Reach ⟨sk, fs.flatMap enc, D, N, c, [], R⟩
        ⟨clr, (fs.drop (payloadNat c)).flatMap enc, ((fs.take (payloadNat c)).flatMap enc).reverse ++ D,
          N, [], List.replicate z true, R⟩ t) := by
  induction fs generalizing c D with
  | nil => exact ⟨1, by omega, fun _ => ⟨c, ⟨rfl⟩⟩, fun h => absurd h (by simp)⟩
  | cons f fs ih =>
    rcases e : dec c with ⟨_ | c', d⟩
    · have z := (dec_none c).mp (by rw [e])
      have dc := dec_charge c
      rw [e] at dc
      refine ⟨1 + (c.length + 1), by simp only [List.length_cons] at *; omega,
        fun h => absurd h (by simp [z]), fun _ => ⟨c.length, le_rfl, ?_⟩⟩
      rw [z, List.drop_zero, List.take_zero, List.flatMap_nil, List.reverse_nil, List.nil_append,
        List.flatMap_cons]
      exact (sk_go f _ D N c [] R).trans (by simpa using dz_none (enc f ++ fs.flatMap enc) D N R c 0 (by rw [e]))
    · obtain ⟨v, l, p⟩ := dec_some c c' (by rw [e])
      rw [e] at p
      simp only at p
      obtain ⟨t, tb, ha, hb⟩ := ih c' ((enc f).reverse ++ D)
      have q1 := dz_some (enc f ++ fs.flatMap enc) D N R c c' 0 (by rw [e])
      rw [e] at q1
      simp only [List.replicate_zero, List.nil_append] at q1
      have pre := (((sk_go f (fs.flatMap enc) D N c [] R).trans q1).trans
        (mv_run f (fs.flatMap enc) D N c' [] R)).cast (n := 2*d + 2*f.length + 3) (by omega)
      refine ⟨2*d + 2*f.length + 3 + t, ?_, ?_, ?_⟩
      · simp only [List.length_cons, List.map_cons, List.sum_cons] at *
        omega
      · intro h
        obtain ⟨c'', q⟩ := ha (by simp at h; omega)
        refine ⟨c'', ?_⟩
        rw [List.flatMap_cons]
        have r : (fs.flatMap enc).reverse ++ ((enc f).reverse ++ D) =
            (enc f ++ fs.flatMap enc).reverse ++ D := by simp
        rw [← r]
        exact pre.trans q
      · intro h
        obtain ⟨z, zl, q⟩ := hb (by simp at h; omega)
        refine ⟨z, by omega, ?_⟩
        rw [← v, List.flatMap_cons, List.drop_succ_cons, List.take_succ_cons, List.flatMap_cons]
        have r : ((fs.take (payloadNat c')).flatMap enc).reverse ++ ((enc f).reverse ++ D) =
            (enc f ++ (fs.take (payloadNat c')).flatMap enc).reverse ++ D := by simp
        rw [← r]
        exact pre.trans q

/-! Comparing one word field with N. -/

theorem wt_run (F D C T : List Bool) (N R : List Bool) (acc : Bool) :
    Reach ⟨wt acc, F, D, N, C, T, R⟩ ⟨wr (leq acc [] N).1, F, D, [], C, T, N.reverse ++ R⟩
      (N.length + 1) := by
  induction N generalizing acc R with
  | nil => cases acc <;> exact ⟨by simp [step, leq]⟩
  | cons b n ih =>
    have q := (Reach.one ⟨wt acc, F, D, b :: n, C, T, R⟩).trans (ih (b :: R) (acc || b))
    have e1 : (leq acc [] (b :: n)).1 = (leq (acc || b) [] n).1 := by simp only [leq]
    have e2 : n.reverse ++ b :: R = (b :: n).reverse ++ R := by simp
    rw [e1, ← e2]
    exact q.cast (by simp only [List.length_cons]; omega)

theorem wbits_run (k : Field) (F D C T : List Bool) (N R : List Bool) (acc : Bool) :
    Reach ⟨wm acc, enc k ++ F, D, N, C, T, R⟩
      ⟨wr (leq acc k N).1, F, (enc k).reverse ++ D, [], C, T, N.reverse ++ R⟩
      (3*k.length + (N.length - k.length) + 2) := by
  induction k generalizing acc N R D with
  | nil =>
    have q := (Reach.one ⟨wm acc, enc [] ++ F, D, N, C, T, R⟩).trans (wt_run F (false :: D) C T N R acc)
    exact q.cast (by simp only [List.length_nil]; omega)
  | cons a k ih =>
    have two := (Reach.one ⟨wm acc, enc (a :: k) ++ F, D, N, C, T, R⟩).trans
      (Reach.one ⟨wb acc, a :: (enc k ++ F), true :: D, N, C, T, R⟩)
    have e0 : (enc k).reverse ++ a :: true :: D = (enc (a :: k)).reverse ++ D := by simp [enc]
    cases N with
    | nil =>
      have q := (two.trans (Reach.one ⟨wc acc a, enc k ++ F, a :: true :: D, [], C, T, R⟩)).trans
        (ih (a :: true :: D) [] R (acc && !a))
      have e1 : (leq acc (a :: k) []).1 = (leq (acc && !a) k []).1 := by simp only [leq]
      rw [e1, ← e0]
      exact q.cast (by simp only [List.length_cons, List.length_nil]; omega)
    | cons b n =>
      have q := (two.trans (Reach.one ⟨wc acc a, enc k ++ F, a :: true :: D, b :: n, C, T, R⟩)).trans
        (ih (a :: true :: D) n (b :: R) (if a = b then acc else b))
      have e1 : (leq acc (a :: k) (b :: n)).1 = (leq (if a = b then acc else b) k n).1 := by
        simp only [leq]
      have e2 : n.reverse ++ b :: R = (b :: n).reverse ++ R := by simp
      rw [e1, ← e0, ← e2]
      exact q.cast (by simp only [List.length_cons]; omega)

theorem wr_run (F D C T : List Bool) (R N : List Bool) (b : Bool) :
    Reach ⟨wr b, F, D, N, C, T, R⟩ ⟨if b then wm false else reject, F, D, R.reverse ++ N, C, T, []⟩
      (R.length + 1) := by
  induction R generalizing N with
  | nil => cases b <;> exact ⟨rfl⟩
  | cons x r ih =>
    have q := (Reach.one ⟨wr b, F, D, N, C, T, x :: r⟩).trans (ih (x :: N))
    have e : r.reverse ++ x :: N = (x :: r).reverse ++ N := by simp
    rw [← e]
    exact q.cast (by simp only [List.length_cons]; omega)

theorem wfield_run (k : Field) (F D N C T : List Bool) (acc : Bool) :
    Reach ⟨wm acc, enc k ++ F, D, N, C, T, []⟩
      ⟨if (leq acc k N).1 then wm false else reject, F, (enc k).reverse ++ D, N, C, T, []⟩
      (3*k.length + (N.length - k.length) + N.length + 3) := by
  have q := (wbits_run k F D C T N [] acc).trans (wr_run F ((enc k).reverse ++ D) C T (N.reverse ++ []) [] _)
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at q
  exact q.cast (by omega)

theorem words_run (ks : List Field) (D N C T : List Bool) :
    ∃ c t, Reach ⟨wm false, ks.flatMap enc, D, N, C, T, []⟩ c t ∧
      t ≤ 3*(ks.map List.length).sum + ks.length*(2*N.length + 3) + 1 ∧
      (c.state = accept ∨ c.state = reject) ∧ (c.state = accept ↔ (words N ks).1 = true) := by
  induction ks generalizing D with
  | nil => exact ⟨⟨accept, [], D, N, C, T, []⟩, 1, ⟨rfl⟩, by simp, Or.inl rfl, by simp [words]⟩
  | cons k ks ih =>
    have q := wfield_run k (ks.flatMap enc) D N C T false
    rw [← List.flatMap_cons] at q
    by_cases h : (leq false k N).1 = true
    · rw [if_pos h] at q
      obtain ⟨c, t, p, tb, st, ac⟩ := ih ((enc k).reverse ++ D)
      refine ⟨c, _, q.trans p, ?_, st, ?_⟩
      · simp only [List.length_cons, List.map_cons, List.sum_cons]
        rw [Nat.add_mul]
        omega
      · rw [ac]; simp [words, h]
    · rw [if_neg h] at q
      refine ⟨_, _, q, ?_, Or.inr rfl, ?_⟩
      · simp only [List.length_cons, List.map_cons, List.sum_cons]
        rw [Nat.add_mul]
        have : N.length - k.length ≤ N.length := Nat.sub_le _ _
        have : 0 ≤ ks.length * (2*N.length + 3) := Nat.zero_le _
        omega
      · simp [words, h]

/-! The whole step. -/

def bstart (f : Field) (rest : List Field) : Cfg := ⟨cp1, rest.flatMap enc, [], f, [], [], []⟩

theorem halts_of (c : Cfg) (h : c.state = accept ∨ c.state = reject) : step c = c := by
  obtain ⟨s, F, D, N, C, T, R⟩ := c
  rcases h with h | h <;> (simp only at h; subst h; rfl)

/-- The body range machine on any header f and field list: it halts in at
most 2m²+23m+9 transitions when f, the field count and the field cells are
each at most m, never holds more than the field stack plus 2|f| cells, and
accepts exactly when the declared body range step does. -/
theorem body_run (f : Field) (rest : List Field) (m : ℕ) (hf : f.length ≤ m)
    (hr : rest.length ≤ m) (hs : (rest.map List.length).sum ≤ m) :
    ∃ c t, Reach (bstart f rest) c t ∧ step c = c ∧
      (c.state = accept ↔ (bodyRange f rest).1 = true) ∧ t ≤ 2*m*m + 23*m + 9 ∧
      ∀ i, space (step^[i] (bstart f rest)) ≤ (rest.flatMap enc).length + 2*f.length := by
  have storage : ∀ i, space (step^[i] (bstart f rest)) ≤ (rest.flatMap enc).length + 2*f.length := by
    intro i
    have h2 : space (bstart f rest) + pending (bstart f rest) = (rest.flatMap enc).length + 2*f.length := by
      simp [bstart, space, pending]; omega
    exact (potential_iter _ i).trans h2.le
  have copy := (cp1_run (rest.flatMap enc) [] f [] [] []).trans
    (cp2_run (rest.flatMap enc) [] [] [] (f.reverse ++ []) [])
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at copy
  obtain ⟨t, tb, ha, hb⟩ := skip_run rest f [] f []
  have zf : f.count false ≤ f.length := List.count_le_length
  by_cases hk : rest.length ≤ payloadNat f
  · obtain ⟨c'', q⟩ := ha hk
    refine ⟨_, _, copy.trans q, rfl, ?_, ?_, storage⟩
    · simp only [true_iff]
      rw [bodyRange_spec, readWord_isSome, ← List.map_drop, List.drop_eq_nil_of_le hk]
      simp
    · omega
  · obtain ⟨z, zl, q⟩ := hb (by omega)
    have pre := (copy.trans q).trans (clr_run _ _ f [] [] z)
    rcases e : dec f with ⟨_ | n', d⟩
    · obtain ⟨T', r⟩ := nd_none ((rest.drop (payloadNat f)).flatMap enc)
        (((rest.take (payloadNat f)).flatMap enc).reverse ++ []) [] [] f 0 (by rw [e])
      refine ⟨_, _, pre.trans r, rfl, ?_, ?_, storage⟩
      · have z := (dec_none f).mp (by rw [e])
        simp only [reduceCtorEq, false_iff]
        rw [bodyRange_spec, readWord_isSome, z]
        intro h
        cases rest with
        | nil => simp at hk
        | cons g gs => have := h (payloadNat g) (by simp); omega
      · omega
    · obtain ⟨v, l, -⟩ := dec_some f n' (by rw [e])
      have dc := dec_charge f
      rw [e] at dc
      simp only at dc
      have r := nd_some ((rest.drop (payloadNat f)).flatMap enc)
        (((rest.take (payloadNat f)).flatMap enc).reverse ++ []) [] [] f n' 0 (by rw [e])
      rw [e] at r
      simp only [List.replicate_zero, List.nil_append] at r
      obtain ⟨c, t', p, tb', st, ac⟩ := words_run (rest.drop (payloadNat f))
        (((rest.take (payloadNat f)).flatMap enc).reverse ++ []) n' [] []
      refine ⟨c, _, (pre.trans r).trans p, halts_of c st, ?_, ?_, storage⟩
      · rw [ac, words_spec, bodyRange_spec, readWord_isSome, ← List.map_drop]
        simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        constructor <;> intro h k hk <;> have := h k hk <;> omega
      · have dl : (rest.drop (payloadNat f)).length ≤ m := by simp; omega
        have ds : ((rest.drop (payloadNat f)).map List.length).sum ≤ m := by
          rw [List.map_drop]; exact (drop_sum_le _ _).trans hs
        have prod : (rest.drop (payloadNat f)).length * (2*n'.length + 3) ≤ m * (2*m + 3) :=
          Nat.mul_le_mul dl (by omega)
        linarith [tb, tb', zl, dc, prod, ds, hf, hr, hs, zf]

end MRCN.Incidence.Wiring.Header.Body
