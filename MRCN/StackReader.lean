import MRCN.StackDiagram
import MRCN.IncidenceBits

/-! Reading the raw input. The program consumes the bits on the third work
stack, checks the framing and the canonical spelling of each field, and
collects the numbers in a register. It accepts exactly the encodings of
lists of naturals, in linearly many transitions, so no later comparison
with a re-encoding is needed. -/
set_option autoImplicit false
namespace MRCN.Machines.Wire
open Prog Incidence.Wiring Split.Encoded.Input
open Reg

/-- Only F and the work stacks are in use. -/
abbrev rd (l : List ℕ) (x y z : List Cell) : Stacks (Work Reg) Cell := lay (enc blank) F D (row l) [] x y z

def word (x : List Bool) : List Cell := x.map some

/-- Move leading ones to work stack 0 and drop the zero after them. -/
def ticks : Machine Bool :=
  loop (S := Unit) (fun _ => (pop (.inr 2)).bind fun
    | some (some true) => push (.inr 0) (some true) ;; ret (.inl ())
    | some (some false) => ret (.inr true)
    | _ => ret (.inr false)) ()

/-- Copy one bit for each tick to work stack 1. -/
def fetch : Machine Bool :=
  loop (S := Unit) (fun _ => (pop (.inr 0)).bind fun
    | none => ret (.inr true)
    | some _ => (pop (.inr 2)).bind fun
      | some (some b) => push (.inr 1) (some b) ;; ret (.inl ())
      | _ => ret (.inr false)) ()

/-- The last bit read must not be zero. -/
def sound : Machine Bool :=
  (pop (.inr 1)).bind fun
    | some (some false) => ret false
    | some c => push (.inr 1) c ;; ret true
    | none => ret true

def field : Machine Bool :=
  ticks.bind fun a => if a = false then ret false else fetch.bind fun b => if b = false then ret false else
    sound.bind fun c => if c = false then ret false else write 1 F ;; ret true

def reader : Machine Bool :=
  loop (S := Unit) (fun _ => (pop (.inr 2)).bind fun
    | some (some true) => field.bind fun b => if b = false then ret (.inr false) else ret (.inl ())
    | some (some false) => (pop (.inr 2)).bind fun c => ret (.inr (c = none))
    | _ => ret (.inr false)) ()

theorem ticks_some (j : ℕ) (r : List Bool) (l : List ℕ) (x y : List Cell) :
    Runs ticks (rd l x y (word (List.replicate j true ++ false :: r))) true
      (rd l (List.replicate j (some true) ++ x) y (word r)) (3*j + 2) := by
  induction j generalizing x with
  | zero =>
    exact Runs.to (Runs.last (Runs.bind (Runs.some (a := some false) (l := word r) rfl) (Runs.ret _ _))) rfl
      (by simp) le_rfl
  | succ j ih =>
    refine Runs.to (Runs.next (Runs.bind (Runs.some (a := some true) (l := word (List.replicate j true ++ false :: r)) rfl)
      (Runs.andThen (Runs.push _ _ _) (Runs.ret _ _))) (by simpa using ih (some true :: x))) rfl ?_ (by omega)
    rw [show List.replicate j (some true) ++ some true :: x = List.replicate (j+1) (some true) ++ x by
      simp [List.replicate_succ']]

theorem ticks_none (j : ℕ) (l : List ℕ) (x y : List Cell) :
    ∃ s', Runs ticks (rd l x y (word (List.replicate j true))) false s' (3*j + 2) := by
  induction j generalizing x with
  | zero => exact ⟨_, Runs.to (Runs.last (Runs.bind (Runs.none rfl) (Runs.ret _ _))) rfl rfl le_rfl⟩
  | succ j ih =>
    obtain ⟨s', h⟩ := ih (some true :: x)
    exact ⟨s', Runs.to (Runs.next (Runs.bind (Runs.some (a := some true) (l := word (List.replicate j true)) rfl)
      (Runs.andThen (Runs.push _ _ _) (Runs.ret _ _))) (by simpa using h)) rfl rfl (by omega)⟩

theorem fetch_some (f r : List Bool) (l : List ℕ) (y : List Cell) :
    Runs fetch (rd l (List.replicate f.length (some true)) y (word (f ++ r))) true
      (rd l [] ((word f).reverse ++ y) (word r)) (4*f.length + 2) := by
  induction f generalizing y with
  | nil => exact Runs.to (Runs.last (Runs.bind (Runs.none rfl) (Runs.ret _ _))) rfl (by simp [word]) (by simp)
  | cons b f ih =>
    refine Runs.to (Runs.next (Runs.bind (Runs.some (a := some true) (l := List.replicate f.length (some true)) rfl)
      (Runs.bind (Runs.some (a := some b) (l := word (f ++ r)) rfl) (Runs.andThen (Runs.push _ _ _) (Runs.ret _ _))))
      (by simpa using ih (some b :: y))) rfl ?_ (by simp only [List.length_cons]; omega)
    simp [word]

theorem fetch_none (r : List Bool) (j : ℕ) (h : r.length < j) (l : List ℕ) (y : List Cell) :
    ∃ s', Runs fetch (rd l (List.replicate j (some true)) y (word r)) false s' (4*j + 2) := by
  induction r generalizing j y with
  | nil =>
    obtain ⟨j, rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by simp at h; omega⟩
    exact ⟨_, Runs.to (Runs.last (Runs.bind (Runs.some (a := some true) (l := List.replicate j (some true)) rfl)
      (Runs.bind (Runs.none rfl) (Runs.ret _ _)))) rfl rfl (by omega)⟩
  | cons b r ih =>
    obtain ⟨j, rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by simp at h; omega⟩
    obtain ⟨s', q⟩ := ih j (by simpa using h) (some b :: y)
    exact ⟨s', Runs.to (Runs.next (Runs.bind (Runs.some (a := some true) (l := List.replicate j (some true)) rfl)
      (Runs.bind (Runs.some (a := some b) (l := word r) rfl) (Runs.andThen (Runs.push _ _ _) (Runs.ret _ _))))
      (by simpa using q)) rfl rfl (by omega)⟩

/-- Canonical spelling: no zero at the high end. -/
def Tight (f : List Bool) : Prop := f.getLast? ≠ some false

instance (f : List Bool) : Decidable (Tight f) := inferInstanceAs (Decidable (_ ≠ _))

theorem bits_tight (x : ℕ) : Tight x.bits := by
  unfold Tight
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases h : x = 0
    · subst h; simp
    · have e := bits_pos h
      by_cases h2 : x/2 = 0
      · rw [e, h2]
        have : x = 1 := by omega
        simp [this]
      · have := ih (x/2) (by omega)
        rw [e]
        have n0 := bits_pos h2
        rw [n0] at this ⊢
        rwa [List.getLast?_cons_cons]

theorem sound_runs (f : List Bool) (l : List ℕ) (z : List Cell) :
    ∃ s', Runs sound (rd l [] (word f).reverse z) (decide (Tight f)) s' 2 ∧
      (Tight f → s' = rd l [] (word f).reverse z) := by
  rcases List.eq_nil_or_concat f with rfl | ⟨f, b, rfl⟩
  · exact ⟨_, Runs.to (Runs.bind (Runs.none rfl) (Runs.ret _ _)) (by simp [Tight]) rfl (by omega), fun _ => rfl⟩
  · have e : (word (f ++ [b])).reverse = some b :: (word f).reverse := by simp [word]
    simp only [List.concat_eq_append]
    rw [e]
    cases b with
    | false => exact ⟨_, Runs.to (Runs.bind (Runs.some (a := some false) rfl) (Runs.ret _ _)) (by simp [Tight]) rfl
        (by omega), fun h => by simp [Tight] at h⟩
    | true =>
      refine ⟨_, Runs.to (Runs.bind (Runs.some (a := some true) rfl) (Runs.andThen (Runs.push _ _ _) (Runs.ret _ _)))
        (by simp [Tight]) rfl le_rfl, fun _ => by simp⟩

theorem prefix_unique {j k : ℕ} {r t : List Bool}
    (h : List.replicate j true ++ false :: r = List.replicate k true ++ false :: t) : j = k ∧ r = t := by
  induction j generalizing k with
  | zero => cases k with
    | zero => simpa using h
    | succ k => simp [List.replicate_succ] at h
  | succ j ih => cases k with
    | zero => simp [List.replicate_succ] at h
    | succ k =>
      have := ih (k := k) (by simpa [List.replicate_succ] using h)
      exact ⟨by rw [this.1], this.2⟩

theorem split_ones (x : List Bool) :
    (∃ j r, x = List.replicate j true ++ false :: r) ∨ ∃ j, x = List.replicate j true := by
  induction x with
  | nil => exact Or.inr ⟨0, rfl⟩
  | cons b x ih =>
    cases b with
    | false => exact Or.inl ⟨0, x, rfl⟩
    | true =>
      rcases ih with ⟨j, r, rfl⟩ | ⟨j, rfl⟩
      · exact Or.inl ⟨j+1, r, by simp [List.replicate_succ]⟩
      · exact Or.inr ⟨j+1, by simp [List.replicate_succ]⟩

/-- One field: either the input starts with a canonical field, which is
moved to F, or the program rejects. -/
theorem field_runs (x : List Bool) (l : List ℕ) :
    (∃ y t, x = natField y ++ t ∧
      Runs field (rd l [] [] (word x)) true (rd (y :: l) [] [] (word t)) (10*y.bits.length + 11)) ∨
    ((∀ y t, x ≠ natField y ++ t) ∧ ∃ s', Runs field (rd l [] [] (word x)) false s' (10*x.length + 11)) := by
  have shape (y : ℕ) (t : List Bool) : natField y ++ t =
      List.replicate y.bits.length true ++ false :: (y.bits ++ t) := by simp [natField]
  rcases split_ones x with ⟨j, r, rfl⟩ | ⟨j, rfl⟩
  · have t1 := ticks_some j r l [] []
    rw [List.append_nil] at t1
    by_cases h : r.length < j
    · right
      refine ⟨fun y t e => ?_, ?_⟩
      · rw [shape] at e
        obtain ⟨rfl, rfl⟩ := prefix_unique e
        simp at h
      · obtain ⟨s', q⟩ := fetch_none r j h l []
        exact ⟨s', Runs.to (p := field) (Runs.bind t1 (Runs.bind q (Runs.ret _ _))) rfl rfl (by simp; omega)⟩
    · obtain ⟨f, t, rfl, rfl⟩ : ∃ f t, r = f ++ t ∧ f.length = j :=
        ⟨r.take j, r.drop j, (List.take_append_drop _ _).symm, by simp; omega⟩
      have t2 := fetch_some f t l []
      rw [List.append_nil] at t2
      obtain ⟨s', t3, g⟩ := sound_runs f l (word t)
      by_cases c : Tight f
      · left
        have e := bits_of f c
        have w := write_runs 1 F f (rd l [] (word f).reverse (word t)) rfl
        rw [g c, decide_eq_true c] at t3
        refine ⟨payloadNat f, t, by rw [shape, e], ?_⟩
        rw [e]
        refine Runs.to (p := field) (Runs.bind t1 (Runs.bind t2 (Runs.bind t3 (Runs.andThen w (Runs.ret _ _))))) rfl ?_
          (by omega)
        simp [rd, row, e]
      · right
        rw [decide_eq_false c] at t3
        refine ⟨fun y t' e => ?_, s', Runs.to (p := field) (Runs.bind t1 (Runs.bind t2 (Runs.bind t3 (Runs.ret _ _)))) rfl rfl
          (by simp; omega)⟩
        rw [shape] at e
        obtain ⟨a, b⟩ := prefix_unique e
        obtain ⟨rfl, -⟩ := List.append_inj b a
        exact c (bits_tight y)
  · right
    refine ⟨fun y t e => ?_, ?_⟩
    · rw [shape] at e
      have := congrArg (fun l => false ∈ l) e
      simp [List.mem_replicate] at this
    · obtain ⟨s', q⟩ := ticks_none j l [] []
      exact ⟨s', Runs.to (p := field) (Runs.bind q (Runs.ret _ _)) rfl rfl (by simp; omega)⟩

theorem fields_cons (y : ℕ) (xs : List ℕ) : encodeFields (y :: xs) = true :: (natField y ++ encodeFields xs) := by
  rw [encodeFields_eq, encodeFields_eq]; rfl

/-- The reader accepts exactly the encodings of lists of naturals. -/
theorem reader_runs (x : List Bool) :
    (∃ xs, x = encodeFields xs ∧
      Runs reader (rd [] [] [] (word x)) true (rd xs.reverse [] [] []) (13*x.length + 14)) ∨
    ((∀ xs, x ≠ encodeFields xs) ∧ ∃ s', Runs reader (rd [] [] [] (word x)) false s' (13*x.length + 14)) := by
  suffices H : ∀ n (x : List Bool) (l : List ℕ), x.length = n →
      (∃ xs, x = encodeFields xs ∧
        Runs reader (rd l [] [] (word x)) true (rd (xs.reverse ++ l) [] [] []) (13*x.length + 14)) ∨
      ((∀ xs, x ≠ encodeFields xs) ∧ ∃ s', Runs reader (rd l [] [] (word x)) false s' (13*x.length + 14)) by
    simpa using H x.length x [] rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x l hx
    have nil_ne : ∀ xs, encodeFields xs ≠ [] := by
      intro xs; cases xs
      · simp [encodeFields]
      · rw [fields_cons]; simp
    rcases x with _ | ⟨_ | _, x⟩
    · right
      exact ⟨fun xs e => nil_ne xs e.symm, _, Runs.to (p := reader) (Runs.last (Runs.bind (Runs.none rfl) (Runs.ret _ _))) rfl rfl (by omega)⟩
    · cases x with
      | nil =>
        left
        refine ⟨[], rfl, Runs.to (p := reader) (Runs.last (Runs.bind (Runs.some (a := some false) (l := []) rfl) (Runs.bind
          (Runs.none (by simp)) (Runs.ret _ _)))) (by simp) (by simp) (by simp)⟩
      | cons b x =>
        right
        refine ⟨fun xs e => ?_, _, Runs.to (p := reader) (Runs.last (Runs.bind (Runs.some (a := some false) (l := word (b :: x)) rfl) (Runs.bind
          (Runs.some (a := some b) (l := word x) (by simp [word])) (Runs.ret _ _)))) (by simp) rfl (by simp)⟩
        cases xs with
        | nil => simp [encodeFields] at e
        | cons y xs => rw [fields_cons] at e; simp at e
    · have p : Runs (pop (.inr 2)) (rd l [] [] (word (true :: x))) (some (some true)) (rd l [] [] (word x)) 1 :=
        Runs.to (Runs.some (a := some true) (l := word x) rfl) rfl (by simp) le_rfl
      rcases field_runs x l with ⟨y, t, rfl, r⟩ | ⟨no, s', r⟩
      · have len : (natField y ++ t).length = 2*y.bits.length + 1 + t.length := by simp [natField]; omega
        rcases ih t.length (by rw [← hx]; simp only [List.length_cons, len]; omega) t (y :: l) rfl with
          ⟨xs, rfl, q⟩ | ⟨no, s', q⟩
        · left
          exact ⟨y :: xs, (fields_cons y xs).symm, Runs.to (p := reader) (Runs.next (Runs.bind p (Runs.bind r (Runs.ret _ _))) q) rfl (by simp)
            (by simp only [List.length_cons, len]; omega)⟩
        · right
          refine ⟨fun xs e => ?_, s', Runs.to (p := reader) (Runs.next (Runs.bind p (Runs.bind r (Runs.ret _ _))) q) rfl rfl
            (by simp only [List.length_cons, len]; omega)⟩
          cases xs with
          | nil => simp [encodeFields] at e
          | cons z xs =>
            rw [fields_cons] at e
            simp only [List.cons.injEq, true_and, natField, List.append_assoc, List.cons_append] at e
            obtain ⟨a, b⟩ := prefix_unique e
            exact no xs (List.append_inj b a).2
      · right
        refine ⟨fun xs e => ?_, s', Runs.to (p := reader) (Runs.last (Runs.bind p (Runs.bind r (Runs.ret _ _)))) rfl rfl
          (by simp only [List.length_cons]; omega)⟩
        cases xs with
        | nil => simp [encodeFields] at e
        | cons z xs =>
          rw [fields_cons] at e
          exact no z (encodeFields xs) (by simpa using e)

end MRCN.Machines.Wire
