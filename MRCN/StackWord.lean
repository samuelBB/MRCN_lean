import MRCN.StackProgram
import MRCN.RankCheck

/-! Words on stacks. A numeral is stored low bit on top and closed by a
delimiter. Programs here move, copy, strip and combine such words. The
combination scans two numerals in lockstep, reading a missing bit as zero,
with a finite carry and one output bit in each round. -/
set_option autoImplicit false
namespace MRCN.Machines
open Prog Incidence.Wiring
open Incidence.Wiring.Header (inc)

abbrev Cell := Option Bool

section
variable {K A : Type} [DecidableEq K] [Finite A]

/-- Move a whole stack, reversing it. -/
def pour (a b : K) : Prog K A Unit :=
  loop (S := Unit) (fun _ => (pop a).bind fun
    | none => ret (.inr ())
    | some x => push b x ;; ret (.inl ())) ()

theorem pour_runs {a b : K} (h : a ≠ b) (l : List A) (s : Stacks K A) (e : s a = l) :
    Runs (pour a b) s () (Function.update (Function.update s a []) b (l.reverse ++ s b)) (3*l.length + 2) := by
  induction l generalizing s with
  | nil =>
    refine Runs.to (Runs.last (Runs.bind (Runs.none e) (Runs.ret _ _))) rfl ?_ (by simp)
    stk
  | cons x l ih =>
    refine Runs.to (Runs.next (Runs.bind (Runs.some e) (Runs.andThen (Runs.push _ _ _) (Runs.ret _ _)))
      (ih _ (by simp [h]))) rfl ?_ (by simp only [List.length_cons]; omega)
    stk

/-- Empty a stack. -/
def wipe (a : K) : Prog K A Unit :=
  loop (S := Unit) (fun _ => (pop a).bind fun
    | none => ret (.inr ())
    | some _ => ret (.inl ())) ()

theorem wipe_runs {a : K} (l : List A) (s : Stacks K A) (e : s a = l) :
    Runs (wipe a) s () (Function.update s a []) (2*l.length + 2) := by
  induction l generalizing s with
  | nil =>
    refine Runs.to (Runs.last (Runs.bind (Runs.none e) (Runs.ret _ _))) rfl ?_ (by simp)
    rw [← e]; simp
  | cons x l ih =>
    refine Runs.to (Runs.next (Runs.bind (Runs.some e) (Runs.ret _ _)) (ih _ (by simp))) rfl ?_
      (by simp only [List.length_cons]; omega)
    simp

/-- Move a word up to its delimiter, dropping the delimiter. -/
def scoop (a t : K) : Prog K Cell Unit :=
  loop (S := Unit) (fun _ => (pop a).bind fun
    | some (some b) => push t (some b) ;; ret (.inl ())
    | _ => ret (.inr ())) ()

theorem scoop_runs {a t : K} (h : a ≠ t) (f : List Bool) (l : List Cell) (s : Stacks K Cell)
    (e : s a = f.map some ++ none :: l) :
    Runs (scoop a t) s () (Function.update (Function.update s a l) t ((f.map some).reverse ++ s t))
      (3*f.length + 2) := by
  induction f generalizing s with
  | nil =>
    refine Runs.to (Runs.last (Runs.bind (Runs.some e) (Runs.ret _ _))) rfl ?_ (by simp)
    stk
  | cons x f ih =>
    refine Runs.to (Runs.next (Runs.bind (Runs.some e) (Runs.andThen (Runs.push _ _ _) (Runs.ret _ _)))
      (ih _ (by simp [h]))) rfl ?_ (by simp only [List.length_cons]; omega)
    stk

/-- Drop leading zeros; the high bit is on top here. -/
def strip (t : K) : Prog K Cell Unit :=
  loop (S := Unit) (fun _ => (pop t).bind fun
    | some (some false) => ret (.inl ())
    | some x => push t x ;; ret (.inr ())
    | none => ret (.inr ())) ()

theorem strip_runs {t : K} (f : List Bool) (s : Stacks K Cell) (e : s t = f.map some) :
    Runs (strip t) s () (Function.update s t ((f.dropWhile (· = false)).map some)) (3*f.length + 3) := by
  induction f generalizing s with
  | nil =>
    refine Runs.to (Runs.last (Runs.bind (Runs.none e) (Runs.ret _ _))) rfl ?_ (by simp)
    rw [List.dropWhile_nil, ← e]; simp
  | cons x f ih =>
    cases x with
    | false =>
      refine Runs.to (Runs.next (Runs.bind (Runs.some e) (Runs.ret _ _)) (ih _ (by simp))) rfl ?_
        (by simp only [List.length_cons]; omega)
      simp
    | true =>
      refine Runs.to (Runs.last (Runs.bind (Runs.some e) (Runs.andThen (Runs.push _ _ _) (Runs.ret _ _)))) rfl ?_
        (by simp only [List.length_cons]; omega)
      simp

end

/-! Values of words. -/

theorem pn_cons (b : Bool) (bs : List Bool) :
    payloadNat (b :: bs) = 2 * payloadNat bs + b.toNat := Nat.bit_val _ _

theorem pn_append (f g : List Bool) : payloadNat (f ++ g) = payloadNat f + 2^f.length * payloadNat g := by
  induction f with
  | nil => simp [payloadNat]
  | cons b f ih => rw [List.cons_append, pn_cons, pn_cons, ih, List.length_cons, pow_succ]; ring

/-- A word without a leading zero is the canonical numeral of its value. -/
theorem bits_of (f : List Bool) (h : f.getLast? ≠ some false) : (payloadNat f).bits = f := by
  induction f with
  | nil => simp [payloadNat]
  | cons b f ih =>
    have h' : f.getLast? ≠ some false := by
      cases f with
      | nil => simp
      | cons c f => simpa [List.getLast?_cons_cons] using h
    show (Nat.bit b (payloadNat f)).bits = _
    rw [Nat.bits_append_bit, ih h']
    intro z
    have := ih h'
    rw [z, Nat.zero_bits] at this
    subst this
    cases b
    · simp at h
    · rfl

theorem strip_bits (f : List Bool) : (f.dropWhile (· = false)).reverse = (payloadNat f.reverse).bits := by
  have last : (f.dropWhile (· = false)).reverse.getLast? ≠ some false := by
    rw [List.getLast?_reverse]
    intro e
    have := List.head?_dropWhile_not (fun b : Bool => decide (b = false)) f
    rw [e] at this
    simp at this
  have val : payloadNat (f.dropWhile (· = false)).reverse = payloadNat f.reverse := by
    induction f with
    | nil => rfl
    | cons b f ih =>
      cases b
      · rw [List.reverse_cons, pn_append, List.dropWhile_cons_of_pos (by simp)]
        rw [ih]
        · simp [payloadNat]
        · rw [List.dropWhile_cons_of_pos (by simp)] at last
          exact last
      · rw [List.dropWhile_cons_of_neg (by simp)]
  rw [← val, bits_of _ last]

/-! Two numerals in lockstep. -/

section
variable {S : Type} (f : S → Bool → Bool → S × Bool)

/-- Final control value and output word of a lockstep scan. -/
def zipW : S → List Bool → List Bool → S × List Bool
  | c, [], [] => (c, [])
  | c, a :: as, [] => let q := zipW (f c a false).1 as []; (q.1, (f c a false).2 :: q.2)
  | c, [], b :: bs => let q := zipW (f c false b).1 [] bs; (q.1, (f c false b).2 :: q.2)
  | c, a :: as, b :: bs => let q := zipW (f c a b).1 as bs; (q.1, (f c a b).2 :: q.2)

theorem zipW_length (c : S) (as bs : List Bool) : (zipW f c as bs).2.length = max as.length bs.length := by
  fun_induction zipW f c as bs with
  | case1 => rfl
  | case2 _ _ _ q ih => simp only [q, List.length_cons, ih]; simp
  | case3 _ _ _ q ih => simp only [q, List.length_cons, ih]; simp
  | case4 _ _ _ _ _ q ih => simp only [q, List.length_cons, ih]; omega
end

/-- Stacks: user registers and three work stacks. -/
abbrev Work (G : Type) := G ⊕ Fin 3

section
variable {G S : Type} [DecidableEq G] [Finite S]

def feed (k : Work G) (ended : Bool) : Prog (Work G) Cell (Option Bool) :=
  if ended then ret none else (pop k).bind fun
    | some (some b) => ret (some b)
    | _ => ret none

def note (t : Work G) : Option Bool → Prog (Work G) Cell Unit
  | none => ret ()
  | some b => push t (some b)

/-- Consume the top numerals of a and b, saving them reversed on work
stacks 0 and 1 and the output word reversed on work stack 2. -/
def zip (f : S → Bool → Bool → S × Bool) (a b : G) (c : S) : Prog (Work G) Cell S :=
  loop (S := S × Bool × Bool) (fun (c, ea, eb) =>
    (feed (.inl a) ea).bind fun x => (feed (.inl b) eb).bind fun y =>
      if x = none ∧ y = none then ret (.inr c) else
        note (.inr 0) x ;; note (.inr 1) y ;;
        push (.inr 2) (some (f c (x.getD false) (y.getD false)).2) ;;
        ret (.inl ((f c (x.getD false) (y.getD false)).1, x.isNone, y.isNone))) (c, false, false)

/-- Remaining input under a flag saying that the delimiter was read. -/
def pend (e : Bool) (f : List Bool) (l : List Cell) : List Cell :=
  if e then l else f.map some ++ none :: l

theorem feed_nil {k : Work G} (e : Bool) (l : List Cell) (s : Stacks (Work G) Cell) (h : s k = pend e [] l) :
    Runs (feed k e) s none (Function.update s k l) 1 := by
  cases e with
  | true =>
    refine (Runs.ret _ _).to rfl ?_ (by omega)
    rw [show l = s k from h.symm]; simp
  | false => exact Runs.to (Runs.bind (Runs.some (a := none) (l := l) h) (Runs.ret _ _)) rfl rfl (Nat.le_refl 1)

theorem feed_cons {k : Work G} (x : Bool) (f : List Bool) (l : List Cell) (s : Stacks (Work G) Cell)
    (h : s k = pend false (x :: f) l) :
    Runs (feed k false) s (some x) (Function.update s k (pend false f l)) 1 :=
  Runs.to (p := feed k false) (Runs.bind (Runs.some (a := some x) (l := pend false f l) h) (Runs.ret _ _)) rfl rfl
    (Nat.le_refl 1)

/-- The state after a scan: a and b replaced, three work stacks set. -/
def lay (s : Stacks (Work G) Cell) (a b : G) (la lb x y z : List Cell) : Stacks (Work G) Cell
  | .inl k => if k = a then la else if k = b then lb else s (.inl k)
  | .inr 0 => x
  | .inr 1 => y
  | .inr 2 => z

section
variable (s : Stacks (Work G) Cell) (a b : G) (la lb x y z u : List Cell)
@[simp] theorem lay_a : lay s a b la lb x y z (.inl a) = la := by simp [lay]
@[simp] theorem lay_b (h : a ≠ b) : lay s a b la lb x y z (.inl b) = lb := by simp [lay, h.symm]
@[simp] theorem lay_0 : lay s a b la lb x y z (.inr 0) = x := rfl
@[simp] theorem lay_1 : lay s a b la lb x y z (.inr 1) = y := rfl
@[simp] theorem lay_2 : lay s a b la lb x y z (.inr 2) = z := rfl
@[simp] theorem set_a : Function.update (lay s a b la lb x y z) (.inl a) u = lay s a b u lb x y z := by
  funext k; rcases k with k | i
  · by_cases h : k = a <;> simp [Function.update_apply, lay, h]
  · fin_cases i <;> rfl
@[simp] theorem set_b (h : a ≠ b) :
    Function.update (lay s a b la lb x y z) (.inl b) u = lay s a b la u x y z := by
  funext k; rcases k with k | i
  · by_cases h1 : k = b
    · subst h1; simp [lay, h.symm]
    · simp [lay, h1]
  · fin_cases i <;> rfl
@[simp] theorem set_0 : Function.update (lay s a b la lb x y z) (.inr 0) u = lay s a b la lb u y z := by
  funext k; rcases k with k | i
  · rfl
  · fin_cases i <;> rfl
@[simp] theorem set_1 : Function.update (lay s a b la lb x y z) (.inr 1) u = lay s a b la lb x u z := by
  funext k; rcases k with k | i
  · rfl
  · fin_cases i <;> rfl
@[simp] theorem set_2 : Function.update (lay s a b la lb x y z) (.inr 2) u = lay s a b la lb x y u := by
  funext k; rcases k with k | i
  · rfl
  · fin_cases i <;> rfl
end

omit [Finite S] in
private theorem flags (e : Bool) (x : Bool) (f : List Bool) (he : e = true → x :: f = []) : e = false := by
  cases e
  · rfl
  · cases he rfl

theorem zip_runs (f : S → Bool → Bool → S × Bool) {a b : G} (h : a ≠ b) (c : S) (as bs : List Bool)
    (s : Stacks (Work G) Cell) (la lb x y z : List Cell) :
    Runs (zip f a b c) (lay s a b (pend false as la) (pend false bs lb) x y z) (zipW f c as bs).1
      (lay s a b la lb ((as.map some).reverse ++ x) ((bs.map some).reverse ++ y)
        (((zipW f c as bs).2.map some).reverse ++ z)) (6*max as.length bs.length + 3) := by
  suffices H : ∀ ea eb, (ea = true → as = []) → (eb = true → bs = []) → ∀ x y z,
      Runs (loop (S := S × Bool × Bool) (fun (c, ea, eb) =>
        (feed (.inl a) ea).bind fun x => (feed (.inl b) eb).bind fun y =>
          if x = none ∧ y = none then ret (.inr c) else
            note (.inr 0) x ;; note (.inr 1) y ;;
            push (.inr 2) (some (f c (x.getD false) (y.getD false)).2) ;;
            ret (.inl ((f c (x.getD false) (y.getD false)).1, x.isNone, y.isNone))) (c, ea, eb))
        (lay s a b (pend ea as la) (pend eb bs lb) x y z) (zipW f c as bs).1
        (lay s a b la lb ((as.map some).reverse ++ x) ((bs.map some).reverse ++ y)
          (((zipW f c as bs).2.map some).reverse ++ z)) (6*max as.length bs.length + 3) from
    H false false nofun nofun x y z
  fun_induction zipW f c as bs with
  | case1 c =>
    intro ea eb _ _ x y z
    have r1 := feed_nil (k := .inl a) ea la (lay s a b (pend ea [] la) (pend eb [] lb) x y z) (by simp)
    rw [set_a] at r1
    have r2 := feed_nil (k := .inl b) eb lb (lay s a b la (pend eb [] lb) x y z) (by simp [h])
    rw [set_b _ _ _ _ _ _ _ _ _ h] at r2
    refine Runs.to (Runs.last (Runs.bind r1 (Runs.bind (u := 0) r2 ?_))) rfl rfl ?_
    · exact Runs.ret _ _
    · simp
  | case2 c u as q ih =>
    intro ea eb ha _ x y z
    obtain rfl := flags _ _ _ ha
    have r1 := feed_cons (k := .inl a) u as la (lay s a b (pend false (u :: as) la) (pend eb [] lb) x y z) (by simp)
    rw [set_a] at r1
    have r2 := feed_nil (k := .inl b) eb lb (lay s a b (pend false as la) (pend eb [] lb) x y z) (by simp [h])
    rw [set_b _ _ _ _ _ _ _ _ _ h] at r2
    have r3 := (Runs.push (.inr 0) (some u) (lay s a b (pend false as la) lb x y z)).andThen
      ((Runs.ret () _).andThen ((Runs.push (.inr 2) (some (f c u false).2) _).andThen
        (Runs.ret (R := (S × Bool × Bool) ⊕ S) (.inl ((f c u false).1, false, true)) _)))
    refine Runs.to (Runs.next (Runs.bind r1 (Runs.bind (u := 3) r2 (by simpa [note] using r3.mono (u := 3) (by omega))))
      (ih false true nofun (fun _ => rfl) (some u :: x) y (some (f c u false).2 :: z))) rfl ?_ ?_
    · simp [q]
    · simp; omega
  | case3 c u bs q ih =>
    intro ea eb _ hb x y z
    obtain rfl := flags _ _ _ hb
    have r1 := feed_nil (k := .inl a) ea la (lay s a b (pend ea [] la) (pend false (u :: bs) lb) x y z) (by simp)
    rw [set_a] at r1
    have r2 := feed_cons (k := .inl b) u bs lb (lay s a b la (pend false (u :: bs) lb) x y z) (by simp [h])
    rw [set_b _ _ _ _ _ _ _ _ _ h] at r2
    have r3 := (Runs.ret () (lay s a b la (pend false bs lb) x y z)).andThen
      ((Runs.push (.inr 1) (some u) _).andThen ((Runs.push (.inr 2) (some (f c false u).2) _).andThen
        (Runs.ret (R := (S × Bool × Bool) ⊕ S) (.inl ((f c false u).1, true, false)) _)))
    refine Runs.to (Runs.next (Runs.bind r1 (Runs.bind (u := 3) r2 (by simpa [note] using r3.mono (u := 3) (by omega))))
      (ih true false (fun _ => rfl) nofun x (some u :: y) (some (f c false u).2 :: z))) rfl ?_ ?_
    · simp [q]
    · simp; omega
  | case4 c u as v bs q ih =>
    intro ea eb ha hb x y z
    obtain rfl := flags _ _ _ ha
    obtain rfl := flags _ _ _ hb
    have r1 := feed_cons (k := .inl a) u as la (lay s a b (pend false (u :: as) la) (pend false (v :: bs) lb) x y z) (by simp)
    rw [set_a] at r1
    have r2 := feed_cons (k := .inl b) v bs lb (lay s a b (pend false as la) (pend false (v :: bs) lb) x y z) (by simp [h])
    rw [set_b _ _ _ _ _ _ _ _ _ h] at r2
    have r3 := (Runs.push (.inr 0) (some u) (lay s a b (pend false as la) (pend false bs lb) x y z)).andThen
      ((Runs.push (.inr 1) (some v) _).andThen ((Runs.push (.inr 2) (some (f c u v).2) _).andThen
        (Runs.ret (R := (S × Bool × Bool) ⊕ S) (.inl ((f c u v).1, false, false)) _)))
    refine Runs.to (Runs.next (Runs.bind r1 (Runs.bind (u := 3) r2 (by simpa [note] using r3.mono (u := 3) (by omega))))
      (ih false false nofun nofun (some u :: x) (some v :: y) (some (f c u v).2 :: z))) rfl ?_ ?_
    · simp [q]
    · simp; omega

end
end MRCN.Machines
