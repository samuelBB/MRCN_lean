import MRCN.StackWord

/-! Stacks of natural numbers. A register holds a list of naturals, each
in canonical binary closed by a delimiter; three work stacks are empty
between operations and are not part of the register state. `Does w p v r
v' n` says that p turns registers v into v' with result r in at most n
operations of 40(w+1) transitions each. Every operation below costs one
unit when the numbers it reads are below 2^w. -/
set_option autoImplicit false
namespace MRCN.Machines
open Prog Incidence.Wiring
open Incidence.Wiring.Header (inc inc_bits)

abbrev Regs (G : Type) := G → List ℕ

/-- Low bit on top, then a delimiter, for each number in order. -/
def row : List ℕ → List Cell
  | [] => []
  | x :: xs => x.bits.map some ++ none :: row xs

def enc {G : Type} (v : Regs G) : Stacks (Work G) Cell
  | .inl k => row (v k)
  | .inr _ => []

section
variable {G R S : Type} [DecidableEq G]

omit [DecidableEq G] in
@[simp] theorem enc_l (v : Regs G) (k : G) : enc v (.inl k) = row (v k) := rfl
omit [DecidableEq G] in
@[simp] theorem enc_r (v : Regs G) (i : Fin 3) : enc v (.inr i) = [] := rfl

theorem enc_set (v : Regs G) (k : G) (l : List ℕ) :
    Function.update (enc v) (.inl k) (row l) = enc (Function.update v k l) := by
  funext i
  rcases i with i | i
  · by_cases h : i = k
    · subst h; simp
    · simp [h]
  · rfl

theorem bits_pos {x : ℕ} (h : x ≠ 0) : x.bits = decide (x % 2 = 1) :: (x/2).bits := by
  have e : x = Nat.bit (decide (x % 2 = 1)) (x/2) := by
    rw [Nat.bit_val]
    rcases Nat.mod_two_eq_zero_or_one x with p | p <;> simp [p] <;> omega
  conv_lhs => rw [e]
  refine Nat.bits_append_bit _ _ ?_
  intro z
  have : x = 1 := by omega
  simp [this]

theorem bits_le {x w : ℕ} (h : x < 2^w) : x.bits.length ≤ w := by
  induction w generalizing x with
  | zero => obtain rfl : x = 0 := by simpa using h
            simp
  | succ w ih =>
    by_cases z : x = 0
    · subst z; simp
    · rw [bits_pos z, List.length_cons]
      have := ih (x := x/2) (by rw [pow_succ] at h; omega)
      omega

/-- Transitions allowed for one operation. -/
def unit (w : ℕ) : ℕ := 40*(w+1)

structure Does (w : ℕ) (p : Prog (Work G) Cell R) (v : Regs G) (r : R) (v' : Regs G) (n : ℕ) : Prop where
  run : Runs p (enc v) r (enc v') (n * unit w)

variable {w : ℕ} {v v' v'' : Regs G} {n m : ℕ}

theorem Does.to {p : Prog (Work G) Cell R} {r r' : R} (h : Does w p v r v' n)
    (er : r = r') (ev : v' = v'') (e : n ≤ m) : Does w p v r' v'' m :=
  ⟨h.run.to er (by rw [ev]) (Nat.mul_le_mul_right _ e)⟩

theorem Does.ret (r : R) (v : Regs G) : Does w (ret r) v r v 0 := ⟨(Runs.ret _ _).mono (Nat.zero_le _)⟩

theorem Does.bind [Finite S] {p : Prog (Work G) Cell S} {q : S → Prog (Work G) Cell R} {x : S} {r : R}
    (h : Does w p v x v' n) (g : Does w (q x) v' r v'' m) : Does w (p.bind q) v r v'' (n+m) :=
  ⟨(h.run.bind g.run).mono (by rw [Nat.add_mul])⟩

theorem Does.andThen {p : Prog (Work G) Cell Unit} {q : Prog (Work G) Cell R} {r : R}
    (h : Does w p v () v' n) (g : Does w q v' r v'' m) : Does w (p ;; q) v r v'' (n+m) := h.bind g

theorem one_unit (w : ℕ) : 1 ≤ unit w := by unfold unit; omega

theorem Does.next [Finite S] {body : S → Prog (Work G) Cell (S ⊕ R)} {x y : S} {r : R}
    (h : Does w (body x) v (.inl y) v' n) (g : Does w (loop body y) v' r v'' m) :
    Does w (loop body x) v r v'' (n+1+m) :=
  ⟨(h.run.next g.run).mono (by have := one_unit w; rw [Nat.add_mul, Nat.add_mul]; omega)⟩

theorem Does.last [Finite S] {body : S → Prog (Work G) Cell (S ⊕ R)} {x : S} {r : R}
    (h : Does w (body x) v (.inr r) v' n) : Does w (loop body x) v r v' (n+1) :=
  ⟨h.run.last.mono (by have := one_unit w; rw [Nat.add_mul]; omega)⟩

/-- A run that costs at most one unit. -/
theorem Does.of {p : Prog (Work G) Cell R} {r : R} {t : ℕ} {s' : Stacks (Work G) Cell}
    (h : Runs p (enc v) r s' t) (es : s' = enc v') (e : t ≤ 40*(w+1)) : Does w p v r v' 1 :=
  ⟨h.to rfl es (by unfold unit; omega)⟩

/-! Single operations. -/

/-- Close a reversed numeral on a work stack as a new top of k. -/
def write (t : Fin 3) (k : G) : Prog (Work G) Cell Unit := push (.inl k) none ;; pour (.inr t) (.inl k)

theorem write_runs (t : Fin 3) (k : G) (f : List Bool) (s : Stacks (Work G) Cell)
    (e : s (.inr t) = (f.map some).reverse) :
    Runs (write t k) s () (Function.update (Function.update s (.inr t) []) (.inl k)
      (f.map some ++ none :: s (.inl k))) (3*f.length + 3) := by
  refine Runs.to (Runs.andThen (Runs.push _ _ _) (pour_runs (by simp) _ _ (by simpa using e))) rfl ?_
    (by simp; omega)
  stk

/-- Move the top number of a onto b. -/
def mv (a b : G) : Prog (Work G) Cell Unit := scoop (.inl a) (.inr 0) ;; write 0 b

theorem mv_does {a b : G} (h : a ≠ b) {x : ℕ} {l : List ℕ} (e : v a = x :: l) (hx : x < 2^w) :
    Does w (mv a b) v () (Function.update (Function.update v a l) b (x :: v b)) 1 := by
  have r := scoop_runs (a := .inl a) (t := (.inr 0 : Work G)) (by simp) x.bits (row l) (enc v) (by simp [e, row])
  have q := write_runs 0 b x.bits _ (by simp) |> Runs.andThen r
  have := bits_le hx
  refine Does.of q ?_ (by omega)
  rw [← enc_set, ← enc_set]
  funext k; rcases k with k | i
  · by_cases h1 : k = b
    · subst h1; simp [h.symm, row]
    · simp [h1, Function.update_apply]
  · simp [Function.update_apply]

/-- Pour onto two stacks at once. -/
def spread (t a b : Work G) : Prog (Work G) Cell Unit :=
  loop (S := Unit) (fun _ => (pop t).bind fun
    | none => ret (.inr ())
    | some x => push a x ;; push b x ;; ret (.inl ())) ()

theorem spread_runs {t a b : Work G} (h1 : t ≠ a) (h2 : t ≠ b) (h3 : a ≠ b) (l : List Cell)
    (s : Stacks (Work G) Cell) (e : s t = l) :
    Runs (spread t a b) s () (Function.update (Function.update (Function.update s t []) a (l.reverse ++ s a)) b
      (l.reverse ++ s b)) (4*l.length + 2) := by
  induction l generalizing s with
  | nil =>
    refine Runs.to (Runs.last (Runs.bind (Runs.none e) (Runs.ret _ _))) rfl ?_ (by simp)
    stk
  | cons x l ih =>
    refine Runs.to (Runs.next (Runs.bind (Runs.some e) (Runs.andThen (Runs.push _ _ _)
      (Runs.andThen (Runs.push _ _ _) (Runs.ret _ _)))) (ih _ (by simp [h1, h2]))) rfl ?_
      (by simp only [List.length_cons]; omega)
    stk

/-- Copy the top number of a onto b. -/
def dup (a b : G) : Prog (Work G) Cell Unit :=
  scoop (.inl a) (.inr 0) ;; push (.inl a) none ;; push (.inl b) none ;; spread (.inr 0) (.inl a) (.inl b)

theorem dup_does {a b : G} (h : a ≠ b) {x : ℕ} {l : List ℕ} (e : v a = x :: l) (hx : x < 2^w) :
    Does w (dup a b) v () (Function.update v b (x :: v b)) 1 := by
  have r := scoop_runs (a := .inl a) (t := (.inr 0 : Work G)) (by simp) x.bits (row l) (enc v) (by simp [e, row])
  have q := r.andThen ((Runs.push (.inl a) none _).andThen ((Runs.push (.inl b) none _).andThen
    (spread_runs (t := .inr 0) (a := .inl a) (b := .inl b) (by simp) (by simp) (by simpa using h)
      (x.bits.map some).reverse _ (by simp))))
  have := bits_le hx
  refine Does.of q ?_ (by simp; omega)
  rw [← enc_set]
  funext k; rcases k with k | i
  · by_cases h1 : k = b
    · subst h1; simp [h.symm, row]
    · by_cases h2 : k = a
      · subst h2; simp [h, e, row]
      · simp [h1, h2]
  · rcases eq_or_ne i 0 with rfl | h1 <;> simp [*]

/-- Discard the top number of a. -/
def drop (a : G) : Prog (Work G) Cell Unit := scoop (.inl a) (.inr 0) ;; wipe (.inr 0)

theorem drop_does {a : G} {x : ℕ} {l : List ℕ} (e : v a = x :: l) (hx : x < 2^w) :
    Does w (drop a) v () (Function.update v a l) 1 := by
  have r := scoop_runs (a := .inl a) (t := (.inr 0 : Work G)) (by simp) x.bits (row l) (enc v) (by simp [e, row])
  have q := r.andThen (wipe_runs (a := .inr 0) (x.bits.map some).reverse _ (by simp))
  have := bits_le hx
  refine Does.of q ?_ (by simp; omega)
  rw [← enc_set]
  funext k; rcases k with k | i
  · simp [Function.update_apply]
  · rcases eq_or_ne i 0 with rfl | h1 <;> simp [*]

/-- Is there a number on a? -/
def more (a : G) : Prog (Work G) Cell Bool :=
  (pop (.inl a)).bind fun
    | none => ret false
    | some c => push (.inl a) c ;; ret true

theorem row_cons (x : ℕ) (l : List ℕ) : ∃ c r, row (x :: l) = c :: r := by
  rcases h : x.bits with _ | ⟨b, f⟩
  · exact ⟨none, row l, by simp [row, h]⟩
  · exact ⟨some b, f.map some ++ none :: row l, by simp [row, h]⟩

theorem more_does (a : G) (v : Regs G) : Does w (more a) v (!(v a).isEmpty) v 1 := by
  cases e : v a with
  | nil => exact Does.of (Runs.bind (Runs.none (by simp [e, row])) (Runs.ret _ _)) rfl (by omega)
  | cons x l =>
    obtain ⟨c, r, h⟩ := row_cons x l
    refine Does.of (Runs.bind (Runs.some (a := c) (l := r) (by simp [e, h]))
      (Runs.andThen (Runs.push _ _ _) (Runs.ret _ _))) ?_ (by omega)
    rw [Function.update_idem, Function.update_self, ← h, ← e]
    exact Function.update_eq_self _ _

/-- Push the number zero. -/
def zero (a : G) : Prog (Work G) Cell Unit := push (.inl a) none

theorem zero_does (a : G) (v : Regs G) : Does w (zero a) v () (Function.update v a (0 :: v a)) 1 := by
  refine Does.of (Runs.push _ _ _) ?_ (by omega)
  rw [← enc_set]; simp [row]

/-- Halve the top number of a and return the bit removed. -/
def half (a : G) : Prog (Work G) Cell Bool :=
  (pop (.inl a)).bind fun
    | some (some b) => ret b
    | _ => push (.inl a) none ;; ret false

theorem half_does {a : G} {x : ℕ} {l : List ℕ} (e : v a = x :: l) :
    Does w (half a) v (decide (x % 2 = 1)) (Function.update v a (x/2 :: l)) 1 := by
  by_cases h : x = 0
  · subst h
    refine Does.of (Runs.bind (Runs.some (a := none) (l := row l) (by simp [e, row]))
      (Runs.andThen (Runs.push _ _ _) (Runs.ret _ _))) ?_ (by omega)
    rw [← enc_set]; simp [row]
  · have b := bits_pos h
    refine Does.of (Runs.bind (Runs.some (a := some (decide (x % 2 = 1))) (l := row (x/2 :: l))
      (by simp [e, row, b])) (Runs.ret _ _)) ?_ (by omega)
    rw [← enc_set]

/-- Double the top number of a. -/
def dbl (a : G) : Prog (Work G) Cell Unit :=
  (pop (.inl a)).bind fun
    | some (some b) => push (.inl a) (some b) ;; push (.inl a) (some false)
    | _ => push (.inl a) none

theorem dbl_does {a : G} {x : ℕ} {l : List ℕ} (e : v a = x :: l) :
    Does w (dbl a) v () (Function.update v a ((2*x) :: l)) 1 := by
  by_cases h : x = 0
  · subst h
    refine Does.of (Runs.bind (Runs.some (a := none) (l := row l) (by simp [e, row]))
      (Runs.push _ _ _)) ?_ (by omega)
    rw [← enc_set]; simp [row]
  · have b := bits_pos h
    refine Does.of (Runs.bind (Runs.some (a := some (decide (x % 2 = 1))) (l := row (x/2 :: l))
      (by simp [e, row, b])) (Runs.andThen (Runs.push _ _ _) (Runs.push _ _ _))) ?_ (by omega)
    rw [← enc_set]
    simp [row, Nat.bit0_bits x h, b]

/-- Is the top number of a zero? -/
def isZero (a : G) : Prog (Work G) Cell Bool :=
  (pop (.inl a)).bind fun
    | some (some b) => push (.inl a) (some b) ;; ret false
    | _ => push (.inl a) none ;; ret true

theorem isZero_does {a : G} {x : ℕ} {l : List ℕ} (e : v a = x :: l) :
    Does w (isZero a) v (decide (x = 0)) v 1 := by
  by_cases h : x = 0
  · subst h
    refine Does.of (Runs.bind (Runs.some (a := none) (l := row l) (by simp [e, row]))
      (Runs.andThen (Runs.push _ _ _) (Runs.ret _ _))) ?_ (by omega)
    rw [Function.update_idem, Function.update_self]
    conv_rhs => rw [← Function.update_eq_self (.inl a) (enc v)]
    simp [e, row]
  · have b := bits_pos h
    rw [decide_eq_false h]
    refine Does.of (Runs.bind (Runs.some (a := some (decide (x % 2 = 1))) (l := row (x/2 :: l))
      (by simp [e, row, b])) (Runs.andThen (Runs.push _ _ _) (Runs.ret _ _))) ?_ (by omega)
    rw [Function.update_idem, Function.update_self]
    conv_rhs => rw [← Function.update_eq_self (.inl a) (enc v)]
    simp [e, row, b]

/-! Increment. -/

def carry (a t : Work G) : Prog (Work G) Cell Unit :=
  loop (S := Unit) (fun _ => (pop a).bind fun
    | some (some true) => push t (some false) ;; ret (.inl ())
    | some (some false) => push a (some true) ;; ret (.inr ())
    | _ => push a none ;; push a (some true) ;; ret (.inr ())) ()

theorem carry_runs {a t : Work G} (h : a ≠ t) (f : List Bool) (l : List Cell) (s : Stacks (Work G) Cell)
    (e : s a = f.map some ++ none :: l) :
    ∃ x y, Runs (carry a t) s () (Function.update (Function.update s a x) t y) (3*f.length + 4) ∧
      y.reverse ++ x = (s t).reverse ++ ((inc f).1.map some ++ none :: l) ∧ y.length ≤ (s t).length + f.length := by
  induction f generalizing s with
  | nil =>
    refine ⟨some true :: none :: l, s t, Runs.to (Runs.last (Runs.bind (Runs.some e)
      (Runs.andThen (Runs.push _ _ _) (Runs.andThen (Runs.push _ _ _) (Runs.ret _ _))))) rfl ?_ (by simp), ?_, by simp⟩
    · stk
    · simp [inc]
  | cons b f ih =>
    cases b with
    | false =>
      refine ⟨some true :: (f.map some ++ none :: l), s t, Runs.to (Runs.last (Runs.bind (Runs.some e)
        (Runs.andThen (Runs.push _ _ _) (Runs.ret _ _)))) rfl ?_ (by simp only [List.length_cons]; omega), ?_, by simp⟩
      · stk
      · simp [inc]
    | true =>
      obtain ⟨x, y, r, p, q⟩ := ih (Function.update (Function.update s a (f.map some ++ none :: l)) t
        (some false :: Function.update s a (f.map some ++ none :: l) t)) (by simp [h])
      refine ⟨x, y, Runs.to (Runs.next (Runs.bind (Runs.some e) (Runs.andThen (Runs.push _ _ _) (Runs.ret _ _)))
        r) rfl ?_ (by simp only [List.length_cons]; omega), ?_, ?_⟩
      · stk
      · simpa [inc, h.symm] using p
      · simp [h.symm] at q ⊢; omega

/-- Add one to the top number of a. -/
def incr (a : G) : Prog (Work G) Cell Unit := carry (.inl a) (.inr 0) ;; pour (.inr 0) (.inl a)

theorem incr_does {a : G} {x : ℕ} {l : List ℕ} (e : v a = x :: l) (hx : x < 2^w) :
    Does w (incr a) v () (Function.update v a ((x+1) :: l)) 1 := by
  obtain ⟨y, z, r, p, q⟩ := carry_runs (a := .inl a) (t := (.inr 0 : Work G)) (by simp) x.bits (row l) (enc v)
    (by simp [e, row])
  have g := r.andThen (pour_runs (a := .inr 0) (b := .inl a) (by simp) z _ (by simp))
  have := bits_le hx
  refine Does.of g ?_ (by simp at q; omega)
  rw [← enc_set]
  rw [enc_r, List.reverse_nil, List.nil_append, inc_bits] at p
  funext k; rcases k with k | i
  · by_cases h1 : k = a
    · subst h1; simp [row, p]
    · simp [h1]
  · rcases eq_or_ne i 0 with rfl | h1 <;> simp [*]

/-! Two operands. -/

section
variable [Finite S]

/-- Scan the top numerals of a and b, put both back, and leave the output
word and a last digit on work stack 2, high digit on top. -/
def scan (f : S → Bool → Bool → S × Bool) (g : S → Bool) (a b : G) (c : S) : Prog (Work G) Cell S :=
  (zip f a b c).bind fun q => write 0 a ;; write 1 b ;; push (.inr 2) (some (g q)) ;; ret q

theorem enc_lay (v : Regs G) {a b : G} (h : a ≠ b) (z : List Cell) :
    lay (enc v) a b (row (v a)) (row (v b)) [] [] z = Function.update (enc v) (.inr 2) z := by
  funext k; rcases k with k | i
  · by_cases h1 : k = a
    · subst h1; simp
    · by_cases h2 : k = b
      · subst h2; simp [h]
      · simp [lay, h1, h2]
  · fin_cases i <;> simp

theorem scan_runs (f : S → Bool → Bool → S × Bool) (g : S → Bool) {a b : G} (h : a ≠ b) (c : S)
    {x y : ℕ} {l k : List ℕ} (ea : v a = x :: l) (eb : v b = y :: k) (hx : x < 2^w) (hy : y < 2^w) :
    Runs (scan f g a b c) (enc v) (zipW f c x.bits y.bits).1 (Function.update (enc v) (.inr 2)
      (((g (zipW f c x.bits y.bits).1) :: (zipW f c x.bits y.bits).2.reverse).map some)) (12*w + 10) := by
  have s0 : enc v = lay (enc v) a b (pend false x.bits (row l)) (pend false y.bits (row k)) [] [] [] := by
    have := enc_lay v h []
    rw [ea, eb] at this
    rw [show pend false x.bits (row l) = row (x :: l) by simp [pend, row],
      show pend false y.bits (row k) = row (y :: k) by simp [pend, row], this]
    exact (Function.update_eq_self _ _).symm
  have r := zip_runs f h c x.bits y.bits (enc v) (row l) (row k) [] [] []
  rw [← s0] at r
  simp only [List.append_nil] at r
  have r1 := write_runs 0 a x.bits _ (lay_0 (enc v) a b (row l) (row k) _ ((y.bits.map some).reverse)
    (((zipW f c x.bits y.bits).2.map some).reverse))
  rw [set_0, set_a, lay_a] at r1
  have r2 := write_runs 1 b y.bits _ (lay_1 (enc v) a b (x.bits.map some ++ none :: row l) (row k) [] _
    (((zipW f c x.bits y.bits).2.map some).reverse))
  rw [set_1, set_b _ _ _ _ _ _ _ _ _ h, lay_b _ _ _ _ _ _ _ _ h] at r2
  have q := r.bind (q := fun q => write 0 a ;; write 1 b ;; push (.inr 2) (some (g q)) ;; ret q)
    (r1.andThen (r2.andThen ((Runs.push _ _ _).andThen (Runs.ret _ _))))
  have := bits_le hx
  have := bits_le hy
  refine q.to rfl ?_ (by omega)
  have el := enc_lay v h ((((g (zipW f c x.bits y.bits).1) :: (zipW f c x.bits y.bits).2.reverse).map some))
  rw [ea, eb] at el
  rw [← el]
  simp [row]
end

def cmpF (o : Ordering) (x y : Bool) : Ordering × Bool :=
  (if x = y then o else if y then .lt else .gt, false)

instance : Finite Ordering := Finite.of_injective
  (fun o : Ordering => match o with | .lt => (0 : Fin 3) | .eq => 1 | .gt => 2)
  (by intro a b h; cases a <;> cases b <;> simp_all)

theorem compare_bit (a b : ℕ) (x y : Bool) :
    compare (2*a + x.toNat) (2*b + y.toNat) = (compare a b).then (compare x.toNat y.toNat) := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [compare_lt_iff_lt.mpr h]
    exact compare_lt_iff_lt.mpr (by cases x <;> cases y <;> simp <;> omega)
  · cases x <;> cases y <;> simp
    · exact (compare_lt_iff_lt.mpr (by omega)).trans (compare_lt_iff_lt.mpr (by omega)).symm
    · exact (compare_gt_iff_gt.mpr (by omega)).trans (compare_gt_iff_gt.mpr (by omega)).symm
  · rw [compare_gt_iff_gt.mpr h]
    exact compare_gt_iff_gt.mpr (by cases x <;> cases y <;> simp <;> omega)

theorem cmpF_value (o : Ordering) (as bs : List Bool) :
    (zipW cmpF o as bs).1 = (compare (payloadNat as) (payloadNat bs)).then o := by
  have f (o : Ordering) (x y : Bool) : (cmpF o x y).1 = (compare x.toNat y.toNat).then o := by
    cases x <;> cases y <;> rfl
  have z : payloadNat [] = 2 * payloadNat [] + false.toNat := rfl
  fun_induction zipW cmpF o as bs with
  | case1 => simp
  | case2 o x as q ih =>
    conv_rhs => rw [z, pn_cons, compare_bit]
    show q.1 = _
    rw [ih, f, Ordering.then_assoc]
  | case3 o x as q ih =>
    conv_rhs => rw [z, pn_cons, compare_bit]
    show q.1 = _
    rw [ih, f, Ordering.then_assoc]
  | case4 o x as y bs q ih =>
    rw [pn_cons, pn_cons, compare_bit]
    show q.1 = _
    rw [ih, f, Ordering.then_assoc]

/-- Compare the top numbers of a and b. -/
def cmp (a b : G) : Prog (Work G) Cell Ordering :=
  (scan cmpF (fun _ => false) a b .eq).bind fun o => wipe (.inr 2) ;; ret o

theorem cmp_does {a b : G} (h : a ≠ b) {x y : ℕ} {l k : List ℕ} (ea : v a = x :: l) (eb : v b = y :: k)
    (hx : x < 2^w) (hy : y < 2^w) : Does w (cmp a b) v (compare x y) v 1 := by
  have r := scan_runs cmpF (fun _ => false) h .eq ea eb hx hy
  have q := r.bind (q := fun o => wipe (.inr 2) ;; ret o)
    ((wipe_runs _ _ (Function.update_self _ _ _)).andThen (Runs.ret _ _))
  have := bits_le hx
  have := bits_le hy
  have e : (zipW cmpF .eq x.bits y.bits).1 = compare x y := by
    rw [cmpF_value, payloadNat_bits, payloadNat_bits]; cases compare x y <;> rfl
  rw [e] at q
  refine Does.of q ?_ (by simp [zipW_length]; omega)
  rw [Function.update_idem]
  exact Function.update_eq_self (.inr 2) (enc v)

def addF (c x y : Bool) : Bool × Bool := ((x && y) || (c && (x || y)), (x ^^ y) ^^ c)

theorem addF_value (c : Bool) (as bs : List Bool) :
    payloadNat ((zipW addF c as bs).2 ++ [(zipW addF c as bs).1]) = payloadNat as + payloadNat bs + c.toNat := by
  fun_induction zipW addF c as bs with
  | case1 c => cases c <;> rfl
  | case2 c x as q ih =>
    simp only [q, List.cons_append, pn_cons, ih, show payloadNat [] = 0 from rfl]
    cases x <;> cases c <;> simp [addF]; omega
  | case3 c x as q ih =>
    simp only [q, List.cons_append, pn_cons, ih, show payloadNat [] = 0 from rfl]
    cases x <;> cases c <;> simp [addF]; omega
  | case4 c x as y bs q ih =>
    simp only [q, List.cons_append, pn_cons, ih]
    cases x <;> cases y <;> cases c <;> simp [addF] <;> omega

/-- Push the sum of the top numbers of a and b on c. -/
def plus (a b c : G) : Prog (Work G) Cell Unit :=
  (scan addF id a b false).bind fun _ => strip (.inr 2) ;; write 2 c

theorem plus_does {a b : G} (c : G) (h : a ≠ b) {x y : ℕ} {l k : List ℕ} (ea : v a = x :: l) (eb : v b = y :: k)
    (hx : x < 2^w) (hy : y < 2^w) :
    Does w (plus a b c) v () (Function.update v c ((x + y) :: v c)) 1 := by
  have r := scan_runs addF id h false ea eb hx hy
  have st := strip_runs (t := (.inr 2 : Work G)) _ _ (Function.update_self _ _ (enc v)
    |>.trans (rfl : (((zipW addF false x.bits y.bits).1 :: (zipW addF false x.bits y.bits).2.reverse).map some) = _))
  have hb := strip_bits ((zipW addF false x.bits y.bits).1 :: (zipW addF false x.bits y.bits).2.reverse)
  rw [List.reverse_cons, List.reverse_reverse, addF_value, payloadNat_bits, payloadNat_bits,
    Bool.toNat_false, Nat.add_zero] at hb
  have hr := congrArg List.reverse hb
  rw [List.reverse_reverse] at hr
  rw [hr] at st
  have q := r.bind (q := fun _ => strip (.inr 2) ;; write 2 c)
    (st.andThen (write_runs 2 c (x+y).bits _ (by simp)))
  have := bits_le hx
  have := bits_le hy
  have : (x+y).bits.length ≤ w+1 := bits_le (by rw [pow_succ]; omega)
  refine Does.of q ?_ (by simp [zipW_length]; omega)
  rw [← enc_set]
  funext k; rcases k with k | i
  · by_cases h1 : k = c
    · subst h1; simp [row]
    · simp [h1]
  · rcases eq_or_ne i 2 with rfl | h1 <;> simp [*]

end
end MRCN.Machines
