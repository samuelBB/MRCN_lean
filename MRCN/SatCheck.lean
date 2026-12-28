/-! # Finite checks for the clause gadget

The gadget has 64 slots and 84 inner edges for each choice of three signs.
Edges are stored as numbers, so that one linear scan with a bit mask replaces
the comparison of all pairs. -/
set_option autoImplicit false
set_option Elab.async false
namespace MRCN.Split.Sat

/-- Three signs as a function. -/
def sg (a b c : Bool) : Fin 3 → Bool
  | 0 => a
  | 1 => b
  | 2 => c

def bit (s : Bool) : Nat := if s then 1 else 0

/-- Edges inside one clause. The first 72 lie in no triangle and the last 12
form four triangles. The sign of a literal is true when it is negated. -/
def pairs (s : Fin 3 → Bool) : List (Nat × Nat) :=
  ((List.range 2).flatMap fun c =>
    ((List.finRange 3).flatMap fun l =>
      [(32*c+4*l.val, 32*c+4*l.val+1), (32*c+4*l.val+1, 32*c+4*l.val+2), (32*c+4*l.val+2, 32*c+4*l.val+3),
       (32*c+4*l.val+12, 32*c+4*l.val+13), (32*c+4*l.val+13, 32*c+4*l.val+14), (32*c+4*l.val+14, 32*c+4*l.val+15),
       (32*c+l.val+24, 32*c+4*l.val+bit (s l))]) ++
    [(32*c+27, 32*c+28), (32*c+29, 32*c+30), (32*c+30, 32*c+31),
     (32*c+30, 32*c+12), (32*c+31, 32*c+17), (32*c+31, 32*c+21)]) ++
  ((List.finRange 3).flatMap fun l =>
    [(4*l.val+(1-bit (s l)), 4*l.val+(1-bit (s l))+32), (4*l.val+2, 4*l.val+34), (4*l.val+3, 4*l.val+35),
     (4*l.val+14, 4*l.val+46), (4*l.val+15, 4*l.val+47),
     (4*l.val+12+(1-min 1 l.val), 4*l.val+44+(1-min 1 l.val))]) ++
  (List.range 2).flatMap fun c =>
    [(32*c+24, 32*c+25), (32*c+25, 32*c+27), (32*c+27, 32*c+24),
     (32*c+28, 32*c+26), (32*c+26, 32*c+29), (32*c+29, 32*c+28)]

/-- Start of a line, for the two lines of the two copies. -/
def shift : Fin 4 → Nat
  | 0 => 0
  | 1 => 12
  | 2 => 32
  | 3 => 44
def outN (l : Fin 3) (k : Fin 4) : Nat := shift k + 4*l.val + 3
def intoN (l : Fin 3) (k : Fin 4) : Nat := shift k + 4*l.val

/-! ## A linear test for repetitions -/

def scan : List Nat → Nat → Bool
  | [], _ => true
  | x :: xs, m => !(m.testBit x) && scan xs (m ||| 2^x)

theorem scan_spec (xs : List Nat) (m : Nat) (h : scan xs m = true) : xs.Nodup ∧ ∀ x ∈ xs, m.testBit x = false := by
  induction xs generalizing m with
  | nil => simp
  | cons x xs ih =>
    simp only [scan, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨nd, r⟩ := ih _ h.2
    have r' (y) (hy : y ∈ xs) : m.testBit y = false ∧ x ≠ y := by
      have := r y hy
      rw [Nat.testBit_or, Bool.or_eq_false_iff, Nat.testBit_two_pow] at this
      exact ⟨this.1, by simpa using this.2⟩
    refine ⟨List.nodup_cons.mpr ⟨fun hx => (r' x hx).2 rfl, nd⟩, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1
    · exact (r' y hy).1

def num (p : Nat × Nat) : Nat := 64*p.1 + p.2
def jumps : List (Nat × Nat) := (List.finRange 3).flatMap fun l => (List.finRange 4).flatMap fun k =>
  (List.finRange 3).flatMap fun h => (List.finRange 4).map fun i => (outN l k, intoN h i)
/-- Inner edges, possible jumps, and both reversed. -/
def codes (s : Fin 3 → Bool) : List Nat :=
  (pairs s ++ jumps).map num ++ (pairs s ++ jumps).map fun p => num p.swap

theorem codes_scan (a b c : Bool) : scan (codes (sg a b c)) 0 = true := by
  revert a b c; decide +kernel
theorem pairs_length (a b c : Bool) : (pairs (sg a b c)).length = 84 := by
  revert a b c; decide +kernel
theorem pairs_small (a b c : Bool) : ((pairs (sg a b c)).all fun p => p.1 < 64 && p.2 < 64) = true := by
  revert a b c; decide +kernel

/-! ## Degrees -/

def meets (t : Nat) (p : Nat × Nat) : Nat := bif p.1 == t || p.2 == t then 1 else 0
def jumpAt (t : Nat) : Bool :=
  (List.finRange 3).any fun l => (List.finRange 4).any fun k => outN l k == t || intoN l k == t

theorem degrees (a b c : Bool) : ((List.range 64).all fun t =>
    3 ≤ ((pairs (sg a b c)).map (meets t)).sum + bif jumpAt t then 1 else 0) = true := by
  revert a b c; decide +kernel

/-! ## Colors -/

/-- Colors of one clause for the values x of its variables. -/
def color (x s : Fin 3 → Bool) (t : Nat) : Bool :=
  let r := t % 32
  let a := fun l : Fin 3 => x l == s l
  let z := if a 0 = a 1 then !(a 0) else true
  let base : Bool :=
    if r < 4 then x 0 ^^ decide (r % 2 = 1)
    else if r < 8 then x 1 ^^ decide (r % 2 = 1)
    else if r < 12 then x 2 ^^ decide (r % 2 = 1)
    else if r < 24 then !decide (r % 2 = 1)
    else if r = 24 then a 0 else if r = 25 then a 1 else if r = 26 then a 2
    else if r = 27 then z else if r = 28 then !z else if r = 29 then true else decide (r = 31)
  base ^^ decide (32 ≤ t)

theorem color_pairs (x y z a b c : Bool) : (((pairs (sg a b c)).take 72).all fun p =>
    color (sg x y z) (sg a b c) p.1 != color (sg x y z) (sg a b c) p.2) = true := by
  revert x y z a b c; decide +kernel

/-- Corners of the four triangles. -/
def corner (k : Fin 4) (i : Fin 3) : Nat :=
  (([[24, 25, 27], [28, 26, 29], [56, 57, 59], [60, 58, 61]].getD k.val []).getD i.val 0)

theorem color_corner (x y z a b c : Bool) (h : x ≠ a ∨ y ≠ b ∨ z ≠ c) : ∀ k,
    ¬(color (sg x y z) (sg a b c) (corner k 0) = color (sg x y z) (sg a b c) (corner k 1) ∧
      color (sg x y z) (sg a b c) (corner k 1) = color (sg x y z) (sg a b c) (corner k 2)) := by
  revert x y z a b c; decide +kernel

theorem corners (a b c : Bool) : ∀ (k : Fin 4) (i : Fin 3),
    (pairs (sg a b c)).getD (72 + (3*k.val + i.val)) (0, 0) = (corner k i, corner k (i+1)) := by
  revert a b c; decide +kernel

/-! ## Places of single edges -/

theorem line_places (a b c : Bool) : ∀ (l : Fin 3) (k : Fin 4),
    let e := 27*(k.val/2) + 7*l.val + 3*(k.val%2)
    (pairs (sg a b c)).getD e (0, 0) = (intoN l k, intoN l k + 1) ∧
    (pairs (sg a b c)).getD (e+1) (0, 0) = (intoN l k + 1, intoN l k + 2) ∧
    (pairs (sg a b c)).getD (e+2) (0, 0) = (intoN l k + 2, outN l k) := by
  revert a b c; decide +kernel

theorem literal_places (a b c : Bool) : ∀ l : Fin 3,
    (pairs (sg a b c)).getD (7*l.val+6) (0, 0) = (24 + l.val, 4*l.val + bit ((sg a b c) l)) := by
  revert a b c; decide +kernel

theorem fixed_places (a b c : Bool) : ∀ i : Fin 6,
    (pairs (sg a b c)).getD (21+i.val) (0, 0) = [(27, 28), (29, 30), (30, 31), (30, 12), (31, 17), (31, 21)].getD i.val (0, 0) := by
  revert a b c; decide +kernel

end MRCN.Split.Sat
