import MRCN.SatCheck

/-! # The clause gadget as numbers

The edge ends of one clause are given by a formula in the three sign bits.
The check runs in the kernel, in a module without Mathlib. -/
set_option autoImplicit false
namespace MRCN.Split.Sat

def tail12 : List (Fin 3 × Fin 4) := (List.finRange 3).flatMap fun l => (List.finRange 4).map fun k => (l, k)
theorem tail12_nodup : tail12.Nodup := by decide
theorem tail12_mem : ∀ l k, (l, k) ∈ tail12 := by decide

/-- The template with all literals positive, and with one literal negated. -/
def base : List Nat := (pairs (sg false false false)).flatMap fun e => [e.1, e.2]
def tip (l : Fin 3) : List Nat := (pairs (sg (l == 0) (l == 1) (l == 2))).flatMap fun e => [e.1, e.2]

/-- Entry i of the clause template, given the three sign bits. -/
def entry (a b c i : Nat) : Nat :=
  base.getD i 0 + (a*((tip 0).getD i 0 - base.getD i 0) + b*((tip 1).getD i 0 - base.getD i 0) +
    c*((tip 2).getD i 0 - base.getD i 0)) -
    (a*(base.getD i 0 - (tip 0).getD i 0) + b*(base.getD i 0 - (tip 1).getD i 0) + c*(base.getD i 0 - (tip 2).getD i 0))

/-- The same entry from lists that are walked once. -/
def merge (a b c : Nat) : List Nat → List Nat → List Nat → List Nat → List Nat
  | p :: ps, x :: xs, y :: ys, z :: zs =>
    (p + (a*(x-p) + b*(y-p) + c*(z-p)) - (a*(p-x) + b*(p-y) + c*(p-z))) :: merge a b c ps xs ys zs
  | _, _, _, _ => []

theorem merge_spec (a b c n : Nat) : ∀ ps xs ys zs : List Nat, ps.length = n → xs.length = n → ys.length = n → zs.length = n →
    merge a b c ps xs ys zs = (List.range n).map fun i =>
      ps.getD i 0 + (a*(xs.getD i 0 - ps.getD i 0) + b*(ys.getD i 0 - ps.getD i 0) + c*(zs.getD i 0 - ps.getD i 0)) -
        (a*(ps.getD i 0 - xs.getD i 0) + b*(ps.getD i 0 - ys.getD i 0) + c*(ps.getD i 0 - zs.getD i 0)) := by
  induction n with
  | zero =>
    intro ps xs ys zs h _ _ _
    rw [List.length_eq_zero_iff.mp h]; rfl
  | succ n ih =>
    intro ps xs ys zs hp hx hy hz
    cases ps with
    | nil => simp at hp
    | cons p ps =>
    cases xs with
    | nil => simp at hx
    | cons x xs =>
    cases ys with
    | nil => simp at hy
    | cons y ys =>
    cases zs with
    | nil => simp at hz
    | cons z zs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hp hx hy hz
      rw [merge, ih ps xs ys zs hp hx hy hz, List.range_succ_eq_map, List.map_cons, List.map_map]
      rfl

theorem base_length : base.length = 168 := by decide +kernel
theorem tip_length : ∀ l, (tip l).length = 168 := by decide +kernel
theorem merged : ∀ a b c : Bool, (pairs (sg a b c)).flatMap (fun e => [e.1, e.2]) =
    merge (bit a) (bit b) (bit c) base (tip 0) (tip 1) (tip 2) := by decide +kernel

theorem entries (a b c : Bool) : (pairs (sg a b c)).flatMap (fun e => [e.1, e.2]) =
    (List.range 168).map (entry (bit a) (bit b) (bit c)) := by
  rw [merged, merge_spec _ _ _ 168 _ _ _ _ base_length (tip_length _) (tip_length _) (tip_length _)]
  rfl

end MRCN.Split.Sat
