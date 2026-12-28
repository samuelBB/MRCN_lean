import MRCN.WordWriter
import MRCN.WiringArithmetic

/-! From signed rows to weighted binary output. Count rows and readers
with ripple counters and use the resulting words in both formulas. -/
set_option autoImplicit false
namespace MRCN.Incidence.Wiring
open Compute Split Split.FairBits Split.BitScorer

def tallyList {α : Type} (w : ℕ) (xs : List α) : Word w × ℕ :=
  counter w (xs.map fun _ => (true,1))

theorem tallyList_spec {α : Type} (w : ℕ) (xs : List α) (h : xs.length < 2^w) :
    value w (tallyList w xs).1 = xs.length ∧
    (tallyList w xs).2 ≤ w+xs.length*(w+2) := by
  let ps := xs.map fun _ => ((true,1) : Bool × ℕ)
  have hl : ps.length = xs.length := List.length_map (fun _ => ((true,1) : Bool × ℕ))
  have a := counter_value w ps (hl.trans_lt h)
  have b := counter_cost w 1 ps (by simp [ps])
  rw [hl, show 1+w+1 = w+2 by omega] at b
  refine ⟨a.trans ?_,b⟩
  simp [ps, List.map_const']

def prices (w : ℕ) (rs : List (List Sign)) : (ℕ × ℕ) × ℕ :=
  let r := tallyList w rs
  let s := tallyList w rs.flatten
  let p := arithmetic w r.1 s.1
  ((value w p.1.1, value w p.1.2),
    r.2 + s.2 + p.2 + rs.length + rs.flatten.length + 4*w+1)

def priceBudget (w t : ℕ) :=
  (w+18*t*(w+2)) + (w+216*t*(w+2)) + arithmeticBudget w + 18*t+216*t+4*w+1

private theorem price_le (w t r s a b c : ℕ)
    (hr : r ≤ 18*t) (hs : s ≤ 216*t)
    (ha : a ≤ w+r*(w+2)) (hb : b ≤ w+s*(w+2)) (hc : c ≤ arithmeticBudget w) :
    a+b+c+r+s+4*w+1 ≤ priceBudget w t := by
  have u := Nat.mul_le_mul_right (w+2) hr
  have v := Nat.mul_le_mul_right (w+2) hs
  unfold priceBudget
  omega

private theorem row_bounds (d : Input) :
    (table d).length ≤ 18*(d.lines+d.signs.length) ∧
    (table d).flatten.length ≤ 216*(d.lines+d.signs.length) := by
  have rows := table_count d
  rw [test_count] at rows
  have len : (table d).flatten.length = weightSum (table d) := List.length_flatten
  have := table_signs_le d
  omega

theorem prices_spec (d : Input) (k : ℕ) (h : volume d < 2^k) (hb : (compile d).Bounded) :
    let rs := table d
    let p := prices (fieldWidth k) rs
    p.1 = (coreWeight rs, (compile d).twiceCutoff) ∧
      p.2 ≤ priceBudget (fieldWidth k) (d.lines+d.signs.length) := by
  let w := fieldWidth k
  have len : (table d).flatten.length = weightSum (table d) := List.length_flatten
  obtain ⟨r,s,_⟩ := count_room d k h
  obtain ⟨hr,cr⟩ := tallyList_spec w (table d) r
  obtain ⟨hs,cs⟩ := tallyList_spec w (table d).flatten (len.trans_lt s)
  obtain ⟨a,b,c⟩ := arithmetic_value d k h hb _ _ hr (hs.trans len)
  dsimp only [prices]
  constructor
  · exact congrArg₂ Prod.mk a b
  · exact price_le w _ _ _ _ _ _ (row_bounds d).1 (row_bounds d).2 cr cs c

def fieldsOf (o : Output) : List ℕ := o.vertices :: o.twiceCutoff :: pack id o.edges

theorem fieldsOf_spec (d : Input) (k : ℕ) (h : volume d < 2^k) (hb : (compile d).Bounded) :
    (writeFields (fieldWidth k) (fieldsOf (compile d))).1 = outputBits (compile d) ∧
    (writeFields (fieldWidth k) (fieldsOf (compile d))).2 ≤
      (504*(d.lines+d.signs.length)*3+2)*(12*fieldWidth k+8)+1 := by
  obtain ⟨v,cut,edges⟩ := output_fields d hb k h
  have small : ∀ x ∈ fieldsOf (compile d), x < 2^fieldWidth k := by
    intro x hx
    simp only [fieldsOf, List.mem_cons, pack, List.mem_flatMap, id_eq, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl | ⟨e,he,rfl | rfl | rfl⟩
    · exact v
    · exact cut
    · exact (edges e he).1
    · exact (edges e he).2.1
    · exact (edges e he).2.2
  obtain ⟨a,b⟩ := writeFields_spec _ _ small
  refine ⟨a,b.trans ?_⟩
  simp only [fieldsOf,List.length_cons,pack_length]
  have := edge_count_le d
  gcongr

end MRCN.Incidence.Wiring
