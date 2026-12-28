import MRCN.StackPatterns

/-! One fixed batch either counts rows and readers or writes edge fields. -/
set_option autoImplicit false
namespace MRCN.Machines.Wire.Gadget
open Reg Prog Incidence.Compute Incidence.Wiring

structure Totals where
  r : ℕ
  s : ℕ
  o : ℕ
  es : List ℕ

def amount (q : Totals) := q.r + q.s + q.o

def addRows (write : Bool) (h : ℕ) (q : Totals) (rs : List (List Sign)) : Totals :=
  if write then ⟨q.r,q.s,q.o+4*rs.length,(fieldsAt q.o h rs).reverse ++ q.es⟩
  else ⟨q.r+rs.length,q.s+weightSum rs,q.o,q.es⟩

@[simp] theorem add_nil (b : Bool) (h : ℕ) (q : Totals) : addRows b h q [] = q := by
  cases b <;> simp [addRows,fieldsAt,pack,weightSum]

theorem add_append (b : Bool) (h : ℕ) (q : Totals) (rs ss : List (List Sign)) :
    addRows b h q (rs++ss) = addRows b h (addRows b h q rs) ss := by
  cases b <;> simp [addRows,fields_append,weightSum,Nat.mul_add,Nat.add_assoc]

def frame (a t h : ℕ) (l : List ℕ) (q : Totals) (i z : ℕ) (p xs y : List ℕ) : Regs Reg
  | A => [a]
  | N => [t]
  | H => [h]
  | D => l
  | R => [q.r]
  | S => [q.s]
  | O => [q.o]
  | E => q.es
  | I => [i]
  | Z => [z]
  | P => p
  | X => xs
  | Y => y
  | K => [0]
  | _ => []

def batch (b : Bool) (p : Pattern) : Machine Unit :=
  if b then emits E (code p) ;; bump O (4*p.length)
  else bump R p.length ;; bump S (size p)

theorem read_size (v : Regs Reg) (p : Pattern) :
    (readRows v p).length = p.length ∧ weightSum (readRows v p) = size p := by
  simp [readRows,weightSum,size,List.map_map,Function.comp_def]

theorem batch_does {w a t h i z : ℕ} {l p xs y : List ℕ} {q : Totals}
    (b : Bool) {pat : Pattern} {extra : Bool} (ok : small pat extra = true)
    (ho : amount q + 100 < 2^w) (hh : h+40 < 2^w) (hz : z+40 < 2^w)
    (he : extra = true → ∃ x ps j, p = x::ps ∧ y = [j] ∧ x+40 < 2^w ∧ j+40 < 2^w)
    :
    let v := frame a t h l q i z p xs y
    Does w (batch b pat) v () (frame a t h l (addRows b h q (readRows v pat)) i z p xs y) 19000 := by
  let v := frame a t h l q i z p xs y
  have hl := ok
  simp only [small,Bool.and_eq_true,decide_eq_true_eq] at hl
  have len := hl.1.1
  have n := hl.1.2
  unfold amount at ho
  cases b with
  | false =>
    refine Does.to ((bump_does (v := v) (a := R) (x := q.r) (l := []) pat.length rfl (by omega)).andThen
      (bump_does (a := S) (x := q.s) (l := []) (size pat) (by simp [v,frame]) (by omega))) rfl ?_ (by omega)
    funext k; cases k <;> simp [frame,addRows,v,readRows,weightSum,size,List.map_map,Function.comp_def]
  | true =>
    have good : ∀ f ∈ code pat, f.1 ≠ E ∧ v f.1 ≠ [] ∧ item v f < 2^w := by
      intro f hf
      obtain ⟨le,e⟩ := code_safe ok hf
      unfold item
      rcases e with e|e|e|e|⟨ex,e⟩
      all_goals try solve | simp [e,v,frame]; omega
      obtain ⟨x,ps,j,rfl,rfl,hx,hj⟩ := he ex
      rcases e with e|e <;> simp [e,v,frame] <;> omega
    have eq := code_value (v := v) (o := q.o) (h := h) rfl rfl rfl pat
    have cost := code_cost ok
    refine Does.to ((emits_does _ good).andThen
      (bump_does (a := O) (x := q.o) (l := []) (4*pat.length) (by simp [v,frame]) (by omega))) rfl ?_ (by omega)
    rw [eq]
    funext k; cases k <;> simp [frame,addRows,v,readRows]

end MRCN.Machines.Wire.Gadget
