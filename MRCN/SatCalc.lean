import MRCN.SatList
import MRCN.SatParse
import MRCN.CubicExact

/-! # Counted programs for the 3SAT reduction

The numbers of `row` are computed by the combinators of `CostedCalc`. The next
occurrence of a variable is found by nested scans of the literal list. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Split.Sat
open Finset Costed Charge Charge.Bound StarOut DenseOut Incidence.Wiring Split.InputParser Split.ScorerRuntime
open PlanarOut (pairE)
open Chain.Lists (reg floor_sum walk walk_le)
open Chain.Lists.Exact (same)

/-- Three literals to a clause, at least one clause, and variables numbered
below the number of literal places. -/
def Proper (ks : List ℕ) : Prop := 3*size ks = ks.length ∧ 0 < ks.length ∧ ∀ k ∈ ks, k < 2*ks.length
abbrev sz (ks : List ℕ) : ℕ := (encodeFields ks).length

theorem code_le {ks : List ℕ} (h : Proper ks) (o : ℕ) : code ks o ≤ (fixed 2*input).eval (sz ks) := by
  have c := count_small ks
  change _ ≤ 2*sz ks
  unfold code
  rw [List.getD_eq_getElem?_getD]
  cases e : ks[o]? with
  | none => exact Nat.zero_le _
  | some k => exact (h.2.2 k (List.mem_of_getElem? e)).le.trans (Nat.mul_le_mul_left 2 c)

/-! ## General combinators -/

section
variable {α : Type} {P : α → Prop} {s i f g h N : α → ℕ}

def third (x : Calc P s f) : Calc P s fun a => f a / 3 :=
  (Calc.sum x (b := fun p => if 3*(p.2+1) < f p.1 + 1 then 1 else 0)
    (((Calc.num 3).mul (x.idx.add (.num 1))).less (x.up.add (.num 1)) (.num 1) (.num 0))).cast
    fun a _ => floor_sum (k := 3) (X := f a) (L := f a) (by decide) (by omega)

/-- Read entry i of a list by walking it. -/
def look (x : Calc P s i) (l : α → List ℕ) (b : Bound) (hb : ∀ a, P a → (l a).getD (i a) 0 ≤ b.eval (s a)) :
    Calc P s fun a => (l a).getD (i a) 0 where
  cost a := x.cost a + walk (i a) + (((l a).getD (i a) 0).bits.length + 1)
  val := b
  time := x.time + (x.val*(2*width x.val + 3) + width x.val + 1) + (width b + 1)
  val_le := hb
  time_le a p := Nat.add_le_add (Nat.add_le_add (x.time_le a p) (walk_le (fun _ q => width_le x.val q) (x.val_le a p)))
    (Nat.add_le_add_right (width_le b (hb a p)) 1)

/-- The first index with a positive test. -/
def hit {T : α × ℕ → ℕ} (n : Calc P s N) (t : Calc (Calc.Under P N) (Calc.Size s) T) :
    Calc P s fun a => ∑ t ∈ range (N a), if ∑ r ∈ range (t+1), T (a, r) < 1 then 1 else 0 :=
  Calc.sum n (b := fun p => if ∑ r ∈ range (p.2+1), T (p.1, r) < 1 then 1 else 0)
    ((Calc.sum (n.idx.add (.num 1)) (b := fun q => T (q.1.1, q.2))
      (t.pull (Q := Calc.Under (Calc.Under P N) fun p => p.2+1) (sy := Calc.Size (Calc.Size s))
        (fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) (fun q h => ⟨h.1.1, by have a := h.1.2; have b := h.2; dsimp only at a b ⊢; omega⟩)
        fun _ => rfl)).less (.num 1) (.num 1) (.num 0))

def nilE : Emit P s fun _ => [] :=
  ⟨fun _ => 1, fixed 0, fixed 0, fixed 1, fun _ _ => le_rfl, fun _ _ _ h => absurd h List.not_mem_nil, fun _ _ => le_rfl⟩
/-- A fixed number of computed entries. -/
def listE {β : Type} (F : β → α → ℕ) (c : ∀ b, Calc P s (F b)) : (l : List β) → Emit P s fun a => l.map fun b => F b a
  | [] => nilE
  | b :: l => (Emit.one (c b)).append (listE F c l)
/-- A fixed number of computed lists. -/
def flatE {β : Type} (F : β → α → List ℕ) (c : ∀ b, Emit P s (F b)) : (l : List β) → Emit P s fun a => l.flatMap fun b => F b a
  | [] => nilE
  | b :: l => (c b).append (flatE F c l)

def entryC (x : Calc P s f) (y : Calc P s g) (z : Calc P s h) (i : ℕ) : Calc P s fun a => entry (f a) (g a) (h a) i :=
  ((Calc.num _).add (((x.mul (.num _)).add (y.mul (.num _))).add (z.mul (.num _)))).sub
    (((x.mul (.num _)).add (y.mul (.num _))).add (z.mul (.num _)))
end

/-! ## Reading the formula -/

def cLen {P : List ℕ → Prop} : Calc P sz List.length := reg _ input fun ks _ => count_small ks
def cM {P : List ℕ → Prop} : Calc P sz size := third cLen

section
variable {α : Type} {P : α → Prop} {i : α → ℕ} (l : α → List ℕ) (hP : ∀ a, P a → Proper (l a))
def codeC (x : Calc P (fun a => sz (l a)) i) : Calc P (fun a => sz (l a)) fun a => code (l a) (i a) :=
  look x l (fixed 2*input) fun a h => code_le (hP a h) _
def nameC (x : Calc P (fun a => sz (l a)) i) : Calc P (fun a => sz (l a)) fun a => name (l a) (i a) := (codeC l hP x).half
def sgnC (x : Calc P (fun a => sz (l a)) i) : Calc P (fun a => sz (l a)) fun a => sgn (i a) (l a) :=
  (codeC l hP x).sub ((Calc.num 2).mul (codeC l hP x).half)

/-- The next occurrence of the variable at place i. -/
def goalC (x : Calc P (fun a => sz (l a)) i) : Calc P (fun a => sz (l a)) fun a => goal (l a) (i a) :=
  let n : Calc P (fun a => sz (l a)) fun a => 3*size (l a) :=
    (Calc.num 3).mul ((cM (P := Proper)).pull l hP fun _ => rfl)
  let there : Calc (Calc.Under P fun a => 3*size (l a)) (Calc.Size fun a => sz (l a)) fun p => name (l p.1) p.2 :=
    nameC (P := Calc.Under P fun a => 3*size (l a)) (fun p : α × ℕ => l p.1) (fun p h => hP p.1 h.1) n.idx
  let eq : Calc (Calc.Under P fun a => 3*size (l a)) (Calc.Size fun a => sz (l a))
      fun p => if name (l p.1) p.2 = name (l p.1) (i p.1) then 1 else 0 := same there (nameC l hP x).up
  let late : Calc P (fun a => sz (l a)) fun a => later (name (l a)) (3*size (l a)) (i a) :=
    (hit n (x.up.less n.idx eq (.num 0))).cast fun a _ => by
      unfold later firstHit
      have e (r : ℕ) : (if i a < r then if name (l a) r = name (l a) (i a) then 1 else 0 else 0) =
          if i a < r ∧ name (l a) r = name (l a) (i a) then 1 else 0 := by
        by_cases p : i a < r <;> simp [p]
      simp only [e]
  let all : Calc P (fun a => sz (l a)) fun a => firstHit (fun r => name (l a) r = name (l a) (i a)) (3*size (l a)) := hit n eq
  late.less n late all
end

/-! ## Writing the graph -/

abbrev AtClause := Calc.Under Proper size
abbrev Csz := Calc.Size sz
abbrev first (p : List ℕ × ℕ) : List ℕ := p.1
theorem first_proper (p : List ℕ × ℕ) (h : AtClause p) : Proper (first p) := h.1

abbrev Cell (f : List ℕ × ℕ → ℕ) := Calc AtClause (fun p => sz (first p)) f
def placeC (t : ℕ) : Cell fun p => 3*p.2 + t :=
  ((Calc.num 3).mul (cM (P := Proper)).idx).add (.num t)
def rowC : Cell fun p => 64*p.2 := (Calc.num 64).mul (cM (P := Proper)).idx
def sgnAt (t : ℕ) : Cell fun p => sgn (3*p.2+t) p.1 := sgnC first first_proper (placeC t)
def goalAt (t : ℕ) : Cell fun p => goal p.1 (3*p.2+t) := goalC first first_proper (placeC t)
def goalLine (t : ℕ) : Cell fun p => goal p.1 (3*p.2+t) / 3 := third (goalAt t)

def headC (i : ℕ) : Cell fun p => 64*p.2 + entry (sgn (3*p.2+0) p.1) (sgn (3*p.2+1) p.1) (sgn (3*p.2+2) p.1) i :=
  rowC.add (entryC (sgnAt 0) (sgnAt 1) (sgnAt 2) i)
def lastC (t c : ℕ) : Cell fun p => 64*(goal p.1 (3*p.2+t)/3) + (c + 4*(goal p.1 (3*p.2+t) - 3*(goal p.1 (3*p.2+t)/3))) :=
  ((Calc.num 64).mul (goalLine t)).add ((Calc.num c).add ((Calc.num 4).mul ((goalAt t).sub ((Calc.num 3).mul (goalLine t)))))
def lastE (q : Fin 3 × Fin 4) : Emit AtClause (fun p => sz (first p)) fun p => [64*p.2 + outN q.1 q.2,
    64*(goal p.1 (3*p.2+q.1.val)/3) + (shift q.2 + 4*(goal p.1 (3*p.2+q.1.val) - 3*(goal p.1 (3*p.2+q.1.val)/3)))] :=
  pairE (rowC.add (.num (outN q.1 q.2))) (lastC q.1.val (shift q.2))

def rowE : Emit AtClause (fun p => sz (first p)) fun p => row p.1 p.2 :=
  (listE _ headC (List.range 168)).append (flatE _ lastE tail12)

/-- Vertex count, cut threshold and edge ends. -/
def outs (ks : List ℕ) : List ℕ := 64*size ks :: 92*size ks :: flat (edges ks)
def outsE : Emit Proper sz outs :=
  ((Emit.one ((Calc.num 64).mul cM)).append ((Emit.one ((Calc.num 92).mul cM)).append
    (Emit.each cM (b := fun p => row p.1 p.2) rowE))).cast fun ks _ => by
      unfold outs; rw [out_flat]; rfl

end MRCN.Split.Sat
