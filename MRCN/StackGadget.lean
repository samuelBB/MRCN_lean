import MRCN.StackPrepare
import MRCN.StackArith

/-! Two passes over the same use list. Count first, compute the core
weight once, then emit the packed edge fields in reverse stack order. -/
set_option autoImplicit false
namespace MRCN.Machines.Wire.Gadget
open Reg Prog Incidence.Compute Incidence.Wiring Arrangement.Sweep.Raw
variable {w a t : ℕ} {l : List ℕ} {q : Totals}

def price (q : Totals) := (4*q.s+3*q.r)^2+1

def rewind : Machine Unit :=
  drop H ;; weigh ;; reset I ;; drop Z ;; dup A Z ;; flip X P

theorem rewind_does (hl : ∀ x ∈ l, x < 2^w) (ha : a+36*t < 2^w) (hp : 2*price q < 2^w) :
    Does w rewind (frame a t 0 l q t (a+36*t) [] l.reverse []) ()
      (frame a t (price q) l q 0 a l [] []) (3*l.length+7*w+31) := by
  unfold price at hp
  rw [pow_two] at hp
  refine Does.to ((drop_does (a := H) (x := 0) (l := []) (by rfl) (by omega)).andThen
    ((weigh_does (r := q.r) (s := q.s) (l := []) (k := []) (by simp [frame]) (by simp [frame]) (by omega)).andThen
    ((reset_does (a := I) (x := t) (l := []) (by simp [frame]) (by omega)).andThen
    ((drop_does (a := Z) (x := a+36*t) (l := []) (by simp [frame]) (by omega)).andThen
    ((dup_does (a := A) (b := Z) (by decide) (x := a) (l := []) (by simp [frame]) (by omega)).andThen
    (flip_does (a := X) (b := P) (by decide) l.reverse (by simp [frame]) (by simpa using hl))))))) rfl ?_ (by simp; omega)
  funext k; cases k <;> simp [frame,price]

def counted (d : Input) : Totals :=
  ⟨(table d).length,weightSum (table d),baseCount d+9*(uses d).length,[]⟩

def finished (d : Input) : Regs Reg :=
  Function.update (frame (baseCount d) (tests d).length (coreWeight (table d)) (uses d)
    ⟨(table d).length,weightSum (table d),(compile d).vertices,(pack id (compile d).edges).reverse⟩
    (tests d).length (baseCount d+36*(tests d).length) [] (uses d).reverse []) H []

theorem finish_eq (d : Input) :
    finished d R = [(table d).length] ∧ finished d S = [weightSum (table d)] ∧
    finished d O = [(compile d).vertices] ∧ finished d E = (pack id (compile d).edges).reverse ∧
    finished d F = [] ∧ finished d H = [] ∧ finished d U = [] := by
  simp [finished,frame]

def need (d : Input) (i z y : ℕ) :=
  i+z+y+amount (counted d)+100*((uses d).length+(tests d).length)+2*coreWeight (table d)+100

def cost (w u t : ℕ) := 2*passCost u t + 8*u + 7*w + 54

def rowsProg : Machine Unit :=
  prepare ;; pass false ;; rewind ;; pass true ;; drop H

private theorem label_bound (d : Input) (wf : d.WellFormed) (x : ℕ) (hx : x ∈ uses d) :
    x < baseCount d := by
  obtain ⟨t,ht,hx⟩ := List.mem_flatMap.mp hx
  rcases List.mem_append.mp ht with ht|ht
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
    have := List.mem_range.mp hi
    simp [Test.points,support] at hx
    unfold baseCount
    omega
  · obtain ⟨⟨i,v,b⟩,hi,rfl⟩ := List.mem_map.mp ht
    obtain ⟨_,_⟩ := wf i v b hi
    cases b <;> simp [Test.points,support] at hx <;> unfold baseCount <;> omega

private theorem both (d : Input) {i z y : ℕ} (hl : ∀ x ∈ uses d, x+40 < 2^w)
    (hw : need d i z y < 2^w) :
    Does w (pass false ;; rewind ;; pass true ;; drop H)
      (frame (baseCount d) (tests d).length 0 (uses d) (initial (baseCount d) (uses d).length)
        0 (baseCount d) (uses d) [] []) () (finished d)
      (2*passCost (uses d).length (tests d).length + 3*(uses d).length + 7*w + 32) := by
  unfold need amount counted at hw
  dsimp only at hw
  have hb : baseCount d + 9*(uses d).length + 36*(tests d).length + 40 < 2^w := by omega
  have g := pass_does (q := initial (baseCount d) (uses d).length) false hl hb
    (h := 0) (by omega) (by unfold amount initial; dsimp; omega)
  have e : copyPart (baseCount d) (uses d) (uses d) ++ maskPart (baseCount d) (tests d).length =
      table d := rfl
  rw [e] at g
  have m : addRows false 0 (initial (baseCount d) (uses d).length) (table d) = counted d := by
    simp [counted,addRows,initial]
  rw [m] at g
  have pr : price (counted d) = coreWeight (table d) := rfl
  have f := rewind_does (q := counted d) (a := baseCount d) (t := (tests d).length)
    (w := w) (l := uses d) (fun x hx => by have := hl x hx; omega) (by omega) (by rw [pr]; omega)
  rw [pr] at f
  have j := pass_does (q := counted d) true hl hb (h := coreWeight (table d))
    (by omega) (by unfold amount counted; dsimp; omega)
  rw [e] at j
  refine Does.to (g.andThen (f.andThen (j.andThen
    (drop_does (a := H) (x := coreWeight (table d)) (l := []) (by rfl) (by omega))))) rfl ?_ (by omega)
  simp [finished,addRows,counted,compile,emit,graphEdges,fieldsAt]

theorem rows_does {n : ℕ} (Dg : Diagram n) (i z y : ℕ) (hw : need (source Dg) i z y < 2^w) :
    let d := source Dg
    Does w rowsProg (using' n d.witnesses i z y (9*(uses d).length) (uses d).reverse []) ()
      (finished d) (cost w (uses d).length (tests d).length) := by
  let d := source Dg
  have h := hw
  unfold need amount counted baseCount at h
  dsimp only at h
  have hl : ∀ x ∈ uses d, x+40 < 2^w := by
    intro x hx
    have hx' := label_bound d (source_wf Dg) x hx
    unfold baseCount at hx'
    unfold d at hx'
    omega
  have start := prepare_does (w := w) (n := d.lines) (V := d.witnesses) (i := i) (z := z) (y := y)
    (use_count d) (fun x hx => by have := hl x hx; omega) (by unfold d; omega)
  exact Does.to (start.andThen (both d hl hw)) rfl rfl (by unfold cost d; omega)

end MRCN.Machines.Wire.Gadget
