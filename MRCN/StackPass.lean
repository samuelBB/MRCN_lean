import MRCN.StackCopies
set_option autoImplicit false
namespace MRCN.Machines.Wire.Gadget
open Reg Prog Incidence.Compute
variable {w a t h : ℕ} {l : List ℕ} {q : Totals}

def maskPart (a i : ℕ) := (List.range i).flatMap (testRows a)

theorem mask_bound (b : Bool) (a h i : ℕ) (q : Totals) :
    amount (addRows b h q (maskPart a i)) ≤ amount q + 100*i := by
  induction i with
  | zero => simp [maskPart]
  | succ i ih =>
    have e : maskPart a (i+1) = maskPart a i ++ testRows a i := by
      simp [maskPart,List.range_succ]
    rw [e,add_append]
    have hs : weightSum (testRows a i) ≤ 72 := by
      simp [weightSum,testRows,triple,List.length_flatMap,List.map_const',masks]
    exact (growth _ _ _ _ (test_rows_count _ _ |>.le) hs).trans (by omega)

def maskStep (b : Bool) (_ : Unit) : Machine Unit :=
  batch b checks ;; bump Z 36 ;; incr I

def masksLoop (b : Bool) := upto I N (maskStep b) ()

theorem masksLoop_does (b : Bool) (hw : a+36*t+40 < 2^w) (hh : h+40 < 2^w)
    (ho : amount q + 100*t < 2^w) :
    Does w (masksLoop b) (frame a t h l q 0 a [] l.reverse []) ()
      (frame a t h l (addRows b h q (maskPart a t)) t (a+36*t) [] l.reverse [])
      (19039*t+2) := by
  have g := upto_does (w := w) (C := I) (N := N) (body := maskStep b) (m := t)
    (by decide) (by omega) (fun _ => ())
    (fun i => frame a t h l (addRows b h q (maskPart a i)) i (a+36*i) [] l.reverse [])
    19037 (fun _ => ⟨[],rfl⟩) (fun _ => ⟨[],rfl⟩) (fun i hi => by
      dsimp only
      have m := batch_does (w := w) (a := a) (t := t) (h := h) (l := l) (p := []) (xs := l.reverse)
        (y := []) (i := i) (z := a+36*i) (q := addRows b h q (maskPart a i)) b checks_small
        (by have := mask_bound b a h i q; omega) hh (by omega) (by simp)
      dsimp only at m
      rw [checks_value (a := a) (i := i) rfl,← add_append] at m
      refine Does.to (p := maskStep b ()) (m.andThen
        ((bump_does (a := Z) (x := a+36*i) (l := []) 36 rfl (by omega)).andThen
        (incr_does (a := I) (x := i) (l := []) (by simp [frame]) (by omega)))) rfl ?_ (by decide)
      funext k; cases k <;> simp [frame,maskPart,List.range_succ,Nat.mul_add,Nat.add_assoc])
  simpa only [show maskPart a 0 = [] from rfl,add_nil,mul_zero,add_zero] using g

def pass (b : Bool) : Machine Unit :=
  copyLoop b ;; (drop Z ;; dup A Z) ;; masksLoop b

def passCost (u t : ℕ) := (17*u+19018)*u + 19039*t + 6

theorem pass_does (b : Bool) (hl : ∀ y ∈ l, y+40 < 2^w)
    (hw : a+9*l.length+36*t+40 < 2^w) (hh : h+40 < 2^w)
    (ho : amount q + 100*(l.length+t) < 2^w) :
    Does w (pass b) (frame a t h l q 0 a l [] []) ()
      (frame a t h l (addRows b h q (copyPart a l l ++ maskPart a t)) t (a+36*t) [] l.reverse [])
      (passCost l.length t) := by
  let q' := addRows b h q (copyPart a l l)
  have g : Does w (drop Z ;; dup A Z) (frame a t h l q' 0 (a+9*l.length) [] l.reverse []) ()
      (frame a t h l q' 0 a [] l.reverse []) 2 := by
    refine Does.to ((drop_does (a := Z) (x := a+9*l.length) (l := []) (by rfl) (by omega)).andThen
      (dup_does (a := A) (b := Z) (by decide) (x := a) (l := []) (by simp [frame]) (by omega))) rfl ?_ le_rfl
    funext k; cases k <;> simp [frame]
  rw [add_append]
  have hq : amount q' + 100*t < 2^w := by
    have := part_bound b h a q l l
    unfold q'
    omega
  refine Does.to ((copyLoop_does (a := a) (q := q) (t := t) b hl (by omega) hh (by omega)).andThen
    (g.andThen (masksLoop_does b (by omega) hh hq))) rfl rfl (by unfold passCost; omega)

end MRCN.Machines.Wire.Gadget
