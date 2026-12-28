import MRCN.StackBatch
set_option autoImplicit false
namespace MRCN.Machines.Wire.Gadget
open Reg Prog Incidence.Compute
variable {w a t h : ℕ} {l : List ℕ} {q : Totals}

theorem growth (b : Bool) (h : ℕ) (q : Totals) (rs : List (List Sign))
    (hr : rs.length ≤ 6) (hs : weightSum rs ≤ 72) :
    amount (addRows b h q rs) ≤ amount q + 100 := by
  cases b <;> simp [amount,addRows] <;> omega

def copyPart (a : ℕ) (l d : List ℕ) :=
  d.zipIdx.flatMap fun (x,i) => copyRows a l x i

theorem part_snoc (a : ℕ) (l d : List ℕ) (x : ℕ) :
    copyPart a l (d++[x]) = copyPart a l d ++ copyRows a l x d.length := by
  simp [copyPart,List.zipIdx_append]

theorem copy_sum (a x i : ℕ) (l : List ℕ) : weightSum (copyRows a l x i) ≤ 72 := by
  unfold copyRows copyRowsFrom
  split
  rename_i _ b j _
  cases b <;> cases j <;> simp [weightSum,triple,List.map_map,Function.comp_def,List.map_const']

theorem part_bound (b : Bool) (h a : ℕ) (q : Totals) (l d : List ℕ) :
    amount (addRows b h q (copyPart a l d)) ≤ amount q + 100*d.length := by
  induction d using List.reverseRecOn with
  | nil => simp [copyPart]
  | append_singleton d x ih =>
    rw [part_snoc,add_append,List.length_append,List.length_singleton]
    exact (growth _ _ _ _ (by rw [copy_count]; decide) (copy_sum _ _ _ _)).trans (by omega)

def copyStep (b : Bool) (_ : Unit) : Machine Unit :=
  probe.bind fun f => batch b (copies f.1 f.2) ;; drop Y ;; mv P X ;; bump Z 9

theorem copyStep_does (b : Bool) {d r : List ℕ} {x : ℕ}
    (e : l = d ++ x::r) (hl : ∀ y ∈ l, y+40 < 2^w)
    (hw : a+9*l.length+40 < 2^w) (hh : h+40 < 2^w) (ho : amount q + 100 < 2^w) :
    Does w (copyStep b ()) (frame a t h l q 0 (a+9*d.length) (x::r) d.reverse []) ()
      (frame a t h l (addRows b h q (copyRows a l x d.length)) 0
        (a+9*(d.length+1)) r (x::d.reverse) []) (17*l.length+19016) := by
  have hit : l[d.length]? = some x := by rw [e,List.getElem?_append_right le_rfl]; simp
  have hx := hl x (by simp [e])
  have le := (List.getElem?_eq_some_iff.mp hit).choose
  let adj := neighbors l x d.length
  let j := a+9*adj.2.getD l.length
  have hj : j+40 < 2^w := by
    have ha := walk_bound x d.length l
    rw [walk_value l hit] at ha
    unfold j adj
    omega
  let v := frame a t h l q 0 (a+9*d.length) (x::r) d.reverse []
  have scan := probe_does (v := v) (a := a) (ps := r) hit rfl rfl rfl rfl rfl rfl
    (fun y hy => by have := hl y hy; omega) (by omega : a+9*l.length < 2^w)
  have post : Function.update v Y [j] =
      frame a t h l q 0 (a+9*d.length) (x::r) d.reverse [j] := by
    funext k; cases k <;> rfl
  change Does w probe v (adj.1,adj.2.isSome) (Function.update v Y [j]) _ at scan
  rw [post] at scan
  have g := batch_does (a := a) (t := t) (l := l) (p := x::r) (xs := d.reverse)
    (y := [j]) (i := 0) (z := a+9*d.length) b (copies_small adj.1 adj.2.isSome)
    ho hh (by omega) (fun _ => ⟨x,r,j,rfl,rfl,hx,hj⟩)
  dsimp only at g
  rw [copies_value (a := a) (i := d.length) (x := x) (ps := r) (u := l.length) rfl rfl adj rfl] at g
  refine Does.to (p := copyStep b ()) (Does.bind scan (g.andThen
    ((drop_does (a := Y) (x := j) (l := []) rfl (by omega)).andThen
    ((mv_does (a := P) (b := X) (by decide) (x := x) (l := r) (by simp [frame]) (by omega)).andThen
    (bump_does (a := Z) (x := a+9*d.length) (l := []) 9 (by simp [frame]) (by omega)))))) rfl ?_ (by omega)
  funext k; cases k <;> simp [frame,copyRows,adj,Nat.mul_add,Nat.add_assoc]

def copyLoop (b : Bool) := each P (copyStep b) ()

theorem copyLoop_does (b : Bool) (hl : ∀ y ∈ l, y+40 < 2^w)
    (hw : a+9*l.length+40 < 2^w) (hh : h+40 < 2^w) (ho : amount q + 100*l.length < 2^w) :
    Does w (copyLoop b) (frame a t h l q 0 a l [] []) ()
      (frame a t h l (addRows b h q (copyPart a l l)) 0 (a+9*l.length) [] l.reverse [])
      ((17*l.length+19018)*l.length+2) := by
  have g := each_does (w := w) (P := P) (body := copyStep b) (l := l) (fun _ => ())
    (fun d r => frame a t h l (addRows b h q (copyPart a l d)) 0 (a+9*d.length) r d.reverse [])
    (17*l.length+19016) (fun _ _ => rfl) (fun d x r e => by
      dsimp only
      rw [part_snoc,add_append,List.length_append,List.length_singleton,List.reverse_append,List.reverse_singleton,List.singleton_append]
      apply copyStep_does b e hl hw hh
      have := part_bound b h a q l d
      rw [e,List.length_append,List.length_cons] at ho
      omega)
  simpa only [show copyPart a l [] = [] from rfl,add_nil,List.length_nil,mul_zero,add_zero,
    List.reverse_nil] using g

end MRCN.Machines.Wire.Gadget
