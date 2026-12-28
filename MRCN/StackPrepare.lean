import MRCN.StackPass

/-! Prepare independent outer and inner use stacks, and compute the
first corner and first private vertex from the use writer's registers. -/
set_option autoImplicit false
namespace MRCN.Machines.Wire.Gadget
open Reg Prog
variable {w a t : ℕ} {l : List ℕ}

def loading (a o : ℕ) (d r : List ℕ) : Regs Reg
  | A => [a]
  | O => [o]
  | N => [d.length]
  | P | D => d.reverse
  | X => r
  | _ => []

def cleanup : Machine Unit := drop C ;; drop Z ;; drop Y

theorem cleanup_does {n V i z y o : ℕ} (hw : i+z+y < 2^w) :
    Does w cleanup (using' n V i z y o l []) ()
      (fun k => match k with | N => [n] | H => [V] | O => [o] | X => l | _ => []) 3 := by
  refine Does.to ((drop_does (a := C) (x := i) (l := []) (by rfl) (by omega)).andThen
    ((drop_does (a := Z) (x := z) (l := []) (by simp [using']) (by omega)).andThen
      (drop_does (a := Y) (x := y) (l := []) (by simp [using']) (by omega)))) rfl ?_ le_rfl
  funext k; cases k <;> simp [using']

def bases : Machine Unit :=
  dbl N ;; dbl N ;; plus H N A ;; drop H ;; reset N ;; gain O A J

theorem bases_does {n V o : ℕ} (hw : V+4*n+o < 2^w) :
    Does w bases (fun k => match k with | N => [n] | H => [V] | O => [o] | X => l | _ => []) ()
      (loading (V+4*n) (V+4*n+o) [] l) 9 := by
  refine Does.to ((dbl_does (a := N) (x := n) (l := []) (by rfl)).andThen
    ((dbl_does (a := N) (x := 2*n) (l := []) (by simp)).andThen
    ((plus_does A (a := H) (b := N) (x := V) (y := 2*(2*n)) (l := []) (k := [])
      (by decide) (by simp) (by simp) (by omega) (by omega)).andThen
    ((drop_does (a := H) (x := V) (l := []) (by simp) (by omega)).andThen
    ((reset_does (a := N) (x := 2*(2*n)) (l := []) (by simp) (by omega)).andThen
    (gain_does (a := O) (b := A) (c := J) (x := o) (y := V+2*(2*n)) (l := []) (k := [])
      (by decide) (by decide) (by simp) (by simp) (by omega))))))) rfl ?_ le_rfl
  funext k; cases k <;> simp [loading] <;> omega

def loadStep (_ : Unit) : Machine Unit := dup X P ;; mv X D ;; incr N

theorem load_does {o : ℕ} (hl : ∀ y ∈ l, y < 2^w) (hw : l.length < 2^w) :
    Does w (each X loadStep ()) (loading a o [] l) () (loading a o l []) (5*l.length+2) := by
  refine each_does (P := X) (body := loadStep) (l := l) (fun _ => ()) (loading a o) 3
    (fun _ _ => rfl) ?_
  intro d x r e
  have hx := hl x (by simp [e])
  rw [e,List.length_append,List.length_cons] at hw
  refine Does.to ((dup_does (a := X) (b := P) (by decide) (x := x) (l := r) (by rfl) hx).andThen
    ((mv_does (a := X) (b := D) (by decide) (x := x) (l := r) (by simp [loading]) hx).andThen
    (incr_does (a := N) (x := d.length) (l := []) (by simp [loading]) (by omega)))) rfl ?_ le_rfl
  funext k; cases k <;> simp [loading]

def initPass : Machine Unit :=
  (half N).bind fun _ => (half N).bind fun _ =>
    dup A Z ;; zero K ;; zero H ;; zero I ;; zero R ;; zero S

def initial (a u : ℕ) : Totals := ⟨0,0,a+9*u,[]⟩

theorem initPass_does (hu : l.length = 4*t) (hw : a < 2^w) :
    Does w initPass (loading a (a+9*l.length) l.reverse []) ()
      (frame a t 0 l (initial a l.length) 0 a l [] []) 8 := by
  refine Does.to (Does.bind (half_does (a := N) (x := l.reverse.length) (l := []) (by rfl))
    (Does.bind (half_does (a := N) (x := l.reverse.length/2) (l := []) (by simp))
    ((dup_does (a := A) (b := Z) (by decide) (x := a) (l := []) (by simp [loading]) hw).andThen
    ((zero_does K _).andThen ((zero_does H _).andThen ((zero_does I _).andThen
    ((zero_does R _).andThen (zero_does S _)))))))) rfl ?_ le_rfl
  funext k; cases k <;> simp [frame,loading,initial,hu] ; omega

def prepare : Machine Unit := cleanup ;; bases ;; each X loadStep () ;; initPass

theorem prepare_does {n V i z y : ℕ} (hu : l.length = 4*t) (hl : ∀ x ∈ l, x < 2^w)
    (hw : V+4*n+9*l.length+i+z+y < 2^w) :
    Does w prepare (using' n V i z y (9*l.length) l.reverse []) ()
      (frame (V+4*n) t 0 l (initial (V+4*n) l.length) 0 (V+4*n) l [] []) (5*l.length+22) := by
  refine Does.to (p := prepare) ((cleanup_does (by omega)).andThen ((bases_does (by omega)).andThen
    ((load_does (by simpa using hl) (by simp; omega)).andThen (initPass_does hu (by omega))))) rfl rfl ?_
  simp; omega

end MRCN.Machines.Wire.Gadget
