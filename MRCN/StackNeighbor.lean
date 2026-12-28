import MRCN.StackUses
import MRCN.SequentialNeighbor

/-! Scan a second use stack. Y advances by nine per use until the successor,
then freezes at its first corner. Q holds the visited prefix in reverse. -/
set_option autoImplicit false
namespace MRCN.Machines.Wire.Gadget
open Prog Reg Incidence.Compute
variable {w : ℕ}

abbrev Flags := Bool × Bool × Bool

def flags : Cursor → Flags
  | .seek b => (b,false,false)
  | .found b => (b,true,false)
  | .done b _ => (b,true,true)

def advance (c : Flags) (same here : Bool) : Flags :=
  if !same then c else if c.2.1 then (c.1,true,true)
  else if here then (c.1,true,false) else (false,false,false)

def visit (c : Flags) : Machine Flags :=
  (cmp D P).bind fun o => (cmp Y Z).bind fun u =>
    let f := advance c (o == .eq) (u == .eq)
    mv D Q ;; (if f.2.2 then ret () else bump Y 9) ;; ret f

def walk (x i : ℕ) (l : List ℕ) :=
  l.zipIdx.foldl (fun c (y,j) => if y == x then Cursor.hit i c j else c) (.seek true)

theorem walk_snoc (x i : ℕ) (l : List ℕ) (y : ℕ) :
    walk x i (l ++ [y]) = if y == x then Cursor.hit i (walk x i l) l.length else walk x i l := by
  simp [walk,List.zipIdx_append]

theorem walk_value (l : List ℕ) {x i : ℕ} (h : l[i]? = some x) :
    (walk x i l).answer = neighbors l x i := by
  rw [← query_value l h]
  unfold walk query
  suffices ∀ (t : List (ℕ × ℕ)) (s : Cursor) (k : ℕ),
      (t.foldl (fun (a,b) (y,j) => (if y == x then Cursor.hit i a j else a,b+3)) (s,k)).1 =
      t.foldl (fun a (y,j) => if y == x then Cursor.hit i a j else a) s by
    simp only [this]
  intro t
  induction t with
  | nil => intros; rfl
  | cons p t ih => intro s k; rw [List.foldl_cons,List.foldl_cons]; exact ih _ _

def addr (a j : ℕ) (c : Cursor) := a + 9*c.answer.2.getD j

theorem walk_bound (x i : ℕ) (l : List ℕ) :
    (walk x i l).answer.2.getD l.length ≤ l.length := by
  induction l using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton l y ih =>
    rw [walk_snoc,List.length_append,List.length_singleton]
    by_cases g : l.length = i <;> cases e : walk x i l <;> rw [e] at ih <;> split <;>
      simp [Cursor.hit,Cursor.answer,g] at * <;> omega

private theorem advance_eq (a i j : ℕ) (c : Cursor) (b : Bool) :
    let d := if b then Cursor.hit i c j else c
    let f := advance (flags c) b (compare (addr a j c) (a+9*i) == .eq)
    f = flags d ∧ addr a (j+1) d = addr a j c + (if f.2.2 then 0 else 9) := by
  cases c <;> cases b <;> by_cases e : j = i <;>
    simp [advance,flags,addr,Cursor.hit,Cursor.answer,e] <;> omega

variable {v : Regs Reg} {a x i : ℕ}
def scanning (v : Regs Reg) (d r : List ℕ) (y : ℕ) :=
  Function.update (Function.update (Function.update v D r) Q d.reverse) Y [y]

private theorem visit_does {d r : List ℕ} {y : ℕ} {ps : List ℕ}
    (hp : v P = x :: ps) (hz : v Z = [a+9*i]) (hx : x < 2^w) (hy : y < 2^w)
    (hi : a+9*i < 2^w) (hd : a+9*(d.length+1) < 2^w) :
    Does w (visit (flags (walk x i d))) (scanning v d (y::r) (addr a d.length (walk x i d)))
      (flags (walk x i (d++[y]))) (scanning v (d++[y]) r (addr a (d++[y]).length (walk x i (d++[y])))) 12 := by
  rw [walk_snoc,List.length_append,List.length_singleton]
  let z := addr a d.length (walk x i d)
  have h : z+9 < 2^w := by have := walk_bound x i d; unfold z addr; omega
  have e := advance_eq a i d.length (walk x i d) (y == x)
  dsimp only at e
  rw [← e.1,e.2]
  have eq : (compare y x == .eq) = (y == x) := by rw [Bool.eq_iff_iff]; simp
  have m := cmp_does (w := w) (v := scanning v d (y::r) z) (a := D) (b := P)
    (by decide) (x := y) (l := r) (k := ps) (by simp [scanning]) (by simp [scanning,hp]) hy hx
  refine Does.to (Does.bind m (Does.bind (cmp_does (by decide) (x := z) (l := []) (k := [])
    (by simp [scanning]) (by simp [scanning,hz]) (by omega) hi)
    (Does.andThen (m := 9) (mv_does (by decide) (x := y) (l := r) (by simp [scanning]) hy) ?_))) rfl rfl le_rfl
  dsimp only [z]
  rw [eq]
  split
  · rename_i hf
    refine Does.to ((Does.ret () _).andThen (Does.ret _ _)) rfl ?_ (by decide)
    funext k; cases k <;> simp [scanning]
  · rename_i hf
    refine Does.to ((bump_does (x := z) (l := []) 9 (by simp [scanning,z]) h).andThen
      (Does.ret _ _)) rfl ?_ (by decide)
    funext k; cases k <;> simp [scanning,z]


def probe : Machine (Bool × Bool) :=
  dup A Y ;; (each D visit (true,false,false)).bind fun f =>
    flip Q D ;; ret (f.1,f.2.2)

theorem probe_does {l ps : List ℕ}
    (hit : l[i]? = some x) (hp : v P = x :: ps) (hz : v Z = [a+9*i])
    (ha : v A = [a]) (hd : v D = l) (hq : v Q = []) (hy : v Y = [])
    (hl : ∀ y ∈ l, y < 2^w) (hw : a+9*l.length < 2^w) :
    let p := neighbors l x i
    Does w probe v (p.1,p.2.isSome)
      (Function.update v Y [a+9*p.2.getD l.length]) (17*l.length+5) := by
  obtain ⟨hi,ex⟩ := List.getElem?_eq_some_iff.mp hit
  have q := each_does (w := w) (P := D) (body := visit) (l := l)
    (fun d => flags (walk x i d)) (fun d r => scanning v d r (addr a d.length (walk x i d))) 12
    (fun d r => by simp [scanning]) (fun d y r e =>
      visit_does hp hz (hl x (ex ▸ List.getElem_mem hi)) (hl y (by simp [e]))
        (by omega) (by rw [e,List.length_append,List.length_cons] at hw; omega))
  let t := addr a l.length (walk x i l)
  have f := flip_does (w := w) (v := scanning v l [] t) (a := Q) (b := D)
    (by decide) l.reverse (by simp [scanning]) (by simpa using hl)
  have start : scanning v [] l (addr a 0 (.seek true)) = Function.update v Y (a :: v Y) := by
    funext k; cases k <;> simp [scanning,hd,hq,hy,addr,Cursor.answer]
  change Does w (each D visit (true,false,false)) (scanning v [] l (addr a 0 (.seek true))) _ _ _ at q
  rw [start] at q
  dsimp only
  rw [← walk_value l hit]
  refine Does.to (p := probe) ((dup_does (by decide) ha (by omega)).andThen
    (Does.bind q (f.andThen (Does.ret _ _)))) ?_ ?_ (by simp; omega)
  · dsimp only; cases walk x i l <;> rfl
  · funext k; cases k <;> simp [scanning,hd,hq,t,addr]

end MRCN.Machines.Wire.Gadget
