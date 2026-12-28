import MRCN.StackDecode
import MRCN.IncidenceCompute

/-! Products, and the weight and cutoff of the C.3 gadget, as stack
programs. A product is schoolbook shift and add. The two formulas are
evaluated in straight-line order from the number of rows and the number
of readers. -/
set_option autoImplicit false
namespace MRCN.Machines
open Prog

section
variable {G : Type} [DecidableEq G] {w : ℕ} {v : Regs G}

/-- Add the product of the tops of a and b to the top of c, using t. -/
def shiftAdd (a b c t : G) : Prog (Work G) Cell Unit :=
  loop (S := Unit) (fun _ => (isZero b).bind fun z => if z then ret (.inr ()) else
    (half b).bind fun o => (if o then gain c a t else ret ()) ;; dbl a ;; ret (.inl ())) ()

theorem shiftAdd_does {a b c t : G} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (ct : c ≠ t)
    (n : ℕ) {x y z : ℕ} {l k m : List ℕ} (hy : y < 2^n) (hx : x < 2^w) (h2 : 2*(x*y) < 2^w) (hz : z + x*y < 2^w)
    (ea : v a = x :: l) (eb : v b = y :: k) (ec : v c = z :: m) :
    ∃ x' < 2^w, Does w (shiftAdd a b c t) v ()
      (Function.update (Function.update (Function.update v a (x' :: l)) b (0 :: k)) c ((z + x*y) :: m)) (7*n + 2) := by
  induction n generalizing x y z v with
  | zero =>
    obtain rfl : y = 0 := by simpa using hy
    have q := isZero_does (w := w) (v := v) eb
    refine ⟨x, hx, Does.to (Does.last (Does.bind q (Does.ret _ _))) rfl ?_ (by omega)⟩
    rw [Nat.mul_zero, Nat.add_zero, ← ea, ← eb, ← ec]; simp
  | succ n ih =>
    have q := isZero_does (w := w) (v := v) eb
    by_cases y0 : y = 0
    · subst y0
      refine ⟨x, hx, Does.to (Does.last (Does.bind q (Does.ret _ _))) rfl ?_ (by omega)⟩
      rw [Nat.mul_zero, Nat.add_zero, ← ea, ← eb, ← ec]; simp
    · rw [decide_eq_false y0] at q
      have y1 : 1 ≤ y := Nat.one_le_iff_ne_zero.mpr y0
      have xy : x ≤ x*y := Nat.le_mul_of_pos_right x y1
      have e := Nat.div_add_mod y 2
      have hh := half_does (w := w) (v := v) eb
      have key : x*y = 2*x*(y/2) + x*(y%2) := by
        conv_lhs => rw [← e]
        ring
      rcases Nat.mod_two_eq_zero_or_one y with p | p
      · rw [p, Nat.mul_zero, Nat.add_zero] at key
        rw [decide_eq_false (by omega)] at hh
        obtain ⟨x', hx', r⟩ := ih (v := Function.update (Function.update v b (y/2 :: k)) a (2*x :: l)) (x := 2*x) (y := y/2) (z := z)
          (by rw [pow_succ] at hy; omega) (by omega) (by omega) (by omega) (by simp) (by simp [ab.symm]) (by simp [ac.symm, bc.symm, ec])
        refine ⟨x', hx', Does.to (Does.next (Does.bind q (Does.bind hh (Does.andThen (Does.ret _ _)
          (Does.andThen (dbl_does (a := a) (x := x) (l := l) (by simp [ab, ea])) (Does.ret _ _))))) r) rfl ?_ (by omega)⟩
        rw [key]
        stk
      · rw [p, Nat.mul_one] at key
        rw [decide_eq_true p] at hh
        have g := gain_does (w := w) (a := c) (b := a) (c := t) (v := Function.update v b (y/2 :: k)) ac.symm ct (x := z) (y := x)
          (l := m) (k := l) (by simp [bc.symm, ec]) (by simp [ab, ea]) (by omega)
        obtain ⟨x', hx', r⟩ := ih (v := Function.update (Function.update (Function.update v b (y/2 :: k)) c ((z+x) :: m)) a (2*x :: l))
          (x := 2*x) (y := y/2) (z := z+x)
          (by rw [pow_succ] at hy; omega) (by omega) (by omega) (by omega) (by simp) (by simp [ab.symm, bc]) (by simp [ac.symm])
        refine ⟨x', hx', Does.to (Does.next (Does.bind q (Does.bind hh (Does.andThen g
          (Does.andThen (dbl_does (a := a) (x := x) (l := l) (by simp [ab, ac, ea])) (Does.ret _ _))))) r) rfl ?_ (by omega)⟩
        rw [show z + x*y = z + x + 2*x*(y/2) by omega]
        stk

/-- Push the product of the tops of a and b on c. The registers p, q and
t are used above their present contents. -/
def mul (a b c p q t : G) : Prog (Work G) Cell Unit :=
  dup a p ;; dup b q ;; zero c ;; shiftAdd p q c t ;; drop p ;; drop q

theorem mul_does {a b c p q t : G} (d : [c, p, q, t].Nodup) (ha : a ∉ [p, q]) (hb : b ∉ [p, q])
    {x y : ℕ} {l k : List ℕ} (ea : v a = x :: l) (eb : v b = y :: k)
    (hx : x < 2^w) (hy : y < 2^w) (h : 2*(x*y) < 2^w) :
    Does w (mul a b c p q t) v () (Function.update v c (x*y :: v c)) (7*w + 7) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at d ha hb
  obtain ⟨⟨cp, cq, ct⟩, ⟨pq, pt⟩, qt⟩ := d
  obtain ⟨ap, aq⟩ := ha
  obtain ⟨bp, bq⟩ := hb
  obtain ⟨x', hx', r⟩ := shiftAdd_does (w := w)
    (v := Function.update (Function.update (Function.update v p (x :: v p)) q (y :: v q)) c (0 :: v c))
    pq (Ne.symm cp) (Ne.symm cq) ct w (x := x) (y := y) (z := 0) (l := v p) (k := v q) (m := v c)
    hy hx h (by omega) (by simp [pq, Ne.symm cp]) (by simp [Ne.symm cq]) (by simp)
  have s1 : Does w (dup a p) v () (Function.update v p (x :: v p)) 1 := dup_does ap ea hx
  have s2 : Does w (dup b q) (Function.update v p (x :: v p)) () (Function.update (Function.update v p (x :: v p)) q (y :: v q)) 1 :=
    (dup_does (a := b) (b := q) bq (x := y) (l := k) (by simp [bp, eb]) hy).to rfl (by simp [Ne.symm pq]) le_rfl
  have s3 : Does w (zero c) (Function.update (Function.update v p (x :: v p)) q (y :: v q)) ()
      (Function.update (Function.update (Function.update v p (x :: v p)) q (y :: v q)) c (0 :: v c)) 1 :=
    (zero_does c _).to rfl (by simp [cp, cq]) le_rfl
  refine Does.to (s1.andThen (s2.andThen (s3.andThen (r.andThen
    ((drop_does (a := p) (x := x') (l := v p) (by simp [pq, Ne.symm cp]) hx').andThen
      (drop_does (a := q) (x := 0) (l := v q) (by simp [Ne.symm pq, Ne.symm cq]) (by positivity))))))) rfl ?_ (by omega)
  stk

end
end MRCN.Machines

namespace MRCN.Machines.Wire
open Prog
open Reg

variable {w : ℕ} {v : Regs Reg}

/-- Push the core weight on H. -/
def weigh : Machine Unit :=
  dup S I ;; dbl I ;; dbl I ;; dup R J ;; dbl J ;; gain J R Y ;; gain I J Y ;; drop J ;; mul I I H P Reg.Q Y ;; incr H ;; drop I

theorem weigh_does {r s : ℕ} {l k : List ℕ} (hr : v R = r :: l) (hs : v S = s :: k)
    (h : 2*((4*s + 3*r)*(4*s + 3*r)) + 2 < 2^w) :
    Does w weigh v () (Function.update v H (((4*s + 3*r)^2 + 1) :: v H)) (7*w + 24) := by
  have m : 4*s + 3*r ≤ (4*s + 3*r)*(4*s + 3*r) := Nat.le_mul_self _
  refine Does.to ((dup_does (a := S) (b := I) (by decide) hs (by omega)).andThen
    ((dbl_does (a := I) (x := s) (l := v I) (by simp)).andThen
    ((dbl_does (a := I) (x := 2*s) (l := v I) (by simp)).andThen
    ((dup_does (a := R) (b := J) (by decide) (x := r) (l := l) (by simp [hr]) (by omega)).andThen
    ((dbl_does (a := J) (x := r) (l := v J) (by simp)).andThen
    ((gain_does (a := J) (b := R) (c := Y) (by decide) (by decide) (x := 2*r) (y := r) (l := v J) (k := l) (by simp) (by simp [hr]) (by omega)).andThen
    ((gain_does (a := I) (b := J) (c := Y) (by decide) (by decide) (x := 2*(2*s)) (y := 2*r+r) (l := v I) (k := v J) (by simp) (by simp) (by omega)).andThen
    ((drop_does (a := J) (x := 2*r+r) (l := v J) (by simp) (by omega)).andThen
    ((mul_does (a := I) (b := I) (c := H) (p := P) (q := Reg.Q) (t := Y) (by decide) (by decide) (by decide) (x := 4*s+3*r) (y := 4*s+3*r) (l := v I) (k := v I)
      (by simp; omega) (by simp; omega) (by omega) (by omega) (by omega)).andThen
    ((incr_does (a := H) (x := (4*s+3*r)*(4*s+3*r)) (l := v H) (by simp) (by omega)).andThen
      (drop_does (a := I) (x := 4*s+3*r) (l := v I) (by simp; omega) (by omega)))))))))))) rfl ?_ (by omega)
  funext x
  cases x <;> simp [pow_two]

def predBody (_ : Unit) : Machine Unit := drop J ;; dup I J ;; incr I

/-- Push the truncated predecessor of the top of R on J. -/
def pred : Machine Unit := zero I ;; zero J ;; upto I R predBody () ;; drop I

theorem pred_does {r : ℕ} {l : List ℕ} (hr : v R = r :: l) (h : r < 2^w) :
    Does w pred v () (Function.update v J ((r-1) :: v J)) (5*r + 5) := by
  have q := upto_does (w := w) (C := I) (N := R) (by decide) (body := predBody) (m := r) h (fun _ => ())
    (fun i => Function.update (Function.update v I (i :: v I)) J ((i-1) :: v J)) 3
    (fun i => ⟨v I, by simp⟩) (fun i => ⟨l, by simp [hr]⟩) (fun i hi => by
      refine Does.to ((drop_does (a := J) (x := i-1) (l := v J) (by simp) (by omega)).andThen
        ((dup_does (a := I) (b := J) (by decide) (x := i) (l := v I) (by simp) (by omega)).andThen
          (incr_does (a := I) (x := i) (l := v I) (by simp) (by omega)))) rfl ?_ le_rfl
      funext x; cases x <;> simp)
  have s1 : Does w (zero I) v () (Function.update v I (0 :: v I)) 1 := zero_does I v
  have s2 : Does w (zero J) (Function.update v I (0 :: v I)) () (Function.update (Function.update v I (0 :: v I)) J ((0-1) :: v J)) 1 :=
    (zero_does J _).to rfl (by simp) le_rfl
  refine Does.to (s1.andThen (s2.andThen (q.andThen (drop_does (a := I) (x := r) (l := v I) (by simp) h)))) rfl ?_ (by omega)
  funext x
  cases x <;> simp

/-- Push twice the cutoff on U, given the weight on H. -/
def cutoff : Machine Unit :=
  pred ;; (dup S I ;; dbl I ;; gain I S Y ;; gain I R Y ;; gain I R Y) ;;
  (mul J I K P Reg.Q Y ;; drop I ;; gain K S Y ;; gain K R Y) ;;
  (mul K H I P Reg.Q Y ;; drop K ;; dbl I) ;; (mul R J K P Reg.Q Y ;; drop J ;; mul H H J P Reg.Q Y) ;;
  mul K J U P Reg.Q Y ;; drop K ;; drop J ;; gain U I Y ;; drop I

theorem cutoff_does {r s c : ℕ} {l k m : List ℕ} (hr : v R = r :: l) (hs : v S = s :: k) (hc : v H = c :: m) (c1 : 4*s + 3*r + 1 ≤ c)
    (h : 2*Incidence.Compute.twiceThreshold r s c + 4*(c*c) < 2^w) :
    Does w cutoff v () (Function.update v U (Incidence.Compute.twiceThreshold r s c :: v U)) (5*r + 35*w + 80) := by
  have cc : c ≤ c*c := Nat.le_mul_self c
  obtain ⟨d, hd⟩ : ∃ d, d = r - 1 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = d*(3*s + 2*r) := ⟨_, rfl⟩
  have ex : Incidence.Compute.twiceThreshold r s c = r*d*(c*c) + 2*((e + s + r)*c) := by
    rw [Incidence.Compute.twiceThreshold, ← hd, ← he]; ring
  rw [ex] at h ⊢
  have a1 : e + s + r ≤ (e + s + r)*c := Nat.le_mul_of_pos_right _ (by omega)
  have a2 : r*d ≤ r*d*(c*c) := Nat.le_mul_of_pos_right _ (by omega)
  have b0 := pred_does (w := w) hr (by omega)
  rw [← hd] at b0
  have b1 : Does w (dup S I ;; dbl I ;; gain I S Y ;; gain I R Y ;; gain I R Y) (Function.update v J (d :: v J)) ()
      (Function.update (Function.update v J (d :: v J)) I ((3*s + 2*r) :: v I)) 11 := by
    refine Does.to ((dup_does (a := S) (b := I) (by decide) (x := s) (l := k) (by simp [hs]) (by omega)).andThen
      ((dbl_does (a := I) (x := s) (l := v I) (by simp)).andThen
      ((gain_does (a := I) (b := S) (c := Y) (by decide) (by decide) (x := 2*s) (y := s) (l := v I) (k := k) (by simp) (by simp [hs]) (by omega)).andThen
      ((gain_does (a := I) (b := R) (c := Y) (by decide) (by decide) (x := 2*s+s) (y := r) (l := v I) (k := l) (by simp) (by simp [hr]) (by omega)).andThen
      (gain_does (a := I) (b := R) (c := Y) (by decide) (by decide) (x := 2*s+s+r) (y := r) (l := v I) (k := l) (by simp) (by simp [hr]) (by omega)))))) rfl ?_ le_rfl
    funext x; cases x <;> simp; omega
  have b2 : Does w (mul J I K P Reg.Q Y ;; drop I ;; gain K S Y ;; gain K R Y)
      (Function.update (Function.update v J (d :: v J)) I ((3*s + 2*r) :: v I)) ()
      (Function.update (Function.update v J (d :: v J)) K ((e + s + r) :: v K)) (7*w + 14) := by
    refine Does.to ((mul_does (a := J) (b := I) (c := K) (p := P) (q := Reg.Q) (t := Y) (by decide) (by decide) (by decide) (x := d) (y := 3*s+2*r)
        (l := v J) (k := v I) (by simp) (by simp) (by omega) (by omega) (by omega)).andThen
      ((drop_does (a := I) (x := 3*s+2*r) (l := v I) (by simp) (by omega)).andThen
      ((gain_does (a := K) (b := S) (c := Y) (by decide) (by decide) (x := e) (y := s) (l := v K) (k := k) (by simp [he]) (by simp [hs]) (by omega)).andThen
      (gain_does (a := K) (b := R) (c := Y) (by decide) (by decide) (x := e+s) (y := r) (l := v K) (k := l) (by simp) (by simp [hr]) (by omega))))) rfl ?_ (by omega)
    funext x; cases x <;> simp
  have b3 : Does w (mul K H I P Reg.Q Y ;; drop K ;; dbl I)
      (Function.update (Function.update v J (d :: v J)) K ((e + s + r) :: v K)) ()
      (Function.update (Function.update v J (d :: v J)) I ((2*((e + s + r)*c)) :: v I)) (7*w + 9) := by
    refine Does.to ((mul_does (a := K) (b := H) (c := I) (p := P) (q := Reg.Q) (t := Y) (by decide) (by decide) (by decide) (x := e+s+r) (y := c)
        (l := v K) (k := m) (by simp) (by simp [hc]) (by omega) (by omega) (by omega)).andThen
      ((drop_does (a := K) (x := e+s+r) (l := v K) (by simp) (by omega)).andThen
      (dbl_does (a := I) (x := (e+s+r)*c) (l := v I) (by simp)))) rfl ?_ (by omega)
    funext x; cases x <;> simp
  have b4 : Does w (mul R J K P Reg.Q Y ;; drop J ;; mul H H J P Reg.Q Y)
      (Function.update (Function.update v J (d :: v J)) I ((2*((e + s + r)*c)) :: v I)) ()
      (Function.update (Function.update (Function.update v J (c*c :: v J)) K (r*d :: v K)) I ((2*((e + s + r)*c)) :: v I)) (14*w + 15) := by
    refine Does.to ((mul_does (a := R) (b := J) (c := K) (p := P) (q := Reg.Q) (t := Y) (by decide) (by decide) (by decide) (x := r) (y := d)
        (l := l) (k := v J) (by simp [hr]) (by simp) (by omega) (by omega) (by omega)).andThen
      ((drop_does (a := J) (x := d) (l := v J) (by simp) (by omega)).andThen
      (mul_does (a := H) (b := H) (c := J) (p := P) (q := Reg.Q) (t := Y) (by decide) (by decide) (by decide) (x := c) (y := c)
        (l := m) (k := m) (by simp [hc]) (by simp [hc]) (by omega) (by omega) (by omega)))) rfl ?_ (by omega)
    funext x; cases x <;> simp
  refine Does.to (b0.andThen (b1.andThen (b2.andThen (b3.andThen (b4.andThen
    ((mul_does (a := K) (b := J) (c := U) (p := P) (q := Reg.Q) (t := Y) (by decide) (by decide) (by decide) (x := r*d) (y := c*c)
        (l := v K) (k := v J) (by simp) (by simp) (by omega) (by omega) (by omega)).andThen
    ((drop_does (a := K) (x := r*d) (l := v K) (by simp) (by omega)).andThen
    ((drop_does (a := J) (x := c*c) (l := v J) (by simp) (by omega)).andThen
    ((gain_does (a := U) (b := I) (c := Y) (by decide) (by decide) (x := r*d*(c*c)) (y := 2*((e+s+r)*c)) (l := v U) (k := v I) (by simp) (by simp) (by omega)).andThen
    (drop_does (a := I) (x := 2*((e+s+r)*c)) (l := v I) (by simp) (by omega))))))))))) rfl ?_ (by omega)
  funext x; cases x <;> simp

end MRCN.Machines.Wire
