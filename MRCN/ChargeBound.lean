import MRCN.NPPackage

/-! Polynomial bounds for total bit-list maps. Length and declared cost
have separate degrees. The definition imposes no machine semantics. -/
set_option autoImplicit false
namespace MRCN.Charge

structure Bound where
  eval : ℕ → ℕ
  coeff : ℕ
  degree : ℕ
  mono : Monotone eval
  le : ∀ n, eval n ≤ coeff * (n+1)^degree

namespace Bound

def fixed (k : ℕ) : Bound :=
  ⟨fun _ => k,k,0,monotone_const,fun n => by simp⟩

def input : Bound :=
  ⟨id,1,1,monotone_id,fun n => by simp⟩

def add (a b : Bound) : Bound where
  eval n := a.eval n + b.eval n
  coeff := a.coeff+b.coeff
  degree := max a.degree b.degree
  mono _ _ h := Nat.add_le_add (a.mono h) (b.mono h)
  le n := by
    rw [Nat.add_mul]
    exact Nat.add_le_add ((a.le n).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _))))
      ((b.le n).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _))))

def mul (a b : Bound) : Bound where
  eval n := a.eval n * b.eval n
  coeff := a.coeff*b.coeff
  degree := a.degree+b.degree
  mono _ _ h := Nat.mul_le_mul (a.mono h) (b.mono h)
  le n := by
    rw [pow_add, mul_mul_mul_comm]
    exact Nat.mul_le_mul (a.le n) (b.le n)

instance : Add Bound := ⟨add⟩
instance : Mul Bound := ⟨mul⟩
instance (n : ℕ) : OfNat Bound n := ⟨fixed n⟩

def power (a : Bound) (k : ℕ) : Bound where
  eval n := (a.eval n)^k
  coeff := a.coeff^k
  degree := a.degree*k
  mono _ _ h := Nat.pow_le_pow_left (a.mono h) k
  le n := by
    rw [pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (a.le n) k

def after (a b : Bound) : Bound where
  eval n := a.eval (b.eval n)
  coeff := a.coeff*(b.coeff+1)^a.degree
  degree := b.degree*a.degree
  mono := a.mono.comp b.mono
  le n := by
    have h : b.eval n + 1 ≤ (b.coeff+1)*(n+1)^b.degree := by
      rw [Nat.succ_mul]
      exact Nat.add_le_add (b.le n) (Nat.one_le_pow _ _ (Nat.succ_pos n))
    refine (a.le _).trans ?_
    rw [pow_mul,mul_assoc,← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
end Bound

abbrev Bits := List Bool
abbrev Map := Bits → Bits × ℕ

structure Reduction (P Q : Bits → Prop) (f : Map) where
  size : Bound
  cost : Bound
  correct : ∀ x, P x ↔ Q (f x).1
  length_le : ∀ x, (f x).1.length ≤ size.eval x.length
  cost_le : ∀ x, (f x).2 ≤ cost.eval x.length

def chain (f g : Map) (x : Bits) : Bits × ℕ :=
  let a := f x
  let b := g a.1
  (b.1,a.2+b.2)

namespace Reduction
variable {P Q R : Bits → Prop} {f g : Map}

def trans (a : Reduction P Q f) (b : Reduction Q R g) : Reduction P R (chain f g) where
  size := b.size.after a.size
  cost := a.cost + b.cost.after a.size
  correct x := (a.correct x).trans (b.correct _)
  length_le x := (b.length_le _).trans (b.size.mono (a.length_le x))
  cost_le x := Nat.add_le_add (a.cost_le x) ((b.cost_le _).trans (b.cost.mono (a.length_le x)))

/-- Charge the transformation and the target verifier, plus one visit
per certificate bit up to the target cap. Truncate even on oversized
certificates since NPMember gives soundness only within that cap. -/
theorem pullback (a : Reduction P Q f) (h : ETR.NPMember Q List.length) :
    ETR.NPMember P List.length := by
  obtain ⟨V,c,d,ok,work⟩ := h
  let limit (y : Bits) := c*(y.length+1)^d
  let cap := Bound.fixed c * (a.size + 1).power d
  let total := a.cost + cap + cap
  have lim (x : Bits) : limit (f x).1 ≤ cap.eval x.length :=
    Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right (a.length_le x) 1) d)
  let check (x w : Bits) :=
    let y := f x
    let k := limit y.1
    let v := V y.1 (w.take k)
    (v.1,y.2 + k + v.2)
  refine ⟨check,total.coeff,total.degree,?_,?_⟩
  · intro x
    rw [a.correct,ok]
    constructor
    · rintro ⟨w,hw,yes⟩
      have small : cap.eval x.length ≤ total.eval x.length := Nat.le_add_left _ _
      refine ⟨w,hw.trans ((lim x).trans (small.trans (total.le _))),?_⟩
      change (V (f x).1 (w.take (limit (f x).1))).1 = true
      rw [List.take_of_length_le hw]
      exact yes
    · rintro ⟨w,_,yes⟩
      exact ⟨w.take (limit (f x).1),List.length_take_le _ _,yes⟩
  · intro x w
    apply le_trans _ (total.le _)
    exact Nat.add_le_add (Nat.add_le_add (a.cost_le x) (lim x))
      ((work (f x).1 (w.take (limit (f x).1))).trans (lim x))

end Reduction
end MRCN.Charge
