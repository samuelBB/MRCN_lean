import MRCN.SkipPrice
import MRCN.GridScores
set_option autoImplicit false
noncomputable section
namespace MRCN.Expansion
open Lattice Strip
variable {I V : Type} [Fintype I] {H : ℕ}

def Z (x : ℝ) := ∃ n : ℤ, x = n
theorem zn (n : ℕ) : Z (n:ℝ) := ⟨n,by simp⟩
theorem Z.add {x y : ℝ} (a : Z x) (b : Z y) : Z (x+y) := by
  obtain ⟨i,rfl⟩ := a;obtain ⟨j,rfl⟩ := b
  exact ⟨i+j,by simp⟩
theorem Z.sub {x y : ℝ} (a : Z x) (b : Z y) : Z (x-y) := by
  obtain ⟨i,rfl⟩ := a;obtain ⟨j,rfl⟩ := b
  exact ⟨i-j,by simp⟩
theorem Z.neg {x : ℝ} (a : Z x) : Z (-x) := by
  obtain ⟨i,rfl⟩ := a;exact ⟨-i,by simp⟩
theorem Z.mul {x y : ℝ} (a : Z x) (b : Z y) : Z (x*y) := by
  obtain ⟨i,rfl⟩ := a;obtain ⟨j,rfl⟩ := b
  exact ⟨i*j,by simp⟩
theorem Z.gap {x : ℝ} (a : Z x) (e : x ≠ 0) : 1 ≤ |x| := by
  obtain ⟨i,rfl⟩ := a
  exact Height.one (Int.cast_ne_zero.mp e)
theorem integer_pair {x y : ℝ} (a : Z x) (b : Z y) : Integral (x,y) := by
  obtain ⟨i,rfl⟩ := a;obtain ⟨j,rfl⟩ := b
  exact ⟨i,j,rfl⟩

/-- A bounded affine chart may have repeated points and repeated lines. -/
structure Chart (I V : Type) [Fintype I] (H : ℕ) where
  big : 4 ≤ H
  count : Fintype.card I ≤ H
  w : V → Pt
  a : I → ℝ
  b : I → ℝ
  zw : ∀ v, Integral (w v)
  za : ∀ i, Z (a i)
  zb : ∀ i, Z (b i)
  bw : ∀ v, Box H (w v)
  ba : ∀ i, |a i| ≤ H
  bb : ∀ i, |b i| ≤ H

def S (H : ℕ) : ℝ := 8*H
def T (H : ℕ) : ℝ := 512*(H:ℝ)^4
def J (H : ℕ) (i : I) : ℝ := 32*(H:ℝ)^2*tag i
def small (H : ℕ) (x : ℝ) := 1 ≤ x ∧ x ≤ H

namespace Chart
variable (C : Chart I V H)

def witness (v : V) : Pt := ((C.w v).1,S H*(C.w v).2)
def left (i : I) (x : ℝ) : Pt := (-T H,-T H*(S H*C.a i)+S H*C.b i-J H i-x)
def right (i : I) (y : ℝ) : Pt := (T H,T H*(S H*C.a i)+S H*C.b i+J H i-y)
def res (i : I) (v : V) := (C.w v).2-C.a i*(C.w v).1-C.b i

include C in
theorem powers : (1:ℝ) ≤ H ∧ (H:ℝ) ≤ (H:ℝ)^2 ∧ (H:ℝ)^2 ≤ (H:ℝ)^3 ∧
    (H:ℝ)^3 ≤ (H:ℝ)^4 ∧ (H:ℝ)^4 ≤ (H:ℝ)^6 := by
  have c : (1:ℝ) ≤ H := by exact_mod_cast (le_trans (by decide) C.big : 1 ≤ H)
  exact ⟨c,by simpa using pow_le_pow_right₀ c (show 1 ≤ 2 by decide),
    pow_le_pow_right₀ c (by decide),pow_le_pow_right₀ c (by decide),pow_le_pow_right₀ c (by decide)⟩

include C in
theorem ht : 0 < T H := by
  have h := C.powers.1
  unfold T;positivity

theorem inside (v : V) : Strip.inside (T H) (C.witness v) := by
  obtain ⟨a,b,c,d,_⟩ := C.powers
  exact abs_lt.mp ((C.bw v).1.trans_lt (by unfold T;linarith))

include C in
theorem jitter (i : I) : |J H i| ≤ 32*(H:ℝ)^3 := by
  have a : (tag i:ℝ) ≤ H := Nat.cast_le.mpr ((Fintype.equivFin I i).isLt.le.trans C.count)
  unfold J
  rw [abs_of_nonneg (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg (H:ℝ))]

theorem integral_res (i : I) (v : V) : Z (C.res i v) := by
  have a : Z (C.w v).1 ∧ Z (C.w v).2 := by
    obtain ⟨x,y,e⟩ := C.zw v
    rw [e];exact ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩
  exact (a.2.sub ((C.za i).mul a.1)).sub (C.zb i)
end Chart
end MRCN.Expansion
