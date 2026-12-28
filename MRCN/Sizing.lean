import MRCN.Mass
set_option autoImplicit false
noncomputable section
namespace MRCN.Size
open Bypass Finset Real
variable {I V : Type} [Fintype I] (W : I → Row V) (owner : I → Option ℕ) (h : ℕ)

def request (B : ℝ) (h : ℕ) (j : Option ℕ) := 32*B*cost h j / 2^h
def width (a : ℕ) (t : ℝ) : ℕ := max (8*a) (2+⌈√t⌉₊)

/-- The inner ceiling in the paper can be dropped exactly. -/
theorem round_once (t : ℝ) : ⌈√(⌈t⌉₊:ℝ)⌉₊ = ⌈√t⌉₊ := by
  have e (n : ℕ) : ⌈√(⌈t⌉₊:ℝ)⌉₊ ≤ n ↔ ⌈√t⌉₊ ≤ n := by
    rw [Nat.ceil_le,Nat.ceil_le,Real.sqrt_le_iff,Real.sqrt_le_iff,
      ← Nat.cast_pow, Nat.cast_le,Nat.ceil_le]
  exact le_antisymm ((e _).mpr le_rfl) ((e _).mp le_rfl)

def Sized := ∀ i, (W i).k + 2 =
  width (W i).R.card (request (budget (readers W)) h (owner i))

structure Counts (W : I → Row V) (owner : I → Option ℕ) (h : ℕ) : Prop where
  loads : Loads owner h
  rows : 2^h ≤ (Fintype.card I:ℝ)
  upper : (Fintype.card I:ℝ) ≤ 10000*2^h
  lo : 2^h ≤ readers W
  hi : readers W ≤ 10000*2^h
  widths : Sized W owner h

variable {W owner h}
theorem widths {a k : ℕ} {t : ℝ} (e : k+2 = width a t) :
    8*(a:ℝ) ≤ q k ∧ √t ≤ (k:ℝ) ∧ q k ≤ 8*a+3+√t := by
  have g : q k = max (8*(a:ℝ)) (2+(⌈√t⌉₊:ℝ)) := by
    unfold q
    unfold width at e
    exact_mod_cast e
  rw [g]
  refine ⟨le_max_left _ _,?_,max_le (by linarith [sqrt_nonneg t]) ?_⟩
  · have u := (le_max_right _ _).trans_eq g.symm
    unfold q at u
    linarith [Nat.le_ceil (√t)]
  · linarith [Nat.ceil_lt_add_one (sqrt_nonneg t),Nat.cast_nonneg (α:=ℝ) a]

theorem budget_range (c : Counts W owner h) :
    ((2:ℝ)^h)^2 ≤ budget (readers W) ∧ budget (readers W) ≤ 300000000*((2:ℝ)^h)^2 := by
  have a := leaf h
  unfold budget
  rw [sq]
  constructor
  · exact mul_le_mul (by linarith [c.lo]) c.lo (by positivity) (by linarith [c.lo])
  · have e := mul_le_mul (show 2*readers W+1 ≤ 30000*2^h by linarith [c.hi])
      c.hi (readers_nn W) (by positivity)
    linarith only [e]

theorem request_low (c : Counts W owner h) (j : Option ℕ) :
    (2:ℝ)^h ≤ request (budget (readers W)) h j := by
  rw [request,le_div_iff₀ (by positivity : (0:ℝ)<2^h)]
  have e := (budget_range c).1
  linarith only [e,sq_nonneg ((2:ℝ)^h),le_mul_of_one_le_right
    (sq_nonneg ((2:ℝ)^h) |>.trans e) (base h j)]

theorem charged_price (c : Counts W owner h) : Priced W h owner (budget (readers W)) := by
  have hb := (show (0:ℝ) < (2^h)^2 by positivity).trans_le (budget_range c).1
  have hi (i) : 32*budget (readers W)*cost h (owner i) ≤ ((W i).k:ℝ)^2 * 2^h :=
    (div_le_iff₀ (by positivity : (0:ℝ)<2^h)).mp
      (sqrt_le_iff.mp (widths (c.widths i)).2.1).2
  constructor
  · intro i e
    have u := hi i
    rw [e,cost] at u
    apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℝ) ≤ 2^h)
    linarith only [u,mul_pos hb (by positivity : (0:ℝ)<2^h),
      mul_nonneg (mul_pos hb (by positivity : (0:ℝ)<2^h)).le (Nat.cast_nonneg (α:=ℝ) h)]
  · intro i v e
    have u := hi i
    rw [e,cost,mul_comm _ ((2:ℝ)^h)] at u
    exact u

theorem width_upper (c : Counts W owner h) (i : I) :
    q (W i).k ≤ 8*((W i).R.card:ℝ)+3+100000*√((2:ℝ)^h)*√(cost h (owner i)) := by
  have nn := zero_le_one.trans (base h (owner i))
  apply (widths (c.widths i)).2.2.trans
  apply add_le_add le_rfl
  rw [sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,mul_pow,sq_sqrt nn,sq_sqrt (by positivity),request,div_le_iff₀ (by positivity)]
  have t := mul_le_mul_of_nonneg_right (budget_range c).2 nn
  linarith only [t,mul_nonneg (sq_nonneg ((2:ℝ)^h)) nn]
end MRCN.Size
