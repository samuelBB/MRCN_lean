import MRCN.IntegerGuides
set_option autoImplicit false
noncomputable section
namespace MRCN.Expansion
open Lattice
variable {I V : Type} [Fintype I] {H : ℕ}

def Site (H : ℕ) (p : Pt) := Integral p ∧ Box (10000*(H:ℝ)^6) p

def LargeSite (H : ℕ) (p : Pt) := Integral p ∧ Box (100000*(H:ℝ)^6) p

theorem Site.large {p : Pt} (e : Site H p) : LargeSite H p := by
  have v : 10000*(H:ℝ)^6 ≤ 100000*(H:ℝ)^6 := by gcongr;norm_num
  exact ⟨e.1,e.2.1.trans v,e.2.2.trans v⟩

theorem grow {p q : Pt} (a : Site H p) (b : Site H q) : LargeSite H (Weighted.longer p q) := by
  constructor
  · obtain ⟨i,j,e⟩ := a.1
    obtain ⟨k,l,f⟩ := b.1
    exact ⟨2*k-i,2*l-j,by simp [Weighted.longer,e,f]⟩
  · have bound {x y : ℝ} (u : |x| ≤ 10000*(H:ℝ)^6) (v : |y| ≤ 10000*(H:ℝ)^6) :
        |2*y-x| ≤ 100000*(H:ℝ)^6 := by
      rw [abs_le] at *
      constructor <;> linarith
    exact ⟨bound a.2.1 b.2.1,bound a.2.2 b.2.2⟩

theorem zs (H : ℕ) : Z (S H) := ⟨8*H,by simp [S]⟩

namespace Chart
variable (C : Chart I V H)
theorem witness_ok (v : V) : Site H (C.witness v) := by
  obtain ⟨a,b,c,d,e⟩ := C.powers
  constructor
  · obtain ⟨i,j,g⟩ := C.zw v
    unfold witness
    rw [g]
    exact integer_pair ⟨i,rfl⟩ ((zs _).mul ⟨j,rfl⟩)
  · simp only [Box,witness,abs_mul,abs_of_nonneg (show 0 ≤ S H by unfold S;positivity)]
    unfold S
    constructor <;> linarith [(C.bw v).1,mul_le_mul_of_nonneg_left (C.bw v).2
      (Nat.cast_nonneg (α:=ℝ) H)]

theorem sites (i : I) {x : ℝ} (hx : small H x) (ix : Z x) :
    Site H (C.left i x) ∧ Site H (C.right i x) := by
  have t : Z (T H) := ⟨512*(H:ℤ)^4,by simp [T]⟩
  have j : Z (J H i) := ⟨32*(H:ℤ)^2*tag i,by simp [J]⟩
  have s := zs H
  refine ⟨⟨integer_pair t.neg ((((t.neg.mul (s.mul (C.za i))).add (s.mul (C.zb i))).sub j).sub ix),?_⟩,
    ⟨integer_pair t ((((t.mul (s.mul (C.za i))).add (s.mul (C.zb i))).add j).sub ix),?_⟩⟩
  all_goals
    obtain ⟨a,b,c,d,e⟩ := C.powers
    have m : |T H*(S H*C.a i)| ≤ 4096*(H:ℝ)^6 := by
      rw [abs_mul,abs_mul,abs_of_pos C.ht,abs_of_nonneg (by unfold S; positivity : 0 ≤ S H)]
      calc
        _ ≤ T H*(S H*H) := by gcongr <;> first | exact C.ba i | exact C.ht.le | unfold S;positivity
        _ = _ := by unfold T S;ring
    have n : |S H*C.b i| ≤ 8*(H:ℝ)^2 := by
      rw [abs_mul,abs_of_nonneg (by unfold S; positivity : 0 ≤ S H)]
      unfold S
      linarith [mul_le_mul_of_nonneg_left (C.bb i) (Nat.cast_nonneg (α:=ℝ) H)]
    have r : T H ≤ 10000*(H:ℝ)^6 := by unfold T;linarith
    simp only [Box,left,right,abs_neg,abs_of_pos C.ht,neg_mul]
    refine ⟨r,abs_le.mpr ?_⟩
    constructor <;> linarith [abs_le.mp m,abs_le.mp n,abs_le.mp (C.jitter i),hx.1,hx.2]
end Chart

def bits (b L : ℕ) := 6+2*(17+6*b)+5*L

theorem finish {X : Type} [Fintype X] {b L : ℕ} (d : X → Pt) (big : 4 ≤ H)
    (size : H ≤ 2^b) (pos : 1 ≤ Fintype.card X) (np : Fintype.card X ≤ 2^L)
    (ok : ∀ u, LargeSite H (d u)) :
    ∃ y : X → Pt, Generic y ∧ (∀ i, Integral (y i)) ∧ Record.Grid y (bits b L) ∧
      ∀ (A : Type) [Fintype A] (G : A → X × X) (w : A → ℕ),
        Precision.crossings G d ≤ Precision.crossings G y ∧
        Weighted.score G w d ≤ Weighted.score G w y := by
  have hp : 100000*H^6 ≤ 2^(17+6*b) := by
    rw [pow_add,mul_comm 6 b,pow_mul]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left size _)
  have a : 0 < H := by omega
  apply grid_scores d (100000*H^6) _ _ (Nat.one_le_iff_ne_zero.mpr (by positivity)) hp pos np (fun i => (ok i).1)
  intro i
  push_cast
  exact (ok i).2
end MRCN.Expansion
