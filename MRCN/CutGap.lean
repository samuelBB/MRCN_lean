import MRCN.Separator
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace MRCN.Split.Band

theorem pair_bound {n b : ℕ} (h : n ≤ b) : 2*choose2 n ≤ b*b :=
  (Nat.mul_div_le _ _).trans (Nat.mul_le_mul h ((Nat.sub_le _ _).trans h))

def blocks (k m : ℕ) := 6*k*m+1
def width (k m : ℕ) := 3*blocks k m-1

theorem params {k m : ℕ} (hk : 1 ≤ k) (hm : 40*k ≤ m) :
    3 ≤ blocks k m ∧ width k m = 18*k*m+2 ∧
    6*width k m + 8*m + 1 ≤ 4*m*m ∧ 4*m + width k m + 2 ≤ 24*k*m := by
  have e : m ≤ k*m := by simpa using Nat.mul_le_mul_right m hk
  have z := Nat.mul_le_mul_right m hm
  have f : 40*(k*m) ≤ m*m := by simpa only [Nat.mul_assoc] using z
  have a : 3 ≤ blocks k m := by unfold blocks;rw [Nat.mul_assoc];omega
  have b : width k m = 18*k*m+2 := by
    unfold width blocks
    simp only [Nat.mul_assoc]
    omega
  refine ⟨a,b,?_⟩
  rw [b]
  simp only [Nat.mul_assoc]
  omega

def cutoff (t f v : ℕ) := choose2 t + t*v + choose2 f + 2*(f+t) + 1

/-- An input gap of at least m/k gives a margin of six m², even after
charging all possibly favorable source and connector pairs on the NO side. -/
theorem margin {k m f u v x : ℕ} (hk : 1 ≤ k) (hm : 40*k ≤ m) (hf : f ≤ 4*m)
    (gap : k*v + m ≤ k*u)
    (lo : 3*(choose2 (width k m) + width k m*u) + 2 ≤ 3*x + 10*width k m) :
    cutoff (width k m) f v + 6*m*m ≤ x := by
  obtain ⟨_,r,c,_⟩ := params hk hm
  have p := pair_bound hf
  have a := Nat.mul_le_mul_left (18*m) gap
  have b : v ≤ u := le_of_mul_le_mul_left (by exact (Nat.le_add_right _ _).trans gap) hk
  have e : width k m*v + 18*m*m ≤ width k m*u := by
    rw [r]
    linarith only [a,b]
  unfold cutoff
  have z : 2*choose2 f ≤ 16*m*m := by linarith only [p]
  linarith only [lo,e,hf,c,z,Nat.zero_le (width k m)]
end MRCN.Split.Band
