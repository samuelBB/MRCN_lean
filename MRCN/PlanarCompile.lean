import MRCN.PlanarVerify
import MRCN.WireCache

/-! # Evaluating the cutoff by bundle sizes
Red.const_eq removes the two quadratic path-pair enumerations.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace MRCN.Planar.Numbered
open Red Split Pseudolinear Finset
open Bundle (multiplier cutoff)
variable {r : ℕ} (K : ℕ) (arcs : List (Fin r × Fin r)) (loop : ∀ a ∈ arcs, a.1 ≠ a.2)

def pairsOf (n : ℕ) := n * (n-1) / 2

theorem pairsOf_eq (n : ℕ) : pairsOf n = n.choose 2 := (Nat.choose_two_right n).symm

def bundleConstant :=
  let A := na K arcs
  let B := nb r K
  let L := Ln arcs
  let h := arcs.length
  let full :=
    2 * (pairsOf A + K * (S arcs + 1) * (K * S arcs)) + A*A +
    2 * (pairsOf B + K * (r + 1) * (K * r)) + B*B +
    8 * (A*B) + 2 * (L*A) + 2 * (L*B) +
    2 * ∑ i ∈ range L, th K arcs i + 4 * h * (r*B) +
    2 * (pairsOf (2*h) * pairsOf r + h * pairsOf r)
  full - (K * (S arcs + 1) * (K * (S arcs + 1)) +
    ∑ i ∈ range L, K * (L-i) * (K * (L-i))) -
    (r * (K*K) + K * (r + 1) * (K * (r + 1))) -
    4 * h * ∑ p : Fin r, K * (p.val + 1)

include loop in
theorem bundleConstant_eq (pos : 0 < K) : bundleConstant K arcs = Const K arcs := by
  unfold bundleConstant
  simp only [pairsOf_eq]
  rw [← const_eq K arcs pos loop]
  omega

def compile (k : ℕ) : ETR.Inst :=
  let t := multiplier arcs
  ⟨vertices t arcs,edges t arcs,output t arcs loop,
    (bundleConstant t arcs + 2 * arcs.length + 1 - 4*k) / 2⟩

theorem compile_eq (k : ℕ) : compile arcs loop k = reduce arcs loop k := by
  unfold compile
  dsimp only
  rw [bundleConstant_eq (multiplier arcs) arcs loop (Nat.succ_pos _)]
  rfl

theorem compile_iff (k : ℕ) :
    Wire.problem (compile arcs loop k) ↔
      ∃ F : Finset (Fin arcs.length), F.card ≤ k ∧ Acyc (keep arcs F) := by
  rw [compile_eq]
  exact (decisions arcs loop k).2.2.2

theorem compile_certificate (k : ℕ) :
    let a := compile arcs loop k
    (∃ w : List Bool, w.length ≤ Wire.width a.1 ∧
      (Wire.cached a.2.2.1 a.2.2.2 w).1 = true) ↔
      ∃ F : Finset (Fin arcs.length), F.card ≤ k ∧ Acyc (keep arcs F) := by
  rw [compile_eq]
  simp only [Wire.cached_eq]
  exact certificate arcs loop k

end MRCN.Planar.Numbered
