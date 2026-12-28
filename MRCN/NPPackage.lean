import MRCN.OrderVerifier
import MRCN.ETRPackage

/-!
# NP membership packaged (Corollary 3.3)

`NPMember P size`: a verifier on bit-list certificates returns a verdict and
a declared unit-step count. Certificates of polynomial length suffice, the
step count is polynomial, and `P a` holds exactly when some such certificate
is accepted. As with `ETRMember`, the class is relative to the declared cost
model: here it is the verifier's tuple-visit count `OrderVerifier.visits`.
`CertTape` gives the versions on Turing machines.

The instance is `(n, m, G, k)` with `G : Fin m → Pair (Fin n)`, a graph
with vertices `0, …, n-1`. Its size is `n + m + log₂ k`.
* `pmrcn_np`: the abstract-order-type threshold `k ≤ opt abstractOrders G` is
  in NP, with certificate length `n³` and step count `n³ + n⁴ + n⁵ + m²`.
* `pmrcn_np_drawing`: the same verifier decides the pseudolinear drawing
  threshold for an arc model `allowed`, under the representation inputs of
  `OrderVerifier.drawing_iff`. `CurveLanguage` has the version for
  drawings in the disk, without such inputs.
-/

set_option autoImplicit false
noncomputable section
namespace MRCN.ETR
open Split Split.OrderVerifier

/-- NP relative to a declared step count. -/
def NPMember {α : Type} (P : α → Prop) (size : α → ℕ) : Prop :=
  ∃ V : α → List Bool → Bool × ℕ, ∃ c d : ℕ,
    (∀ a, P a ↔ ∃ w : List Bool, w.length ≤ c * (size a + 1) ^ d ∧ (V a w).1 = true) ∧
    ∀ a w, (V a w).2 ≤ c * (size a + 1) ^ d

/-- A threshold instance on vertices `0, …, n-1`. -/
abbrev Inst := (n : ℕ) × (m : ℕ) × (Fin m → Pair (Fin n)) × ℕ

def asize (a : Inst) : ℕ := a.1 + a.2.1 + Nat.log 2 a.2.2.2

/-- The abstract-order-type (pseudolinear) threshold. -/
def PMRCN (a : Inst) : Prop := a.2.2.2 ≤ opt abstractOrders a.2.2.1

def toBits {n : ℕ} (w : List Bool) : Bits n := fun i => w.getD i false

def verifier (a : Inst) (w : List Bool) : Bool × ℕ := run a.2.2.1 a.2.2.2 (toBits w)

theorem toBits_ofFn {n : ℕ} (s : Bits n) : toBits (List.ofFn s) = s := by
  funext i
  simp [toBits, List.getD_eq_getElem?_getD]

theorem pow_le_bound (x s j : ℕ) (hx : x ≤ s) (hj : j ≤ 5) : x ^ j ≤ (s + 1) ^ 5 :=
  (Nat.pow_le_pow_left (by omega) j).trans (Nat.pow_le_pow_right (by omega) hj)

/-- Corollary 3.3 for the abstract-order-type threshold. -/
theorem pmrcn_np : NPMember PMRCN asize := by
  refine ⟨verifier, 4, 5, fun a => ?_, fun a w => ?_⟩
  · obtain ⟨n, m, G, k⟩ := a
    simp only [PMRCN, verifier]
    rw [← correct]
    constructor
    · rintro ⟨s, hs⟩
      refine ⟨List.ofFn s, ?_, by rw [toBits_ofFn]; exact hs⟩
      rw [List.length_ofFn]
      have := pow_le_bound n (asize ⟨n, m, G, k⟩) 3 (by simp [asize]; omega) (by omega)
      omega
    · rintro ⟨w, _, hw⟩
      exact ⟨_, hw⟩
  · obtain ⟨n, m, G, k⟩ := a
    simp only [verifier, visits]
    have hn : n ≤ asize ⟨n, m, G, k⟩ := by simp [asize]; omega
    have hm : m ≤ asize ⟨n, m, G, k⟩ := by simp [asize]; omega
    have := pow_le_bound n _ 3 hn (by omega)
    have := pow_le_bound n _ 4 hn (by omega)
    have := pow_le_bound n _ 5 hn (by omega)
    have := pow_le_bound m _ 2 hm (by omega)
    omega

/-- The pseudolinear drawing threshold, decided by the same verifier, under
the representation inputs of `drawing_iff`. -/
theorem pmrcn_np_drawing {Q : Type} {n m : ℕ} (G : Fin m → Pair (Fin n)) (k : ℕ)
    (allowed : (Fin m → unitInterval → Q) → Prop)
    (exists_small : n < 3 → ∃ a, allowed a)
    (forward : 3 ≤ n → ∀ t : Turns (Fin n), t.Acyclic → Pseudolinear.Represents G allowed t)
    (backward : 3 ≤ n → ∀ a, allowed a → Pseudolinear.Completes G a) :
    (∃ w : List Bool, w.length ≤ n ^ 3 ∧ (verifier ⟨n, m, G, k⟩ w).1 = true) ↔
      ∃ a, allowed a ∧ (k : ℝ) ≤ Pseudolinear.arcTotal G a (fun _ => 1) := by
  rw [← drawing_iff G k allowed exists_small forward backward]
  constructor
  · rintro ⟨w, _, hw⟩
    exact ⟨_, hw⟩
  · rintro ⟨s, hs⟩
    exact ⟨List.ofFn s, by simp, by simp only [verifier]; rw [toBits_ofFn]; exact hs⟩

end MRCN.ETR
