import Mathlib.Logic.Equiv.Basic

/-!
# Adjacent swaps of a raw wiring diagram

A raw wiring diagram on `n` wires is an initial rank map (wire ↦ position)
followed by a list of adjacent exchanges at positions `k, k+1`. This module
proves the adjacent-swap lemma: one exchange reverses exactly the pair of
wires occupying positions `k, k+1` and preserves the relative order of every
other pair. Iterating, a pair keeps its initial order through any run of
exchanges that never hits it (`run_keep`), and a pair hit exactly once ends
reversed (`run_once`). These supply the `earlier` and `swapped` fields of
`Sweep.Wiring` once events are enumerated.
-/

set_option autoImplicit false
namespace MRCN.Arrangement.Sweep.Raw

/-- Adjacent positions `k, k+1` among `n` wires. -/
abbrev Pos (n : ℕ) := {k : ℕ // k + 1 < n}

variable {n : ℕ}

def Pos.lo (k : Pos n) : Fin n := ⟨k.1, by omega⟩
def Pos.hi (k : Pos n) : Fin n := ⟨k.1 + 1, k.2⟩

/-- Rank snapshot after exchanging the wires at positions `k` and `k+1`. -/
def step (σ : Fin n ≃ Fin n) (k : Pos n) : Fin n ≃ Fin n :=
  σ.trans (Equiv.swap k.lo k.hi)

/-- Wire `i` occupies position `k` and wire `j` the position directly above. -/
def Hits (σ : Fin n ≃ Fin n) (k : Pos n) (i j : Fin n) : Prop :=
  (σ i).val = k.1 ∧ (σ j).val = k.1 + 1

theorem step_val (σ : Fin n ≃ Fin n) (k : Pos n) (i : Fin n) :
    ((step σ k i).val = k.1 + 1 ∧ (σ i).val = k.1) ∨
    ((step σ k i).val = k.1 ∧ (σ i).val = k.1 + 1) ∨
    ((step σ k i).val = (σ i).val ∧ (σ i).val ≠ k.1 ∧ (σ i).val ≠ k.1 + 1) := by
  have lo : k.lo.val = k.1 := rfl
  have hi : k.hi.val = k.1 + 1 := rfl
  have e : step σ k i = Equiv.swap k.lo k.hi (σ i) := rfl
  rw [e, Equiv.swap_apply_def]
  by_cases a : σ i = k.lo
  · rw [if_pos a]
    rw [Fin.ext_iff] at a
    omega
  · rw [if_neg a]
    rw [Fin.ext_iff] at a
    by_cases b : σ i = k.hi
    · rw [if_pos b]
      rw [Fin.ext_iff] at b
      omega
    · rw [if_neg b]
      rw [Fin.ext_iff] at b
      omega

/-- The exchanged pair trades positions. -/
theorem step_hit {σ : Fin n ≃ Fin n} {k : Pos n} {i j : Fin n} (h : Hits σ k i j) :
    (step σ k i).val = (σ j).val ∧ (step σ k j).val = (σ i).val := by
  unfold Hits at h
  rcases step_val σ k i with a|a|a <;> rcases step_val σ k j with b|b|b <;> omega

/-- Adjacent-swap lemma, reversal: the exchanged pair changes order. -/
theorem step_flip {σ : Fin n ≃ Fin n} {k : Pos n} {i j : Fin n} (h : Hits σ k i j) :
    σ i < σ j ∧ step σ k j < step σ k i := by
  have s := step_hit h
  unfold Hits at h
  rw [Fin.lt_def, Fin.lt_def]
  omega

/-- Adjacent-swap lemma, preservation: every other pair keeps its order. -/
theorem step_keep {σ : Fin n ≃ Fin n} {k : Pos n} {i j : Fin n}
    (h₁ : ¬Hits σ k i j) (h₂ : ¬Hits σ k j i) :
    step σ k i < step σ k j ↔ σ i < σ j := by
  unfold Hits at h₁ h₂
  rw [Fin.lt_def, Fin.lt_def]
  rcases step_val σ k i with a|a|a <;> rcases step_val σ k j with b|b|b <;>
    constructor <;> intro <;> omega

/-- Rank snapshot after a list of exchanges. -/
def run : (Fin n ≃ Fin n) → List (Pos n) → Fin n ≃ Fin n
  | σ, [] => σ
  | σ, k :: ks => run (step σ k) ks

theorem run_nil (σ : Fin n ≃ Fin n) : run σ [] = σ := rfl

theorem run_cons (σ : Fin n ≃ Fin n) (k : Pos n) (ks : List (Pos n)) :
    run σ (k :: ks) = run (step σ k) ks := rfl

theorem run_append : ∀ (σ : Fin n ≃ Fin n) (ks ls : List (Pos n)),
    run σ (ks ++ ls) = run (run σ ks) ls
  | _, [], _ => rfl
  | σ, k :: ks, ls => by
    rw [List.cons_append, run_cons, run_cons]
    exact run_append (step σ k) ks ls

/-- No exchange in the list, applied to the current snapshot, hits the pair. -/
def Avoids (i j : Fin n) : (Fin n ≃ Fin n) → List (Pos n) → Prop
  | _, [] => True
  | σ, k :: ks => ¬Hits σ k i j ∧ ¬Hits σ k j i ∧ Avoids i j (step σ k) ks

theorem avoids_comm {i j : Fin n} : ∀ {σ : Fin n ≃ Fin n} {ks : List (Pos n)},
    Avoids i j σ ks → Avoids j i σ ks
  | _, [], _ => trivial
  | _, _ :: _, ⟨h₁, h₂, h⟩ => ⟨h₂, h₁, avoids_comm h⟩

/-- A pair never exchanged keeps its initial order. -/
theorem run_keep {i j : Fin n} : ∀ {σ : Fin n ≃ Fin n} {ks : List (Pos n)},
    Avoids i j σ ks → (run σ ks i < run σ ks j ↔ σ i < σ j)
  | _, [], _ => Iff.rfl
  | _, _ :: _, ⟨h₁, h₂, h⟩ => (run_keep h).trans (step_keep h₁ h₂)

/-- A pair exchanged exactly once ends in the reverse of its initial order. -/
theorem run_once {σ : Fin n ≃ Fin n} {pre post : List (Pos n)} {k : Pos n} {i j : Fin n}
    (h₁ : Avoids i j σ pre)
    (hit : Hits (run σ pre) k i j ∨ Hits (run σ pre) k j i)
    (h₂ : Avoids i j (step (run σ pre) k) post) :
    run σ (pre ++ k :: post) i < run σ (pre ++ k :: post) j ↔ σ j < σ i := by
  rw [run_append, run_cons, run_keep h₂, ← run_keep (avoids_comm h₁), Fin.lt_def, Fin.lt_def]
  rcases hit with h|h
  · have s := step_hit h
    unfold Hits at h
    constructor <;> intro <;> omega
  · have s := step_hit h
    unfold Hits at h
    constructor <;> intro <;> omega

end MRCN.Arrangement.Sweep.Raw
