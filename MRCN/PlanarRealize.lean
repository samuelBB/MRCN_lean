import MRCN.PlanarRelabel

/-! # Realizing the displayed count on the original finite vertex set -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Planar.Bundle
open Red Finset
open scoped Classical
variable {r : ℕ} (K : ℕ) (arcs : List (Fin r × Fin r))

def width := na K arcs + nb r K + Ln arcs + r + 1

def slot (v : V) := seg r v * width K arcs + idx r v

theorem idx_lt (v : V) (h : Red.Valid K arcs v) : idx r v < width K arcs := by
  cases v <;> simp only [Red.Valid,idx,width] at h ⊢ <;> (try split) <;> omega

theorem slot_lt {v w : V} (hv : Red.Valid K arcs v) (hw : Red.Valid K arcs w) :
    slot K arcs v < slot K arcs w ↔ lt r v w := by
  have next (u t : V) (hx : Red.Valid K arcs u) (h : seg r u < seg r t) :
      slot K arcs u < slot K arcs t := by
    have le := Nat.mul_le_mul_right (width K arcs) (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at le
    have := idx_lt K arcs u hx
    unfold slot
    omega
  rcases lt_trichotomy (seg r v) (seg r w) with h|h|h
  · exact iff_of_true (next v w hv h) (.inl h)
  · simp [slot,lt,h]
  · exact iff_of_false (next w v hw h).not_gt (by unfold lt; omega)

theorem slot_inj {v w : V} (hv : Red.Valid K arcs v) (hw : Red.Valid K arcs w)
    (eq : slot K arcs v = slot K arcs w) : v = w := by
  have a := (slot_lt K arcs hv hw).not.mp (by omega)
  have b := (slot_lt K arcs hw hv).not.mp (by omega)
  unfold lt at a b
  exact key_inj r v w (by omega) (by omega)

def finiteSlot (v : Vx K arcs) : Fin (8 * width K arcs) :=
  ⟨slot K arcs v.val, by
    have small : seg r v.val < 8 := by cases v.val <;> simp [seg] <;> split <;> decide
    have le := Nat.mul_le_mul_right (width K arcs) (Nat.succ_le_of_lt small)
    rw [Nat.succ_mul] at le
    have := idx_lt K arcs _ v.property
    unfold slot
    omega⟩

instance vertexFintype : Fintype (Vx K arcs) :=
  Fintype.ofInjective (finiteSlot K arcs) (fun v w eq =>
    Subtype.ext (slot_inj K arcs v.property w.property (congrArg Fin.val eq)))

theorem slot_cross (e f : V × V) (he : Red.Valid K arcs e.1 ∧ Red.Valid K arcs e.2)
    (hf : Red.Valid K arcs f.1 ∧ Red.Valid K arcs f.2) :
    hit (slot K arcs) e f = if Cross r e f then 1 else 0 := by
  have same {v w} (hv : Red.Valid K arcs v) (hw : Red.Valid K arcs w) :
      v ≠ w ↔ slot K arcs v ≠ slot K arcs w :=
    not_congr ⟨congrArg _,slot_inj K arcs hv hw⟩
  have test (a b c d : ℕ) :
      Split.crossRanks a b c d = true ↔ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
        (((a < c ∧ c < b) ∨ (b < c ∧ c < a)) ↔ ¬((a < d ∧ d < b) ∨ (b < d ∧ d < a))) := by
    simp only [Split.crossRanks,Bool.and_eq_true,Bool.or_eq_true,Split.ccwRanks,decide_eq_true_eq]
    omega
  have iff : Split.crossRanks (slot K arcs e.1) (slot K arcs e.2)
      (slot K arcs f.1) (slot K arcs f.2) = true ↔ Cross r e f := by
    rw [test,Cross,same he.1 hf.1,same he.1 hf.2,same he.2 hf.1,same he.2 hf.2]
    simp only [btw,← slot_lt K arcs he.1 hf.1,← slot_lt K arcs he.2 hf.1,
      ← slot_lt K arcs hf.1 he.1,← slot_lt K arcs hf.1 he.2,← slot_lt K arcs he.1 hf.2,
      ← slot_lt K arcs he.2 hf.2,← slot_lt K arcs hf.2 he.1,← slot_lt K arcs hf.2 he.2]
  unfold hit
  rw [← iff]
  cases Split.crossRanks _ _ _ _ <;> simp

theorem rename_valid (σ : Equiv.Perm (Fin r)) (τ : Equiv.Perm (Fin (nb r K)))
    (v : V) (h : Red.Valid K arcs v) : Red.Valid K arcs (renameVertex σ τ v) := by
  cases v <;> simp only [renameVertex,Red.Valid] at h ⊢ <;> try assumption
  · unfold extend
    split <;> omega
  · exact extend_le σ _ h

private theorem reindex {I : Type} [Fintype I] (p : Equiv.Perm I) (f : V → V)
    (a b : I → V × V) (eq : ∀ i, Prod.map f f (a i) = b (p i))
    (valid : ∀ i, Red.Valid K arcs (f (a i).1) ∧ Red.Valid K arcs (f (a i).2)) :
    (∑ i, ∑ j, hit (slot K arcs ∘ f) (a i) (a j)) =
      ∑ i, ∑ j, if Cross r (b i) (b j) then 1 else 0 := by
  let c := fun i j => if Cross r (b i) (b j) then 1 else 0
  rw [← Equiv.sum_comp p (fun i => ∑ j, c i j)]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp p (c (p i))]
  refine sum_congr rfl fun j _ => ?_
  unfold c
  rw [← eq,← eq]
  exact slot_cross K arcs (Prod.map f f (a i)) (Prod.map f f (a j)) (valid i) (valid j)

/-- Realization as injective ranks on all valid vertices, including isolates. -/
theorem display_ranks (loop : ∀ a ∈ arcs, a.1 ≠ a.2) (kp : 0 < K) (σ : Equiv.Perm (Fin r)) :
    ∃ ρ : V → ℕ, Function.Injective (fun v : Vx K arcs => ρ v.val) ∧
      graphScore arcs K ρ = ordered K arcs σ := by
  obtain ⟨τ,hτ⟩ := symbol_blocks kp σ
  obtain ⟨p,hp⟩ := rename_edges σ arcs τ hτ
  let f := renameVertex σ τ
  have valid := rename_valid K arcs σ τ
  refine ⟨slot K arcs ∘ f,fun v w eq => Subtype.ext (rename_inj σ τ
    (slot_inj K arcs (valid _ v.property) (valid _ w.property) eq)),?_⟩
  exact reindex K arcs p f (eds K arcs) (ends (bA K arcs) (bB r K) (pos arcs σ)) hp
    (fun i => ⟨valid _ (eds_valid K arcs loop i).1,valid _ (eds_valid K arcs loop i).2⟩)

end MRCN.Planar.Bundle
