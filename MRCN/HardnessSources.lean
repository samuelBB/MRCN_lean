import MRCN.RecoversHardness
import MRCN.Star
import MRCN.CutRounding
import MRCN.AllCubic

/-! # Source conventions for the hardness reductions

Compare the local crossing orders, the full affine sign set and the raw
commutation-class predicate on the same input. The MaxCut lemmas choose
constants before the graph and keep the scaling independent of graph size.
No external complexity classification is assumed here.
-/
set_option autoImplicit false
noncomputable section
namespace MRCN.ETR
open Arrangement Arrangement.Sweep Arrangement.Sweep.Raw Finset
variable {n : ℕ} (D : Diagram n)

/-- A generic sweep of straight lines preserves the order at the left
and the list of labels encountered along each wire. -/
def LocalStretch : Prop :=
  ∃ (L : Lines n) (G : L.Generic), D.initial = (Lines.diagram G).initial ∧
    ∀ i, loc D.initial D.word i = loc (Lines.diagram G).initial (Lines.diagram G).word i

/-- Equality of the entire set of strict affine sign vectors. The marking
chooses the positive side separately on each labeled wire. -/
def CellStretch (top : Fin n → Bool) : Prop :=
  ∃ F : Fin n → _root_.MRCN.Form, patterns (table (D.wiring top)) = cells F univ plane

theorem stretchable_cells (top : Fin n → Bool) : Stretchable D ↔ CellStretch D top := by
  constructor
  · rintro ⟨E,hi,hw,⟨S⟩⟩
    have p : (tableL D).1.Perm (tableL E).1 := by
      show (initialRows (ranks D.initial) n ++ (emitL (ranks D.initial) D.word).1).Perm
        (initialRows (ranks E.initial) n ++ (emitL (ranks E.initial) E.word).1)
      rw [← hi]
      exact (words_perm hw _).append_left _
    exact ⟨S.form top,(patterns_eq p top).trans
      ((complete (E.wiring top)).exact_cells (S.realizes top))⟩
  · rintro ⟨F,h⟩
    exact recovers D top ⟨F,((complete (D.wiring top)).projective F).1
      ((fits_iff _ _).2 (by rw [h]))⟩

theorem stretchable_local : Stretchable D ↔ LocalStretch D := by
  constructor
  · intro h
    obtain ⟨F,e⟩ := (stretchable_cells D (fun _ => true)).1 h
    obtain ⟨R⟩ := Fit.nonempty (D := D) (top := fun _ => true) (F := F) ((fits_iff _ _).2 (by rw [e]))
    exact R.generic_sequences
  · rintro ⟨L,G,hi,hl⟩
    refine ⟨_,hi,comm_of_loc _ _ D.initial ?_,⟨Lines.stretch G⟩⟩
    exact fun i => by simpa only [← hi] using hl i

theorem red_local [NeZero n] (top : Fin n → Bool) :
    LocalStretch D ↔ MRCN (red D top) :=
  (stretchable_local D).symm.trans (red_correct' D top)

theorem red_cells [NeZero n] (top : Fin n → Bool) :
    CellStretch D top ↔ MRCN (red D top) :=
  (stretchable_cells D top).symm.trans (red_correct' D top)

end MRCN.ETR

namespace MRCN.Split

/-- For a fixed relative gap v ≤ (1-δ)u, either a NO instance is impossible
by the half-cut bound or the absolute gap meets Chain.all_sizes. -/
theorem cubic_gap_scale {δ : ℝ} (pos : 0 < δ) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ {V I : Type} [Fintype V] [Fintype I] (G : I → Pair V),
      (∀ i, (G i).1 ≠ (G i).2) → ∀ u v : ℝ, v ≤ (1-δ)*u →
      0 ≤ u → (v < (mc G : ℝ) ∧ 2*v < Fintype.card I) ∨
        (k:ℝ)*v + Fintype.card I ≤ k*u := by
  classical
  obtain ⟨k,hk⟩ := exists_nat_gt (2 / δ)
  have kpos : 0 < (k:ℝ) := lt_trans (by positivity) hk
  refine ⟨k,by exact_mod_cast kpos,?_⟩
  intro V I _ _ G loop u v hv hu
  by_cases small : 2*v < Fintype.card I
  · have half : (Fintype.card I : ℝ) ≤ 2 * mc G := by
      exact_mod_cast Ascent.half_cut G loop
    exact .inl ⟨by linarith,small⟩
  right
  have vu : v ≤ u := by nlinarith
  have a := mul_le_mul_of_nonneg_right ((div_lt_iff₀ pos).1 hk).le hu
  have b := mul_le_mul_of_nonneg_left hv kpos.le
  linarith

/-- A single star multiplier and rational cutoff work for all graphs and
positive integer output scales of a separated MaxCut gap. -/
theorem star_gap_scale {ρ h l : ℝ} (pos : 0 ≤ ρ) (gap : l < ρ*h) :
    ∃ (L : ℕ) (b : ℚ), 0 < L ∧
      ∀ {V I : Type} [Fintype V] [Fintype I] (G : I → Pair V) (Q : ℕ), 0 < Q →
      let t := L * (independent G + 1)
      ∀ (M : Model (Nodes V 1 t)) (v : ℝ),
        ρ*opt M (star G t) ≤ v ∧ v ≤ opt M (star G t) →
        (h*Q ≤ mc G → (b:ℝ) < v/(t*(Q:ℝ))) ∧
        ((mc G:ℝ) ≤ l*Q → v/(t*(Q:ℝ)) < b) := by
  obtain ⟨L,hL⟩ := exists_nat_gt (1 / (ρ*h-l))
  have d := sub_pos.mpr gap
  have p : 0 < (L:ℝ) := lt_trans (by positivity) hL
  have e : l + 1/(L:ℝ) < ρ*h := by
    have a := (div_lt_iff₀ d).1 hL
    rw [← lt_sub_iff_add_lt', div_lt_iff₀ p]
    linarith
  obtain ⟨b,lo,hi⟩ := exists_rat_btwn e
  have pp : 0 < L := by exact_mod_cast p
  refine ⟨L,b,pp,?_⟩
  intro V I _ _ G Q q t M v report
  have qq : (1:ℝ) ≤ Q := by exact_mod_cast q
  obtain ⟨yes,no⟩ := star_report G t M (h := h) (l := l) pp qq pos rfl report
  exact ⟨fun a => hi.trans_le (yes a),fun a => (no a).trans lo⟩

end MRCN.Split
