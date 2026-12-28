import MRCN.DiskFolding
import MRCN.DiskOptimum
import MRCN.HardnessSources
import MRCN.NPPackage

/-! # Joint statements for Theorem 1.3 and Corollary 3.5

One finite reduction serves the convex, straight-line and pseudolinear
optima. The pseudolinear optimum is the abstract order type optimum, which
`Disk.optimum` attains by round disk drawings. Hardness of the source gap
problems is external, and no machine model is used here. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Split
open Finset
open scoped Classical

/-- The three drawing models of the paper. -/
inductive Kind
  | convex
  | straight
  | pseudolinear

namespace Kind
def model (κ : Kind) (X : Type) [Fintype X] : Model X :=
  match κ with
  | convex => Split.convex
  | straight => Split.straight
  | pseudolinear => abstractOrders

variable {X I : Type} [Fintype X] [Fintype I]

/-- The maximum crossing number of the graph in the model. -/
def best (κ : Kind) (G : I → Pair X) : ℕ := opt (κ.model X) G

theorem convex_le_straight (G : I → Pair X) : convex.best G ≤ straight.best G := by
  obtain ⟨_, ⟨d, _, rfl⟩, e⟩ := attained Split.convex G
  exact e.symm.le.trans (le_opt Split.straight G ⟨d, trivial, rfl⟩)

theorem straight_le_pseudolinear (G : I → Pair X) : straight.best G ≤ pseudolinear.best G := by
  show opt Split.straight G ≤ opt abstractOrders G
  rw [← real_eq_straight]
  obtain ⟨_, ⟨t, ac, _, rfl⟩, e⟩ := attained realOrders G
  exact e.symm.le.trans (le_opt abstractOrders G ⟨t, ac, trivial, rfl⟩)

/-- All three optima lie within a factor of two. -/
theorem pseudolinear_le_convex (G : I → Pair X) : pseudolinear.best G ≤ 2 * convex.best G := half_abstract G

/-- The pseudolinear value is attained and maximal over round disk drawings. -/
theorem disk {G : I → Pair X} (g : Graph.Simple G) :
    IsGreatest {v : ℝ | ∃ a, ∃ D : Pseudolinear.Disk.Drawing G a, D.total (fun _ => 1) = v}
      (pseudolinear.best G : ℝ) := Pseudolinear.Disk.optimum g
end Kind

/-! ## Corollary 3.5 -/

/-- For a fixed MaxCut gap with l < ρh, one multiplier and one rational cutoff
decide the promise from any ρ-approximate value of any of the three optima
of the graph with a disjoint star. -/
theorem approximation_gap {ρ h l : ℝ} (pos : 0 ≤ ρ) (gap : l < ρ*h) :
    ∃ (L : ℕ) (b : ℚ), 0 < L ∧
      ∀ {V I : Type} [Fintype V] [Fintype I] (G : I → Pair V), Graph.Simple G → ∀ Q : ℕ, 0 < Q →
      let t := L * (independent G + 1)
      Graph.Simple (star G t) ∧ ∀ (κ : Kind) (v : ℝ),
        ρ * κ.best (star G t) ≤ v → v ≤ κ.best (star G t) →
        (h*Q ≤ mc G → (b:ℝ) < v/(t*(Q:ℝ))) ∧ ((mc G:ℝ) ≤ l*Q → v/(t*(Q:ℝ)) < b) := by
  obtain ⟨L, b, hL, H⟩ := star_gap_scale pos gap
  refine ⟨L, b, hL, fun {V I} _ _ G g Q q => ⟨star_simple G _ g, fun κ v lo hi => ?_⟩⟩
  exact H G Q q (κ.model _) v ⟨lo, hi⟩

/-! ## Theorem 1.3 -/

section
variable {X I : Type} [Fintype X] [Fintype I]

/-- Connected simple cubic graphs. -/
def ConnectedCubic (G : I → Pair X) : Prop :=
  Graph.Simple G ∧ linked G ∧ ∀ x, degree G x = 3

/-- Connected simple graphs with two vertices of degree two and all others of
degree three. The last clause is 2-degeneracy. -/
def TwoShort (G : I → Pair X) : Prop :=
  Graph.Simple G ∧ linked G ∧
    (∃ a b, a ≠ b ∧ degree G a = 2 ∧ degree G b = 2 ∧ ∀ x, x ≠ a → x ≠ b → degree G x = 3) ∧ degTwo G

omit [Fintype X] in
theorem two_short_of_ends {G : I → Pair X} {p q : X} (ne : p ≠ q) (h : Band.endsOnly G p q) :
    ∃ a b, a ≠ b ∧ degree G a = 2 ∧ degree G b = 2 ∧ ∀ x, x ≠ a → x ≠ b → degree G x = 3 := by
  refine ⟨p, q, ne, ?_, ?_, fun x xp xq => ?_⟩
  · have := h p; rw [yes rfl, no (Ne.symm ne)] at this; omega
  · have := h q; rw [yes rfl, no ne] at this; omega
  · have := h x; rw [no (Ne.symm xp), no (Ne.symm xq)] at this; omega
end

open Chain Band in
/-- The cubic reduction for the three optima. The first output (d = 1) is
connected cubic and the second (d = 0) has exactly two vertices of degree
two. Both have linear size for fixed k, and share one integer cutoff. -/
theorem cubic_gap {V I : Type} [Fintype V] [Fintype I] {G : I → Pair V} (i : I) (g : Graph.Simple G)
    (cub : ∀ v, degree G v = 3) {k : ℕ} (hk : 1 ≤ k) {u v : ℝ} (hv : 0 ≤ v)
    (gap : (k:ℝ)*v + Fintype.card I ≤ k*u) :
    let A := build (copies G (40*k)) (first i hk)
    let m := Fintype.card (Fin (40*k) × I)
    let B := threshold k m A.size (40*k*⌊v⌋₊)
    let J := A.target hk (scale_size i k)
    ConnectedCubic (J 1) ∧ TwoShort (J 0) ∧
    Fintype.card (A.vertices k m) ≤ 1920*k*k*Fintype.card I ∧
    ∀ d, d ≤ 1 → Fintype.card (A.labels k m d) ≤ 960*k*k*Fintype.card I ∧ ∀ κ : Kind,
      (u ≤ mc G → B < κ.best (J d)) ∧ ((mc G:ℝ) ≤ v → κ.best (J d) ≤ B) ∧
      ∀ z : ℝ, ratio k * κ.best (J d) ≤ z → z ≤ κ.best (J d) →
        (u ≤ mc G → (B:ℝ) < z) ∧ ((mc G:ℝ) ≤ v → z ≤ B) := by
  intro A m B J
  obtain ⟨c1, c0, sv, rest⟩ := all_sizes G i g cub hk hv gap
  have ends : endsOnly (J 0) (.inl A.q) (right (params hk (scale_size i k)).1) := by
    obtain ⟨a, b, _⟩ := preprocess (copies G (40*k)) (first i hk) (copies_simple G _ g)
      fun a => (copies_degree G _ a).trans (cub a.2)
    exact (structure_both A.edges (params hk (scale_size i k)).1 A.p A.q a.simple b a.ends).2.2.2.1
  refine ⟨c1, ⟨c0.1, c0.2.1, two_short_of_ends Sum.inl_ne_inr ends, c0.2.2.1⟩, sv, fun d hd => ?_⟩
  obtain ⟨se, H⟩ := rest d hd
  refine ⟨se, fun κ => ?_⟩
  obtain ⟨yes, no, rep⟩ := H (κ.model _)
  refine ⟨fun h => ?_, no, rep⟩
  have mp : 0 < m := lt_of_lt_of_le (by omega) (scale_size i k)
  have : 0 < 6*m*m := by positivity
  exact lt_of_lt_of_le (Nat.lt_add_of_pos_right this) (yes h)

open Chain in
/-- A fixed accuracy ε decides any fixed relative MaxCut gap on cubic graphs
from an approximate value of any of the three optima, on either class. Thus an
approximation scheme for one of them would decide the gap problem. -/
theorem scheme_decides {δ : ℝ} (pos : 0 < δ) :
    ∃ (k : ℕ) (hk : 1 ≤ k) (ε : ℝ), 0 < ε ∧ ε < 1 ∧
      ∀ {V I : Type} [Fintype V] [Fintype I] {G : I → Pair V} (i : I), Graph.Simple G →
      (∀ v, degree G v = 3) → ∀ u v : ℝ, 0 ≤ v → v ≤ (1-δ)*u → 0 ≤ u →
      let A := build (copies G (40*k)) (first i hk)
      let m := Fintype.card (Fin (40*k) × I)
      let B := threshold k m A.size (40*k*⌊v⌋₊)
      let J := A.target hk (scale_size i k)
      ∀ d, d ≤ 1 → ∀ (κ : Kind) (z : ℝ), (1-ε) * κ.best (J d) ≤ z → z ≤ κ.best (J d) →
        (u ≤ mc G → 2*v < Fintype.card I ∨ (B:ℝ) < z) ∧
        ((mc G:ℝ) ≤ v → ¬(2*v < Fintype.card I ∨ (B:ℝ) < z)) := by
  obtain ⟨k, hk, H⟩ := cubic_gap_scale pos
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have kk : (1:ℝ) ≤ 49*(k:ℝ)*k := by nlinarith
  have kk' : (1:ℝ) < 49*(k:ℝ)*k := by nlinarith
  refine ⟨k, hk, 1/(49*(k:ℝ)*k), by positivity, (div_lt_one (by linarith)).mpr kk', ?_⟩
  intro V I _ _ G i g cub u v hv vu hu A m B J d hd κ z lo hi
  have half : (Fintype.card I : ℝ) ≤ 2 * mc G := by exact_mod_cast Ascent.half_cut G g.1
  by_cases small : 2*v < Fintype.card I
  · exact ⟨fun _ => .inl small, fun h => by linarith⟩
  have gap := (H G g.1 u v vu hu).resolve_left fun h => small h.2
  have r := ((cubic_gap i g cub hk hv gap).2.2.2 d hd).2 κ |>.2.2 z lo hi
  exact ⟨fun h => .inr (r.1 h), fun h => by
    rintro (a | a)
    · exact small a
    · exact (r.2 h).not_gt a⟩

end MRCN.Split
