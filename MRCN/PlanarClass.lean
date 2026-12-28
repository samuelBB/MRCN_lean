import MRCN.PlanarProgram
import MRCN.CubicProgram

/-! # Theorem 3.7 on bit lists with its graph class

`planarCross` is the crossing threshold on simple connected bipartite planar
graphs of treedepth at most five and treewidth exactly two. The counted
program for feedback arc sets lands in this language whenever there is an arc.
Without arcs every budget is met, so nothing is lost for hardness. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Planar
open Split

/-- Adjacency in a graph given by its edges. -/
def joined {X I : Type} (G : I → Pair X) (u v : X) : Prop := ∃ i, G i = (u, v) ∨ G i = (v, u)

/-! ## Graph classes under renaming -/

section
variable {X Y : Type} {A : X → X → Prop} {B : Y → Y → Prop} (e : X ≃ Y) (h : ∀ u v, A u v ↔ B (e u) (e v))
include h

theorem Connected.rename (c : Connected A) : Connected B := by
  intro u v
  have := (c (e.symm u) (e.symm v)).lift e fun a b q => (h a b).mp q
  simpa using this

theorem Bipartite.rename (c : Bipartite A) : Bipartite B := by
  obtain ⟨f, p⟩ := c
  exact ⟨f ∘ e.symm, fun u v q => p _ _ ((h _ _).mpr (by simpa using q))⟩

theorem TreedepthLE.rename {k : ℕ} (c : TreedepthLE A k) : TreedepthLE B k := by
  obtain ⟨F⟩ := c
  have up {a b : X} (q : F.par b = some a) : ((F.par (e.symm (e b))).map e) = some (e a) := by simp [q]
  refine ⟨⟨fun y => (F.par (e.symm y)).map e, fun y => F.dep (e.symm y), fun v q => ?_, fun v u q => ?_,
    fun v => F.dep_le _, fun u v q => ?_⟩⟩
  · exact F.dep_root _ (by simpa using q)
  · obtain ⟨a, p, rfl⟩ := Option.map_eq_some_iff.mp q
    show F.dep _ = F.dep (e.symm (e a)) + 1
    rw [e.symm_apply_apply]
    exact F.dep_par _ _ p
  · rcases F.closure (e.symm u) (e.symm v) ((h _ _).mpr (by simpa using q)) with t | t
    · left
      have := t.lift (p := fun a b => (F.par (e.symm b)).map e = some a) e fun a b => up
      simpa using this
    · right
      have := t.lift (p := fun a b => (F.par (e.symm b)).map e = some a) e fun a b => up
      simpa using this

theorem TreewidthLE.rename {k : ℕ} (c : TreewidthLE A k) : TreewidthLE B k := by
  obtain ⟨F⟩ := c
  have mem (i) (y : Y) : y ∈ (F.bag i).map e.toEmbedding ↔ e.symm y ∈ F.bag i := by
    simp [Finset.mem_map_equiv]
  refine ⟨⟨F.ι, F.fin, F.T, fun i => (F.bag i).map e.toEmbedding, fun v => ?_, fun u v q => ?_, fun v i j hi hj => ?_,
    fun i => by rw [Finset.card_map]; exact F.width i⟩⟩
  · obtain ⟨i, p⟩ := F.cover_v (e.symm v)
    exact ⟨i, (mem i v).mpr p⟩
  · obtain ⟨i, p, r⟩ := F.cover_e (e.symm u) (e.symm v) ((h _ _).mpr (by simpa using q))
    exact ⟨i, (mem i u).mpr p, (mem i v).mpr r⟩
  · simp only [mem] at hi hj ⊢
    exact F.running _ i j hi hj

theorem StraightPlanar.rename (c : StraightPlanar ℝ A) : StraightPlanar ℝ B := by
  obtain ⟨F⟩ := c
  have back {u v : Y} (q : B u v) : A (e.symm u) (e.symm v) := (h _ _).mpr (by simpa using q)
  refine ⟨⟨fun y => F.pos (e.symm y), F.inj.comp e.symm.injective, fun u v w q s => ?_, fun u v u' v' z q q' s s' => ?_⟩⟩
  · simpa using F.vert _ _ _ (back q) s
  · rcases F.cross _ _ _ _ z (back q) (back q') s s' with t | t | ⟨w, a, b, c⟩
    · left; simpa using t
    · right; left; simpa using t
    · right; right
      exact ⟨e w, by simpa using a, by simpa [Equiv.eq_symm_apply] using b, by simpa [Equiv.eq_symm_apply] using c⟩
end

/-- The graph class of Theorem 3.7. -/
structure Shape {X I : Type} (G : I → Pair X) : Prop where
  simple : Graph.Simple G
  connected : Connected (joined G)
  bipartite : Bipartite (joined G)
  treedepth : TreedepthLE (joined G) 5
  treewidth : TreewidthLE (joined G) 2
  not_forest : ¬TreewidthLE (joined G) 1
  planar : StraightPlanar ℝ (joined G)

end MRCN.Planar

namespace MRCN.PlanarOut
open Planar Split StarOut DenseOut Charge

theorem listing_shape {r : ℕ} (arcs : List (Fin r × Fin r)) (loop : ∀ a ∈ arcs, a.1 ≠ a.2) (ne : arcs ≠ []) :
    let G := Numbered.output (Bundle.multiplier arcs) arcs loop
    Shape (table _ (listing G) (listing_lt G)) := by
  intro G
  obtain ⟨-, con, bip, td, tw, tw1, pl⟩ := Bundle.output_class arcs loop ne
  have h := serialized_adj (Bundle.multiplier arcs) arcs loop
  let l := Numbered.label (Bundle.multiplier arcs) arcs
  exact ⟨table_simple (listing_plain (Numbered.simple _ arcs loop)), con.rename l h, bip.rename l h, td.rename l h, tw.rename l h,
    fun t => tw1 (t.rename l.symm fun u v => by
      have q := h (l.symm u) (l.symm v)
      dsimp only at q
      rw [l.apply_symm_apply, l.apply_symm_apply] at q
      exact q.symm), pl.rename l h⟩

/-- The crossing threshold on the graphs of Theorem 3.7. -/
def planarCross (κ : Kind) (y : List Bool) : Prop := ∃ N K es, ∃ h : Plain N es, Shape (table N es h.1) ∧
  y = graphBits N K es ∧ K ≤ κ.best (table N es h.1)

theorem planar_cross {κ : Kind} {y : List Bool} (h : planarCross κ y) : crossLanguage κ y := by
  obtain ⟨N, K, es, p, -, e, le⟩ := h
  exact ⟨N, K, es, p, e, le⟩

/-- Feedback arc sets of digraphs with at least one arc. -/
def fasArcs (x : List Bool) : Prop := ∃ r k es, ∃ h : Digraph r es, es ≠ [] ∧ x = graphBits r k es ∧
  ∃ F : Finset (Fin (arcsOf r es h).length), F.card ≤ k ∧ Acyc (Red.keep (arcsOf r es h) F)

/-- Without arcs every budget is met. -/
theorem fas_empty {r k : ℕ} (h : Digraph r []) : fasLanguage (graphBits r k []) :=
  ⟨r, k, [], h, rfl, ∅, by simp, fun v t => by
    obtain ⟨w, ⟨i, -⟩, -⟩ := Relation.TransGen.head'_iff.mp t
    exact i.elim0⟩

theorem shaped (κ : Kind) {x : List Bool} (h : fasArcs x) : planarCross κ (translate x) := by
  obtain ⟨r, k, es, d, ne, rfl, sol⟩ := h
  have t := (translate_correct κ _).mp ⟨r, k, es, d, rfl, sol⟩
  rw [translate_value d] at t ⊢
  obtain ⟨N, K, es', p, e, le⟩ := t
  have sh := listing_shape (arcsOf r es d) (arcs_loop d) (by
    intro z; have := arcs_length d; rw [z] at this; exact ne (List.length_eq_zero_iff.mp this.symm))
  obtain ⟨rfl, rfl, rfl⟩ := graphBits_injective e
  exact ⟨_, _, _, p, sh, rfl, le⟩

/-- Theorem 3.7 on bit lists, with the graph class of the output. A yes
instance with an arc gives a yes instance in the class. Any other bit list is a
no instance or has no arcs. -/
def planarShape (κ : Kind) : Chain.Lists.GapReduction fasArcs (fun x => ¬fasLanguage x) (planarCross κ) program where
  size := sizePoly
  cost := costPoly
  yes x h := by rw [program_value]; exact shaped κ h
  no x h t := h ((translate_correct κ x).mpr (planar_cross (program_value x ▸ t)))
  length_le := program_size
  cost_le := program_cost

end MRCN.PlanarOut
