import MRCN.SerialSize
import MRCN.WiringReduction

/-!
# The crossing threshold on the numbered graph

The straight optimum is invariant under renaming vertices and reindexing
edges (`opt_straight_equiv`). A well-formed encoded input determines a graph
`Input.graph` on its listed vertices, indexed by edge positions. For a raw
diagram the numbering gives a vertex bijection and the edge list a label
bijection (`graph_eq`), so the numbered graph has the same straight optimum
as the bipolarized graph (`opt_input`). The crossing threshold and the
reduction with its explicit recovery hypothesis therefore hold verbatim for
the encoded input (`threshold_input`, `reduction_input`).
-/

set_option autoImplicit false
noncomputable section
namespace MRCN.Arrangement.Serial
open Finset Sweep Sweep.Raw Split Split.Encoded

theorem score_comp {X I J : Type} [Fintype I] [Fintype J] (G : I → Pair X) (τ : J ≃ I)
    (R : Test X) : Split.score (fun j => G (τ j)) R = Split.score G R := by
  unfold Split.score Split.pairs Split.tally
  congr 1
  exact Fintype.sum_equiv τ _ _ fun j => Fintype.sum_equiv τ _ _ fun j' => rfl

/-- Renaming vertices and reindexing edges preserves the Split.straight optimum. -/
theorem opt_straight_equiv {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    (G : I → Pair X) (σ : X ≃ Y) (τ : J ≃ I) :
    Split.opt Split.straight (fun j => (σ (G (τ j)).1, σ (G (τ j)).2)) = Split.opt Split.straight G := by
  unfold Split.opt
  rw [Fintype.card_congr τ]
  congr 1
  funext k
  apply propext
  constructor
  · rintro ⟨R, ⟨d, -, rfl⟩, h⟩
    refine ⟨Split.geom (d ∘ σ), ⟨d ∘ σ, trivial, rfl⟩, ?_⟩
    rw [← h, ← score_comp G τ]
    rfl
  · rintro ⟨R, ⟨d, -, rfl⟩, h⟩
    refine ⟨Split.geom (d ∘ σ.symm), ⟨d ∘ σ.symm, trivial, rfl⟩, ?_⟩
    rw [← h, ← score_comp G τ]
    unfold Split.score
    congr 1
    funext i j
    simp only [Split.geom, Function.comp_apply, Equiv.symm_apply_apply]

/-- Every listed edge end is a listed vertex. -/
def Wf (g : Input) : Prop := ∀ e ∈ g.edges, e.1 ∈ g.vertices ∧ e.2 ∈ g.vertices

/-- The graph of a well-formed input: listed vertices, edges by position. -/
def graph (g : Input) (h : Wf g) : Fin g.edges.length → Pair {x // x ∈ g.vertices.toFinset} :=
  fun j => (⟨(g.edges[j.1]'j.2).1, List.mem_toFinset.2 (h _ (List.getElem_mem j.2)).1⟩,
    ⟨(g.edges[j.1]'j.2).2, List.mem_toFinset.2 (h _ (List.getElem_mem j.2)).2⟩)

variable {n : ℕ} (D : Diagram n) (top : Fin n → Bool)

theorem wf_input : Wf (input D) := by
  intro e he
  obtain ⟨-, lt⟩ := input_lt D
  have hv : (input D).vertices = List.range (input D).vertices.length := by
    show List.range _ = List.range (List.range _).length
    rw [List.length_range]
  rw [hv, List.mem_range, List.mem_range]
  exact lt e he

/-- The bipolarized graph of a raw diagram. -/
abbrev bip := rows (table (D.wiring top)) (upper n)

/-- Vertex numbering of the bipolarized graph, onto the listed vertices. -/
def vEquiv : Graph.Vertex (bip D top) ≃ {x // x ∈ (input D).vertices.toFinset} :=
  Equiv.ofBijective
    (fun x => ⟨vnum (table (D.wiring top)) (upper n) (cellNum n) (Equiv.refl _) x, by
      rw [(input_spec D top).1]
      exact mem_image_of_mem _ (mem_univ _)⟩)
    ⟨fun x y h => vnum_injective _ _ _ _ (congrArg Subtype.val h), fun y => by
      have hy : y.1 ∈ univ.image
          (vnum (table (D.wiring top)) (upper n) (cellNum n) (Equiv.refl (Fin n))) := by
        rw [← (input_spec D top).1]
        exact y.2
      obtain ⟨x, -, hx⟩ := mem_image.1 hy
      exact ⟨x, Subtype.ext hx⟩⟩

theorem enum_injective :
    Function.Injective (enum (table (D.wiring top)) (upper n) (cellNum n) (Equiv.refl (Fin n))) := by
  intro a b h
  have inj := vnum_injective (table (D.wiring top)) (upper n) (cellNum n) (Equiv.refl (Fin n))
  apply (Graph.simple (bip D top) (.inr true) (.inr false) (by simp)).2.1
  exact Prod.ext (inj (congrArg Prod.fst h)) (inj (congrArg Prod.snd h))

/-- Edge label at a list position. -/
def lab (j : Fin (input D).edges.length) : Graph.Label (bip D top) :=
  Classical.choose (((input_spec D top).2.1 _).1 (List.getElem_mem j.2))

theorem lab_spec (j : Fin (input D).edges.length) :
    enum (table (D.wiring top)) (upper n) (cellNum n) (Equiv.refl (Fin n)) (lab D top j) =
      (input D).edges[j.1]'j.2 :=
  Classical.choose_spec (((input_spec D top).2.1 _).1 (List.getElem_mem j.2))

/-- List positions correspond bijectively to edge labels. -/
def eEquiv : Fin (input D).edges.length ≃ Graph.Label (bip D top) :=
  Equiv.ofBijective (lab D top) ((Fintype.bijective_iff_surjective_and_card _).2
    ⟨fun ℓ => by
      obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 (((input_spec D top).2.1 _).2 ⟨ℓ, rfl⟩)
      exact ⟨⟨j, hj⟩, enum_injective D top ((lab_spec D top ⟨j, hj⟩).trans e)⟩,
     by rw [Fintype.card_fin]; exact (input_spec D top).2.2⟩)

theorem graph_eq (j : Fin (input D).edges.length) :
    graph (input D) (wf_input D) j =
      (vEquiv D top (Graph.ends (bip D top) (.inr true) (.inr false) (eEquiv D top j)).1,
       vEquiv D top (Graph.ends (bip D top) (.inr true) (.inr false) (eEquiv D top j)).2) := by
  have s := lab_spec D top j
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · exact (congrArg Prod.fst s).symm
  · exact (congrArg Prod.snd s).symm

/-- The numbered graph has the Split.straight optimum of the bipolarized graph. -/
theorem opt_input :
    Split.opt Split.straight (graph (input D) (wf_input D)) =
      Split.opt Split.straight (Graph.ends (bip D top) (.inr true) (.inr false)) := by
  rw [show graph (input D) (wf_input D) = _ from funext (graph_eq D top)]
  exact opt_straight_equiv _ (vEquiv D top) (eEquiv D top)

theorem threshold_input [NeZero n] {D' : Diagram n} (hi : D.initial = D'.initial)
    (hw : Relation.ReflTransGen FarSwap D.word D'.word) (S : Stretch D') :
    target (bip D top) ≤ (Split.opt Split.straight (graph (input D) (wf_input D)) : ℝ) := by
  rw [opt_input D top]
  exact threshold_of_equiv hi hw S top

/-- The reduction stated on the encoded input, with the recovery hypothesis. -/
theorem reduction_input [NeZero n] (rec : Recovers D top) :
    (∃ D' : Diagram n, D.initial = D'.initial ∧
      Relation.ReflTransGen FarSwap D.word D'.word ∧ Nonempty (Stretch D')) ↔
    target (bip D top) ≤ (Split.opt Split.straight (graph (input D) (wf_input D)) : ℝ) := by
  rw [opt_input D top]
  exact reduction_iff D top rec

end MRCN.Arrangement.Serial
