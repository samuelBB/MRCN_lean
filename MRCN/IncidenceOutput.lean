import MRCN.IncidenceEdges

/-! Interpret the compiler output directly on its finite vertex and edge indices. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Incidence.Compute
open Weighted
open scoped Classical

namespace Output
variable (o : Output)
abbrev Vertex := Fin o.vertices
abbrev Index := Fin o.edges.length

def Valid : Prop := ∀ e ∈ o.edges, e.1 < o.vertices ∧ e.2.1 < o.vertices
def ends (h : o.Valid) (i : o.Index) : o.Vertex × o.Vertex :=
  let e := o.edges[i.val]
  let ok := h e (List.getElem_mem i.isLt)
  (⟨e.1,ok.1⟩,⟨e.2.1,ok.2⟩)

def weight (i : o.Index) := o.edges[i.val].2.2

def Attains : Prop :=
  ∃ (h : o.Valid) (d : o.Vertex → Pt), Graph.gp d ∧
    (o.twiceCutoff : ℝ) ≤ 2 * Weighted.score (o.ends h) o.weight d

def Bounded : Prop :=
  ∃ (h : o.Valid) (w : ℕ), Graph.Simple (o.ends h) ∧
    (∀ v, Split.degree (o.ends h) v ≤ 18) ∧ w ≤ 2601 * o.vertices^2 + 1 ∧
    ∀ i, 0 < o.weight i ∧ (o.weight i = w ∨ o.weight i ≤ 13)
end Output

variable {I V : Type} [Fintype I] [Fintype V] {W : I → MRCN.Row V} {o : Output}

/-- A complete relabelling of the weighted gadget, including edge multiplicity. -/
structure Encoding (W : I → MRCN.Row V) (o : Output) where
  valid : o.Valid
  vertex : Weighted.Node I V ≃ o.Vertex
  edge : Label W ≃ o.Index
  ends : ∀ x, o.ends valid (edge x) = Prod.map vertex vertex (graph W x)
  weight : ∀ x, o.weight (edge x) = weights W (fun _ => uniformFee W) x
  cutoff : (o.twiceCutoff : ℝ) = 2 * reference W (fun _ => uniformFee W)

theorem layout_encodes {D : Input} (wf : D.WellFormed)
    (l : Layout W (table D) (baseCount D + 9*(uses D).length)) :
    Nonempty (Encoding W (compile D)) := by
  obtain ⟨e,he⟩ := l.edge_positions
  have h : (compile D).Valid := endpoints_bounded D wf
  refine ⟨⟨h,l.vertexEquiv,e,?_,?_,l.cutoff_eq⟩⟩
  · intro x
    apply Prod.ext <;> apply Fin.ext
    · exact congrArg Prod.fst (he x)
    · exact congrArg (fun y : Edge => y.2.1) (he x)
  · intro x
    exact congrArg (fun y : Edge => y.2.2) (he x)

private theorem gp_pull {X Y : Type} (e : X ≃ Y) (d : Y → Pt) (h : Graph.gp d) :
    Graph.gp (d ∘ e) :=
  ⟨h.1.comp e.injective,fun _ _ _ ij jk ik => h.2 _ _ _
    (e.injective.ne ij) (e.injective.ne jk) (e.injective.ne ik)⟩

namespace Encoding
variable (p : Encoding W o)

omit [Fintype V] in
theorem score_eq (d : o.Vertex → Pt) :
    Weighted.score (o.ends p.valid) o.weight d =
      Weighted.score (graph W) (weights W (fun _ => uniformFee W)) (d ∘ p.vertex) := by
  unfold Weighted.score
  rw [← Equiv.sum_comp p.edge]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp p.edge]
  simp only [p.ends,p.weight,Prod.map_fst,Prod.map_snd,Function.comp_apply]

include p in
theorem attains_iff : o.Attains ↔ Feasible W := by
  have c := (compact W (fun _ => uniformFee W) (fun _ => uniform_ok W)).2.2.2.2
  rw [c]
  constructor
  · rintro ⟨h,d,gp,sc⟩
    rw [p.cutoff,show h = p.valid from rfl,p.score_eq] at sc
    exact ⟨_,gp_pull p.vertex d gp,by linarith⟩
  · rintro ⟨d,gp,sc⟩
    refine ⟨p.valid,d ∘ p.vertex.symm,gp_pull _ _ gp,?_⟩
    rw [p.cutoff,p.score_eq,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]
    linarith

omit [Fintype V] in
theorem simple_output : Graph.Simple (o.ends p.valid) := by
  have s := Weighted.simple W
  constructor
  · intro i
    obtain ⟨x,rfl⟩ := p.edge.surjective i
    rw [p.ends]
    exact p.vertex.injective.ne (s.1 x)
  constructor
  · intro i j he
    obtain ⟨x,rfl⟩ := p.edge.surjective i
    obtain ⟨y,rfl⟩ := p.edge.surjective j
    rw [p.ends,p.ends] at he
    exact congrArg p.edge (s.2.1 (Prod.ext (p.vertex.injective (congrArg Prod.fst he))
      (p.vertex.injective (congrArg Prod.snd he))))
  · intro i j he
    obtain ⟨x,rfl⟩ := p.edge.surjective i
    obtain ⟨y,rfl⟩ := p.edge.surjective j
    rw [p.ends,p.ends] at he
    exact s.2.2 x y (Prod.ext (p.vertex.injective (congrArg Prod.fst he))
      (p.vertex.injective (congrArg Prod.snd he)))

omit [Fintype V] in
theorem degree_eq (v : Weighted.Node I V) :
    Split.degree (o.ends p.valid) (p.vertex v) = Split.degree (graph W) v := by
  unfold Split.degree
  rw [← Equiv.sum_comp p.edge]
  simp [Split.touches,p.ends]

end Encoding
end MRCN.Incidence.Compute
