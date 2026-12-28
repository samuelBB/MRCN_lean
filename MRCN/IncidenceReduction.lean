import MRCN.IncidenceOutput

/-! Executable weighted reduction for finite, uniquely keyed signed incidences. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace MRCN.Incidence.Compute
open Weighted Finset
open scoped Classical

theorem Encoding.bounded_of {I V : Type} [Fintype I] [Fintype V] {W : I → MRCN.Row V}
    {o : Output} (p : Encoding W o) (width : ∀ i, (W i).R.card ≤ 12)
    (occ : ∀ v, (∑ i, Split.tick (v ∈ (W i).R)) ≤ 9) : o.Bounded := by
  refine ⟨p.valid,uniformFee W,p.simple_output,?_,?_,?_⟩
  · intro v
    obtain ⟨x,rfl⟩ := p.vertex.surjective v
    rw [p.degree_eq]
    rcases x with v | ⟨i, (_ | _) | s⟩
    · rw [deg_wit]
      have := occ v
      omega
    · rw [deg_center]
      have := width i
      omega
    · rw [deg_leaf]
      decide
    · exact (deg_port W i s).trans (by have := width i; omega)
  · have N := Fintype.card_congr p.vertex
    rw [vertices] at N
    have ncard : Fintype.card o.Vertex = o.vertices := Fintype.card_fin _
    rw [ncard] at N
    have S : (∑ i, (W i).R.card) ≤ 12 * Fintype.card I := by
      simpa [mul_comm] using sum_le_card_nsmul univ (fun i => (W i).R.card) 12 (fun i _ => width i)
    have t : 4 * (∑ i, (W i).R.card) + 3 * Fintype.card I ≤ 51 * o.vertices := by omega
    have h := Nat.pow_le_pow_left t 2
    rw [mul_pow] at h
    unfold uniformFee
    omega
  · intro j
    obtain ⟨e,rfl⟩ := p.edge.surjective j
    rw [p.weight]
    refine ⟨(compact W (fun _ => uniformFee W) (fun _ => uniform_ok W)).2.1 e,?_⟩
    rcases e with i | ⟨i, (_ | s) | _⟩
    · exact Or.inl rfl
    · exact Or.inr (by simp [weights,rate])
    · right
      change (W i).R.card + 1 ≤ 13
      have := width i
      omega
    · exact Or.inr (by simp [weights,rate])

open Bounded
section
variable {I V : Type} [Fintype I] [Fintype V] (R : I → Finset V) (pos : I → V → Bool)
    (a : Use R ≃ Bounded.Node R pos)

theorem witness_count {m : ℕ} (tn : Bounded.Test R ≃ Fin m) :
    Fintype.card (Wit R pos) = Fintype.card V + 4 * Fintype.card I + 36*m := by
  rw [card_wit,Fintype.card_congr tn,Fintype.card_fin]

theorem ordered_occ (base : ∀ u, (a u).1 = pt R pos u) (v : Wit R pos) :
    (∑ r, Split.tick (v ∈ (orderedRow R pos a r).R)) ≤ 9 := by
  have h := occ_le_with R pos a a.symm a.symm_apply_apply v
  rw [occWith, card_eq_sum_ones, sum_filter] at h
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl
  intro r _
  simp only [Split.tick,reader_mem R pos a base]

theorem layout_reduction (D : Input) (wf : D.WellFormed)
    (base : ∀ u, (a u).1 = pt R pos u)
    (l : Layout (orderedRow R pos a) (table D) (baseCount D + 9*(uses D).length)) :
    (compile D).Bounded ∧ ((compile D).Attains ↔ Orig R pos) := by
  have width (r : Bounded.Row R pos) : (orderedRow R pos a r).R.card ≤ 12 := by
    have h := table_width D _ (List.getElem_mem (l.row r).isLt)
    rwa [l.read,List.length_map,l.size] at h
  obtain ⟨p⟩ := layout_encodes wf l
  exact ⟨p.bounded_of width (ordered_occ R pos a base),
    p.attains_iff.trans (ordered_feasible R pos a base)⟩

end

variable (D : Input) (R : Line D → Finset (Point D)) (pos : Line D → Point D → Bool)
    (a : Use R ≃ Bounded.Node R pos)

theorem ordered_layout (tn : Bounded.Test R ≃ Fin (tests D).length)
    (counts : ∀ x, cnt R pos x = (fiber (uses D) (baseLabel D x)).length)
    (base : ∀ u, (a u).1 = pt R pos u)
    (order : ∀ t k, chainIndex R pos (uses D) (baseLabel D) counts (a (t,k)) =
      4 * (tn t).val + k.val) :
    Nonempty (Layout (orderedRow R pos a) (table D) (baseCount D + 9*(uses D).length)) := by
  obtain ⟨rn,hr⟩ := row_positions R pos D (baseLabel D) counts tn a order
  let f := chainWitness R pos (uses D) (baseLabel D) counts (baseCount D)
  have hf : Function.Injective f := chainWitness_injective R pos D _ counts
    (baseLabel_injective D) (baseLabel_bound D)
  have bound (w) : f w < baseCount D + 9*(uses D).length := by
    rcases w with x | ⟨n,j,c⟩
    · exact (baseLabel_bound D x).trans_le (Nat.le_add_right _ _)
    · have h := (List.getElem?_eq_some_iff.mp
        (chainIndex_spec R pos (uses D) (baseLabel D) counts n).1).choose
      simp only [f,chainWitness,corner]
      omega
  let vn : Wit R pos ≃ Fin (baseCount D + 9*(uses D).length) :=
    Equiv.ofBijective (fun v => ⟨f v,bound v⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun _ _ he => hf (congrArg Fin.val he),by
          rw [witness_count R pos tn,use_count,baseCount]
          simp only [Line,Point,Fintype.card_fin]
          omega⟩)
  refine ⟨⟨rn,vn,readerList R pos a,readerList_length R pos a,readerList_all R pos a,?_⟩⟩
  intro r
  rw [hr]
  exact (readerList_map R pos a base r f).symm

theorem presented_reduction (wf : D.WellFormed) (h : Presents D R pos) :
    (compile D).Bounded ∧ ((compile D).Attains ↔ Orig R pos) := by
  obtain ⟨idx,lookup⟩ := presents_index D R pos h
  have labels := useIndex_labels D R pos idx lookup
  have hb := baseLabel_injective D
  have counts := chain_counts R pos (uses D) (baseLabel D) _ labels hb
  obtain ⟨assign,ha⟩ := ordered_nodes R pos (uses D) (baseLabel D) counts _ labels hb
  have base := fun u => (ha u).1
  obtain ⟨l⟩ := ordered_layout D R pos assign (testIndex D R idx) counts base
    (fun t k => (ha (t,k)).2.trans (useIndex_layout D R idx t k))
  exact layout_reduction R pos assign D wf base l

theorem compile_reduction (wf : D.WellFormed) (unique : D.UniqueKeys) :
    (compile D).Bounded ∧ ((compile D).Attains ↔ D.Realizable) := by
  have h := input_presents D wf unique
  obtain ⟨bounded,attains⟩ := presented_reduction D _ _ wf h
  exact ⟨bounded,attains.trans ((presented_table_iff D _ _ h).symm.trans (input_table_iff D wf unique))⟩

theorem charged_reduction (wf : D.WellFormed) (unique : D.UniqueKeys) :
    let t := D.lines + D.signs.length
    (compileCharged D).1.Bounded ∧ ((compileCharged D).1.Attains ↔ D.Realizable) ∧
      (compileCharged D).2 ≤ 4*t*(4*t*(4*t+4)+3) + 30*(D.witnesses+855*t+1) := by
  obtain ⟨bounded,attains⟩ := compile_reduction D wf unique
  rw [compileCharged_spec]
  exact ⟨bounded,attains,steps_le D⟩

end MRCN.Incidence.Compute
