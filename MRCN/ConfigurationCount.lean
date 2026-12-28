import MRCN.CurveConfiguration

/-! # The crossing count of a graph drawn in a generalized configuration
Two joining arcs with a common vertex do not meet again. So the number of
crossing edge pairs of a simple graph drawn with the joining arcs is its
count in the order type of the configuration.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk.Configuration
variable {X J : Type} (P : Configuration X J)

/-- Two curves of the configuration have at most one common point inside. -/
theorem single {k l : J} (ne : k ≠ l) {s s' t t' : Span}
    (h : (P.curve k).path (inn s) = (P.curve l).path (inn t))
    (h' : (P.curve k).path (inn s') = (P.curve l).path (inn t')) : s = s' := by
  rcases P.once k l ne with ⟨-, -, z, -, uniq⟩ | ⟨-, no⟩
  · have e := (uniq _ ⟨inn s, inn t, inn_interior s, inn_interior t, rfl, h.symm⟩).trans
      (uniq _ ⟨inn s', inn t', inn_interior s', inn_interior t', rfl, h'.symm⟩).symm
    exact inn_inj ((P.curve k).inj e)
  · exact (no _ _ (inn_interior s) (inn_interior t) h).elim

theorem end_point {a b v : X} (ab : a ≠ b) (hv : v = a ∨ v = b) :
    ∃ s, (P.curve (P.join a b)).path (inn s) = P.pt v ∧ ¬P.Between a b s := by
  rcases hv with rfl | rfl
  · exact ⟨_, P.through _ _ ab, fun h => h.elim (fun k => lt_irrefl _ k.1) fun k => lt_irrefl _ k.2⟩
  · refine ⟨P.param v a, ?_, fun h => h.elim (fun k => lt_irrefl _ k.2) fun k => lt_irrefl _ k.1⟩
    rw [← P.swap a v]
    exact P.through _ _ ab.symm

theorem join_ne {a b c d : X} (ab : a ≠ b) (cd : c ≠ d) (n1 : (a, b) ≠ (c, d))
    (n2 : (a, b) ≠ (d, c)) : P.join a b ≠ P.join c d := by
  intro h
  have hc := P.alone a b c ab ⟨inn (P.param c d), by rw [h]; exact P.through c d cd⟩
  have hd := P.alone a b d ab ⟨inn (P.param d c), by
    rw [h, ← P.swap c d]; exact P.through d c cd.symm⟩
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
  · exact cd rfl
  · exact n1 rfl
  · exact n2 rfl
  · exact cd rfl

/-- Joining arcs of different edges with a common vertex do not meet. -/
theorem adjacent {a b c d v : X} (ab : a ≠ b) (cd : c ≠ d) (n1 : (a, b) ≠ (c, d))
    (n2 : (a, b) ≠ (d, c)) (h1 : v = a ∨ v = b) (h2 : v = c ∨ v = d) : ¬P.Meet a b c d := by
  rintro ⟨s, t, hs, -, e⟩
  obtain ⟨s', es, out⟩ := P.end_point ab h1
  obtain ⟨t', et, -⟩ := P.end_point cd h2
  exact out (P.single (P.join_ne ab cd n1 n2) e (es.trans et.symm) ▸ hs)

/-- Lemma 3.2 with its count: one acyclic order type gives the crossings of
every simple graph drawn with the joining arcs. -/
theorem criterion_count [Fintype X] [Fintype J] :
    ∃ t : Turns X, t.Acyclic ∧
      (∀ a b c, [a, b, c].Nodup → (t.side a b c = true ↔ P.Left a b c)) ∧
      (∀ a b c d, [a, b, c, d].Nodup → (P.Meet a b c d ↔ t.cross (a, b) (c, d))) ∧
      ∀ (I : Type) [Fintype I] (G : I → Pair X), Graph.Simple G →
        pairs (fun i j => i ≠ j ∧ P.Meet (G i).1 (G i).2 (G j).1 (G j).2) = score G t.cross := by
  obtain ⟨t, ac, side, cross⟩ := P.criterion
  refine ⟨t, ac, side, cross, fun I _ G simple => ?_⟩
  unfold score
  refine congrArg pairs (funext fun i => funext fun j => propext ?_)
  by_cases ij : i = j
  · subst ij
    exact iff_of_false (fun h => h.1 rfl) fun h => (t.law.disjoint _ _ h).1 rfl
  rw [and_iff_right ij]
  have ne := simple.2.1.ne ij
  have sw := simple.2.2 i j
  by_cases nd : [(G i).1, (G i).2, (G j).1, (G j).2].Nodup
  · exact cross _ _ _ _ nd
  · have share : ∃ v, (v = (G i).1 ∨ v = (G i).2) ∧ (v = (G j).1 ∨ v = (G j).2) := by
      by_contra no
      push_neg at no
      apply nd
      have a := no (G i).1 (.inl rfl)
      have b := no (G i).2 (.inr rfl)
      simp [simple.1 i, simple.1 j, a.1, a.2, b.1, b.2]
    obtain ⟨v, h1, h2⟩ := share
    have m := P.adjacent (simple.1 i) (simple.1 j) ne sw h1 h2
    have c : ¬t.cross (G i) (G j) := fun h => nd h.1
    exact iff_of_false m c

end MRCN.Split.Pseudolinear.Disk.Configuration
