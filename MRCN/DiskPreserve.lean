import MRCN.DiskTurns

/-! # Retaining proper crossings
Compare a pair on a support with a pair leaving it. The time inequalities
are strict for every nonincident point off that support, so tie resolution
does not affect the two sign differences at an interior crossing.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 300000
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk.Drawing
variable {X I : Type} {G : I → Pair X} {arc : I → unitInterval → Pt}
  (D : Drawing G arc)

theorem ends (i : I) : D.gap i (G i).1 = 0 ∧ D.gap i (G i).2 = 0 := by
  unfold gap side
  rw [← D.start i,← D.finish i,(D.onLine i 0).2,(D.onLine i 1).2]
  exact ⟨sub_self _,sub_self _⟩

variable [Fintype X] [Fintype I]

private theorem edge_time {a b : X} {i : I} (ab : a ≠ b)
    (ai : D.gap i a = 0) (bi : D.gap i b = 0) :
    ∃ p q, D.time a b = D.stamp p q ∧ D.level p q = D.base i := by
  rcases lt_or_gt_of_ne (D.v_inj.ne ab) with h|h
  · exact ⟨a,b,if_pos h,D.on_level h ai bi⟩
  · exact ⟨b,a,if_neg h.not_gt,D.on_level h bi ai⟩

private theorem compare_time {a b c : X} {i : I} (ab : a ≠ b)
    (ai : D.gap i a = 0) (bi : D.gap i b = 0) (ci : D.gap i c ≠ 0) :
    decide (D.time a b < D.time a c) = (D.dir a c == signBit (D.gap i c)) := by
  obtain ⟨p,q,e,f⟩ := D.edge_time ab ai bi
  have ac : a ≠ c := fun eq => ci (eq ▸ ai)
  rw [e]
  rcases lt_or_gt_of_ne (D.v_inj.ne ac) with h|h
  · rw [show D.time a c = D.stamp a c from if_pos h]
    rcases D.strict_side h (.inl ai) (by rw [ai]; exact ci.symm) with ⟨u,w⟩|⟨u,w⟩
    · rw [ai] at u
      simp [dir,h.le,signBit,u,D.earlier (f.trans_lt w)]
    · rw [ai] at u
      simp [dir,h.le,signBit,u.not_gt,(D.earlier (w.trans_eq f.symm)).not_gt]
  · rw [show D.time a c = D.stamp c a from if_neg h.not_gt]
    rcases D.strict_side h (.inr ai) (by rw [ai]; exact ci) with ⟨u,w⟩|⟨u,w⟩
    · rw [ai] at u
      simp [dir,h.not_ge,signBit,u.not_gt,D.earlier (f.trans_lt w)]
    · rw [ai] at u
      simp [dir,h.not_ge,signBit,u,(D.earlier (w.trans_eq f.symm)).not_gt]

/-- The same polarity works for all strict observations of an edge. -/
theorem reads (i : I) (c : X) (ci : D.gap i c ≠ 0) :
    D.rays.turns.side (G i).1 (G i).2 c =
      (D.dir (G i).1 (G i).2 == signBit (D.gap i c)) := by
  have bits : ∀ u v w : Bool, ((v == w) == (u == v)) = (u == w) := by decide
  change D.readTurn (G i).1 (G i).2 c = _
  rw [readTurn,turn,D.compare_time (D.simple.1 i) (D.ends i).1 (D.ends i).2 ci,bits]

private theorem straddle_bit {i j : I} {t : unitInterval} (ht : interior t)
    (s : D.straddles i j t) :
    (D.rays.turns.side (G j).1 (G j).2 (G i).1 !=
      D.rays.turns.side (G j).1 (G j).2 (G i).2) = true := by
  have opp := s 0 1 ht.1 ht.2
  rw [D.start,D.finish] at opp
  change D.gap j (G i).1 * D.gap j (G i).2 < 0 at opp
  obtain ⟨u,v⟩ := mul_ne_zero_iff.mp opp.ne
  have bits : ∀ k x y : Bool, ((k == x) != (k == y)) = (x != y) := by decide
  rw [D.reads j _ u,D.reads j _ v,bits]
  exact (bit_opp u v).mpr opp

theorem preserved {i j : I} (h : D.Proper i j) : D.rays.turns.cross (G i) (G j) := by
  obtain ⟨sep,t,u,ht,hu,_,s,r⟩ := h
  refine ⟨?_,Bool.and_eq_true _ _ |>.mpr ⟨D.straddle_bit ht s,D.straddle_bit hu r⟩⟩
  have a := D.simple.1 i
  have b := D.simple.1 j
  unfold separate at sep
  simp
  grind

theorem completion :
    ∃ t : Turns X, t.Acyclic ∧ ∀ i j, D.Proper i j → t.cross (G i) (G j) :=
  ⟨D.rays.turns,D.acyclic,fun _ _ => D.preserved⟩

end MRCN.Split.Pseudolinear.Disk.Drawing
