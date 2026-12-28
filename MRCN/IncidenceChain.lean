import MRCN.IncidenceSpec
import MRCN.IncidenceCopy

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace MRCN.Incidence.Bounded
open scoped Classical
open Record

private theorem val_change (f : Form) (x : Pt) (t : ℝ) (j : Fin 3) :
    |f.val (Copy.corner x t j) - f.val x| ≤ (|f.a| + |f.b|) * |t| := by
  let y := Copy.corner x t j
  change |f.val y - f.val x| ≤ _
  have eq : f.val y - f.val x = f.a*(y.1-x.1) + f.b*(y.2-x.2) := by
    unfold Form.val
    ring
  obtain ⟨ha,hb⟩ := Copy.displacement x t j
  rw [eq,add_mul]
  exact (abs_add_le _ _).trans (by
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hb (abs_nonneg _)))

theorem sign_neighborhood (f : Form) (x : Pt) (b : Bool) (h : Strict b (f.val x)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t, |t| < ε → ∀ j, Strict b (f.val (Copy.corner x t j)) := by
  let d := |f.a| + |f.b| + 1
  have hd : 0 < d := by dsimp [d]; positivity
  have hne : f.val x ≠ 0 := by cases b; exact ne_of_lt h; exact ne_of_gt h
  refine ⟨|f.val x| / d, div_pos (abs_pos.mpr hne) hd, fun t ht j => ?_⟩
  have htd : |t| * d < |f.val x| := (lt_div_iff₀ hd).mp ht
  have hbd := val_change f x t j
  have hz := abs_nonneg t
  have ha : |f.val (Copy.corner x t j) - f.val x| < |f.val x| := by
    apply hbd.trans_lt
    dsimp [d] at htd
    rw [mul_comm] at htd
    linarith only [htd, hz, show (|f.a| + |f.b| + 1) * |t| = (|f.a| + |f.b|) * |t| + |t| by ring]
  have hb := abs_lt.mp ha
  cases b
  · dsimp [Strict] at h ⊢
    rw [abs_of_neg h] at hb
    linarith only [hb.2]
  · dsimp [Strict] at h ⊢
    rw [abs_of_pos h] at hb
    linarith only [hb.1]

private theorem finite_neighborhood {A : Type} [Fintype A] (P : A → ℝ → Prop)
    (small : ∀ a, ∃ ε : ℝ, 0 < ε ∧ ∀ t, |t| < ε → P a t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t, |t| < ε → ∀ a, P a t := by
  have go (s : Finset A) :
      ∃ ε : ℝ, 0 < ε ∧ ∀ t, |t| < ε → ∀ a ∈ s, P a t := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | @insert a s _ ih =>
      obtain ⟨ε,hε,q⟩ := ih
      obtain ⟨δ,hδ,p⟩ := small a
      refine ⟨min ε δ,lt_min hε hδ,fun t ht i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact p t (ht.trans_le (min_le_right _ _))
      · exact q t (ht.trans_le (min_le_left _ _)) i hi
  obtain ⟨ε,hε,h⟩ := go Finset.univ
  exact ⟨ε,hε,fun t ht a => h t ht a (Finset.mem_univ a)⟩

variable {I V : Type} [Fintype I] [Fintype V] (R : I → Finset V) (pos : I → V → Bool)

private def scale (ε : ℝ) (n : Node R pos) :=
  ε * 8^n.2.val / 8^cnt R pos n.1

private theorem scale_pos {ε : ℝ} (hε : 0 < ε) (n : Node R pos) :
    0 < scale R pos ε n := by unfold scale; positivity

private theorem scale_lt {ε : ℝ} (hε : 0 < ε) (n : Node R pos) :
    scale R pos ε n < ε := by
  unfold scale
  rw [div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by norm_num) n.2.isLt) hε

private theorem scale_next (ε : ℝ) (n m : Node R pos)
    (same : m.1 = n.1) (step : m.2.val = n.2.val + 1) :
    scale R pos ε m / 8 = scale R pos ε n := by
  simp only [scale, same, step, pow_succ]
  ring

/-- Extend all base separators at once using one scale for the finite copy chains. -/
theorem realizes_of_separators_with (assign : Use R → Node R pos)
    (base : ∀ u, (assign u).1 = pt R pos u) (z : Base I V → Pt) (L : Test R × Six → Form)
    (gen : ∀ row, Source.Genuine (L row))
    (sep : ∀ row k, Strict (row.2.val k) ((L row).val (z (pt R pos (row.1,k))))) :
    Realizes (sgnWith R pos assign) := by
  let P := fun (rk : (Test R × Six) × Fin 4) (t : ℝ) => ∀ j,
    Strict (rk.1.2.val rk.2) ((L rk.1).val (Copy.corner (z (pt R pos (rk.1.1,rk.2))) t j))
  obtain ⟨ε,hε,keep⟩ := finite_neighborhood P fun rk =>
    sign_neighborhood _ _ _ (sep rk.1 rk.2)
  let radius := scale R pos ε
  let w : Wit R pos → Pt := fun p => match p with
    | .inl x => z x
    | .inr (n,j,c) =>
        Copy.corner (z n.1) (if c = 0 then radius n / 8 else if c = 1 then radius n else -(radius n / 2)) j
  let lines : Row R pos → Form := Sum.elim (fun (n,i) => Copy.form (z n.1) (radius n / 2) i) L
  have lr (n : Node R pos) : 0 < radius n := scale_pos R pos hε n
  have grow (n m : Node R pos) (e : m.1 = n.1) (h : m.2.val = n.2.val + 1) :
      radius m / 8 = radius n := scale_next R pos ε n m e h
  refine ⟨w,lines,?_⟩
  rintro (⟨n,i⟩ | row)
  · refine ⟨Copy.genuine _ _ _,?_⟩
    have hs : 0 < radius n / 2 := by linarith [lr n]
    rintro (x | ⟨m,j,c⟩) b h
    · simp only [sgnWith, sgn] at h
      split at h
      · rename_i e
        obtain rfl := e.1
        obtain rfl := Option.some.inj h
        exact Copy.parent_center _ hs i
      · contradiction
    · have hc : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      rcases hc with rfl | rfl | rfl
      · simp only [sgnWith, sgn, if_true] at h
        split at h
        · rename_i e
          have en : m = n := e.1
          subst m
          obtain rfl := Option.some.inj h
          change Strict false ((Copy.form (z n.1) (radius n / 2) i).val
            (Copy.corner (z n.1) (radius n / 8) j))
          exact Copy.parent_corner _ (by linarith [lr n]) (by linarith [lr n]) j i
        · split at h
          · rename_i e
            have eq := (Option.some.inj h).symm
            subst b
            change Strict _ ((Copy.form (z n.1) (radius n / 2) i).val
              (Copy.corner (z m.1) (radius m / 8) j))
            rw [grow n m e.1 e.2, e.1]
            exact Copy.child _ hs (by linarith [lr n]) j i
          · contradiction
      · simp only [sgnWith, sgn, show (1 : Fin 3) ≠ 0 by decide, if_false, if_true] at h
        split at h
        · rename_i e
          subst m
          rw [← Option.some.inj h]
          change Strict _ ((Copy.form (z n.1) (radius n / 2) i).val
            (Copy.corner (z n.1) (radius n) j))
          exact Copy.child _ hs (by linarith [lr n]) j i
        · contradiction
      · simp only [sgnWith, sgn, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, if_false] at h
        split at h
        · rename_i e
          subst m
          rw [← Option.some.inj h]
          exact Copy.private_corner _ hs j i
        · contradiction
  · refine ⟨gen row,?_⟩
    rintro (x | ⟨n,j,c⟩) b h
    · contradiction
    · simp only [sgnWith] at h
      split at h
      · rename_i e
        obtain rfl := e.1
        rw [← Option.some.inj h]
        have one := keep (radius n) (by rw [abs_of_pos (lr n)]; exact scale_lt R pos hε n)
          (row,e.2.choose) j
        have same := congrArg Sigma.fst e.2.choose_spec
        rw [base] at same
        change Strict _ ((L row).val (Copy.corner (z n.1) (radius n) j))
        simpa only [same] using one
      · contradiction

theorem realizes_of_separators (z : Base I V → Pt) (L : Test R × Six → Form)
    (gen : ∀ row, Source.Genuine (L row))
    (sep : ∀ row k, Strict (row.2.val k) ((L row).val (z (pt R pos (row.1,k))))) :
    Realizes (sgn R pos) := by
  rw [← sgnWith_nodeOf]
  exact realizes_of_separators_with R pos (nodeOf R pos) (fun _ => rfl) z L gen sep

end MRCN.Incidence.Bounded
