import MRCN.CopyForest

/-! # Realizing a finite copy forest with strict separators
A fork at level d uses radius ε/4^(d+1). Its two child triples
can coincide in the strict sign realization. General position is
obtained later by the weighted construction. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace MRCN.Branch.Forest
open Incidence Incidence.Bounded Record Finset
open scoped Classical
variable {I V N : Type} {R : I → Finset V} {pos : I → V → Bool}
  (F : Forest R pos N)

private def radius (ε : ℝ) (n : N) := ε / 4^(F.level n + 1)
private def offset (ε : ℝ) : Input I V N → ℝ :=
  Sum.elim (fun _ => 0) fun p => F.radius ε p.1
private def place (z : Base I V → Pt) (ε : ℝ) : Point I V N → Pt
  | .inl x => z x
  | .inr (n,b,j) => Copy.corner (z (F.base n))
      (if b = none then -(F.radius ε n / 2) else F.radius ε n) j

private theorem placed (z : Base I V → Pt) (ε : ℝ) (p : Input I V N) (j : Fin 3) :
    F.place z ε (corner p j) =
      Copy.corner (z (origin F.base p)) (F.offset ε p) j := by
  rcases p with x|⟨n,b⟩
  · simp [place,corner,Copy.corner,origin,offset]
  · rfl

private theorem bounds {ε : ℝ} (he : 0 < ε) (p : Input I V N) :
    0 ≤ F.offset ε p ∧ F.offset ε p < ε := by
  rcases p with x|⟨n,b⟩
  · exact ⟨le_rfl,he⟩
  · change 0 ≤ F.radius ε n ∧ F.radius ε n < ε
    unfold radius
    exact ⟨by positivity,div_lt_self he (one_lt_pow₀ (by norm_num) (by omega))⟩

private theorem smaller {ε : ℝ} (he : 0 < ε) (n : N) :
    F.offset ε (F.plug (.inl n)) < F.radius ε n / 2 := by
  cases e : F.plug (.inl n) with
  | inl x =>
    change 0 < F.radius ε n / 2
    unfold radius
    positivity
  | inr p =>
    obtain ⟨m,b⟩ := p
    have a := F.down n m b e
    change F.radius ε m < F.radius ε n / 2
    unfold radius
    rw [div_div]
    apply div_lt_div_of_pos_left he (by positivity)
    have q := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4)
      (show F.level n + 1 + 1 ≤ F.level m + 1 by omega)
    rw [pow_succ] at q
    linarith [show (0:ℝ) < 4^(F.level n + 1) by positivity]

variable [Fintype I] [Fintype V] [Fintype N]

omit [Fintype I] [Fintype V] in
private theorem separators (h : Orig R pos) :
    ∃ (z : Base I V → Pt) (L : Test R × Six → Form), ∀ r, Source.Genuine (L r) ∧
      ∀ k, Strict (r.2.val k) ((L r).val (z (pt R pos (r.1,k)))) := by
  obtain ⟨x,f,hf⟩ := h
  have rows (i : I) := row_crossings (R i) (pos i) x (f i) (hf i).1 (hf i).2
  choose A B Pp Pm hrow using rows
  let z : Base I V → Pt := Sum.elim x (fun (i,j) => (![A i,B i,Pp i,Pm i] : Fin 4 → Pt) j)
  have crosses (r : Test R) :
      Cross (z (pt R pos (r,0))) (z (pt R pos (r,1))) (z (pt R pos (r,2))) (z (pt R pos (r,3))) := by
    rcases r with i | ⟨⟨i,v⟩,hv⟩
    · exact (hrow i).1
    · have hit := (hrow i).2 v hv
      cases e : pos i v <;> simpa [pt,z,e] using hit
  have sep (r : Test R × Six) := crosses_separates (p := fun k => z (pt R pos (r.1,k)))
    (crosses r.1) r.2.val r.2.property.2
  choose L hL using sep
  exact ⟨z,L,hL⟩

omit [Fintype N] in
theorem fits_of_orig (h : Orig R pos) : ∃ z L, ∀ i, F.Fits z L i := by
  obtain ⟨z,L,sep⟩ := separators h
  have tol (a : (Test R × Six) × Fin 4) :=
    sign_neighborhood _ _ _ ((sep a.1).2 a.2)
  choose δ hd keep using tol
  let s := insert 1 (univ.image δ)
  have ne : s.Nonempty := ⟨1,mem_insert_self _ _⟩
  let ε := s.min' ne
  have he : 0 < ε := by
    unfold ε
    rcases mem_insert.mp (s.min'_mem ne) with e|e
    · exact e.symm ▸ (by norm_num : (0:ℝ) < 1)
    · obtain ⟨a,_,ea⟩ := mem_image.mp e
      exact ea ▸ hd a
  let lines : Index R N → Form :=
    Sum.elim (fun (n,r) => Copy.form (z (F.base n)) (F.radius ε n / 2) r) L
  refine ⟨F.place z ε,lines,?_⟩
  rintro (⟨n,r⟩|t)
  · refine ⟨Copy.genuine _ _ _,?_⟩
    have p : 0 < F.radius ε n := by unfold radius; positivity
    rintro ⟨k,j⟩
    fin_cases k
    · change Strict false ((Copy.form (z (F.base n)) (F.radius ε n / 2) r).val
        (F.place z ε (corner (F.plug (.inl n)) j)))
      rw [placed,F.same]
      exact Copy.parent_corner _ (F.bounds he _).1 (F.smaller he n) j r
    · exact Copy.child (z (F.base n)) (s:=F.radius ε n / 2) (t:=F.radius ε n)
        (by linarith) (by linarith) j r
    · exact Copy.child (z (F.base n)) (s:=F.radius ε n / 2) (t:=F.radius ε n)
        (by linarith) (by linarith) j r
    · exact Copy.private_corner (z (F.base n)) (s:=F.radius ε n / 2) (by linarith) j r
  · refine ⟨(sep t).1,?_⟩
    rintro ⟨k,j⟩
    change Strict (t.2.val k) ((L t).val (F.place z ε (corner (F.plug (.inr (t.1,k))) j)))
    rw [placed,F.route]
    apply keep (t,k) _ _ j
    have b := F.bounds he (F.plug (.inr (t.1,k)))
    rw [abs_of_nonneg b.1]
    exact b.2.trans_le (s.min'_le _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))))

theorem attainable (h : Orig R pos) (w : Index R N → ℕ) :
    ∃ d, Graph.gp d ∧ Weighted.reference F.rows w ≤
      Weighted.score (Weighted.graph F.rows) (Weighted.weights F.rows w) d := by
  obtain ⟨_,_,fit⟩ := F.fits_of_orig h
  exact Weighted.completeness _ w (F.feasible fit)
end MRCN.Branch.Forest
