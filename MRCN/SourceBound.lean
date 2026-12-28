import MRCN.Poles
set_option autoImplicit false
noncomputable section
namespace MRCN.Source
open Strip Record Cells Size Bypass Graph
variable {I V : Type} [Fintype I] [Fintype V]

/-- Numerical side conditions on the input only. -/
structure LinearSize (D : Raw I V) (h : ℕ) : Prop where
  loads : Loads D.owner h
  rows : 2^h ≤ (Fintype.card I:ℝ)
  upper : (Fintype.card I:ℝ) ≤ 10000*2^h
  labels : (Fintype.card V:ℝ) ≤ 10000*2^h
  signs : total D ≤ 10000*2^h

variable {D : Raw I V} {h : ℕ}
omit [Fintype V] in
theorem lower_total : (Fintype.card I:ℝ) ≤ total D := by
  have g := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    (show (1:ℝ) ≤ (D.used i).card+2 by linarith [Nat.cast_nonneg (α:=ℝ) (D.used i).card])
  simpa [total] using g

theorem counts (c : LinearSize D h) (f : I → Bool) :
    Counts (rows D h f) D.owner h :=
  ⟨c.loads,c.rows,c.upper,by rw [reader_count];exact c.rows.trans lower_total,
   by rw [reader_count];exact c.signs,sized D h f⟩

omit [Fintype V] in
theorem strip_labels (f : I → Bool) {H : ℝ} {gone : ℕ → Bool}
    (r : Decoded (sheet (rows D h f) D.owner f) H gone) :
    Nonempty (Decoded (rawSheet D) H gone) :=
  ⟨⟨r.L,r.z,r.backed,fun i e v b x => r.signs i e v b (extends_table D h f i v b x)⟩⟩

theorem source_bits (c : LinearSize D h) (layout : Layout (rawSheet D) h)
    (f : I → Bool) (d : Vertex (rows D h f) → Pt)
    (target_met : target (rows D h f) - budget (total D) ≤ properCount (rows D h f) D.p D.m d)
    (bits : ℕ) (grid : Grid d bits) :
    2^((7*2^h)/8) < 22+48*bits := by
  let W := rows D h f
  let U := relabel W (fun i u => d (.inr ⟨i,true,u⟩)) (fun i u => d (.inr ⟨i,false,u⟩))
  let z := fun v => d (.inl v)
  have bnd : Bounded U (2^bits) := by
    intro i u
    exact ⟨rational_point (grid (.inr ⟨i,true,u⟩)).1 (grid (.inr ⟨i,true,u⟩)).2,
           rational_point (grid (.inr ⟨i,false,u⟩)).1 (grid (.inr ⟨i,false,u⟩)).2⟩
  have cc := counts c f
  have big := fun i => (widths (cc.widths i)).1
  have hb := (show (0:ℝ) < (2^h)^2 by positivity).trans_le (budget_range cc).1
  have hp := charged_price cc
  rw [counted,unpack,← reader_count D h f] at target_met
  apply finite_precision U z D.p D.m h D.owner (budget (readers W)) rfl hb
    (fit_of_size W big) hp target_met bits
  intro pr low
  obtain ⟨r⟩ := decode_sheet U z D.p D.m D.owner f (valid D h f) bnd pr
  obtain ⟨r'⟩ := strip_labels (D:=D) (h:=h) f r
  have pos : (0:ℕ) < 2^h := Nat.pow_pos (by decide)
  exact read_layout layout r' (by omega)

/-- A uniform reduction from an ordinary realizable sign table carrying
the discrete wiring. In particular the input has no poles with prescribed
sides, chosen widths, bit bounds, or geometric recovery assumptions. -/
theorem compile [Nonempty I] (pos : 1 ≤ h) (c : LinearSize D h)
    (layout : Layout (rawSheet D) h) (src : realizable D) :
    ∃ f : I → Bool, let W := rows D h f
      let N := Fintype.card (Vertex W)
      Simple (ends W D.p D.m) ∧ 2^h ≤ N ∧
      (∃ d : Vertex W → Pt, gp d ∧ target W ≤ properCount W D.p D.m d) ∧
      ∃ e : ℕ, N^2 ≤ 10^17*e^3 ∧
        ∀ L : ℕ, N < 2^L → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
        (10^27*δ*(L:ℝ)^2)^3 * (N:ℝ)^4 ≤ 1 →
        ∀ d : Vertex W → Pt, (∀ d' : Vertex W → Pt, gp d' →
          (1-δ)*properCount W D.p D.m d' ≤ properCount W D.p D.m d) →
        ∀ bits, Grid d bits → 2^e < 22+48*bits := by
  obtain ⟨f,z,src'⟩ := normalized D h src
  let W := rows D h f
  have cc := counts c f
  have att := attainable W D.p D.m (valid D h f) ⟨z,src'⟩
  refine ⟨f,Graph.simple W D.p D.m D.ne,?_,att,_,exponent cc c.labels pos,?_⟩
  · rw [vertex_size]
    have lo : 2^h ≤ Fintype.card I := by exact_mod_cast c.rows
    have e := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
      (show 1 ≤ 2*((W i).k+2) by omega)
    simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at e
    exact lo.trans (e.trans (Nat.le_add_left _ _))
  · intro L big δ hn hd tol d near bits grid
    apply source_bits c layout f d _ bits grid
    obtain ⟨d',g,v⟩ := att
    have b := accuracy cc c.labels L big δ hn tol
    rw [reader_count] at b
    exact (show target W - budget (total D) ≤ (1-δ)*target W by
      unfold W;linarith only [b]).trans
      ((mul_le_mul_of_nonneg_left v (sub_nonneg.mpr hd)).trans (near d' g))
end MRCN.Source
