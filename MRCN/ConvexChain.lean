import MRCN.PlaneOrient

/-! # Lemma 4.3: a finite convex chain

Points in order on a line of a topological affine plane can be moved by an
arbitrarily small amount so that all their ordered triples get one prescribed
sign. Finitely many points strictly on one side of the line stay on one side
of every line through two of the moved points. -/
set_option autoImplicit false
namespace MRCN.Plane
open Set Topology
namespace AffinePlane
variable {A : Type} [TopologicalSpace A] {P : AffinePlane A} (o : P.Orientation)

/-- All ordered triples of v have sign s. -/
def Orientation.Chain {q : ℕ} (v : Fin q → A) (s : SignType) : Prop := ∀ i j k, i < j → j < k → o.χ (v i) (v j) (v k) = s

/-- z and w lie strictly on the same side of L: a path joins them off L. -/
def SameSide (L : P.Line) (z w : A) : Prop := JoinedIn (P.pts L)ᶜ z w

variable {L : P.Line} {φ : ℝ → A}

namespace Orientation

/-- Points of L arbitrarily close to φ t on the side of sign s. -/
theorem close (cφ : Continuous φ) (iφ : Function.Injective φ) (mem : ∀ c, φ c ∈ P.pts L) (t : ℝ) {s : SignType} (hs : s ≠ 0)
    {U : Set A} (hU : U ∈ 𝓝 (φ t)) : ∃ v ∈ U, v ∉ P.pts L ∧ ∀ a b, a < b → o.χ (φ a) (φ b) v = s := by
  obtain ⟨r, hr⟩ := exists_off L
  have ne : φ t ≠ r := fun e => hr (e ▸ mem t)
  let N := P.join (φ t) r
  obtain ⟨ψ, emb, rg⟩ := P.chart N
  have mN (c : ℝ) : ψ c ∈ P.pts N := rg ▸ mem_range_self c
  obtain ⟨u, hu⟩ : φ t ∈ range ψ := rg ▸ (P.join_mem ne).1
  have NL : N ≠ L := fun e => hr (e ▸ (P.join_mem ne).2)
  have offL {c : ℝ} (h : c ≠ u) : ψ c ∉ P.pts L := fun m => h (emb.injective ((only NL (mN c) m (hu ▸ mN u) (mem t)).trans hu.symm))
  have offN {c : ℝ} (h : c ≠ t) : φ c ∉ P.pts N := fun m => h (iφ (only NL m (mem c) (hu ▸ mN u) (mem t)))
  have ev : ∀ᶠ c in 𝓝 u, ψ c ∈ U := emb.continuous.continuousAt.eventually (by rw [hu]; exact hU)
  obtain ⟨e, he, ball⟩ := Metric.eventually_nhds_iff.mp ev
  have i1 : ψ (u - e/2) ∈ U := ball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have i2 : ψ (u + e/2) ∈ U := ball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have l1 : u - e/2 < u := by linarith
  have l2 : u < u + e/2 := by linarith
  have lt : t - 1 < t := by linarith
  have ac := o.across emb.continuous emb.injective mN (offN lt.ne) l1 l2
  rw [hu] at ac
  have nz := o.line_ne (mem (t-1)) (mem t) (fun h => lt.ne (iφ h)) (offL l1.ne)
  have go {v : A} (hv : v ∈ U) (off : v ∉ P.pts L) (e : o.χ (φ (t-1)) (φ t) v = s) : ∃ v ∈ U, v ∉ P.pts L ∧ ∀ a b, a < b → o.χ (φ a) (φ b) v = s :=
    ⟨v, hv, off, fun a b h => (o.along cφ iφ mem off h lt).trans e⟩
  by_cases c : o.χ (φ (t-1)) (φ t) (ψ (u - e/2)) = s
  · exact go i1 (offL l1.ne) c
  · refine go i2 (offL l2.ne') (ac.trans ?_)
    clear go ac
    revert nz c hs
    generalize o.χ (φ (t-1)) (φ t) (ψ (u - e/2)) = x
    revert x s; decide

/-- Lemma 4.3 in its inductive form: the good positions accumulate at the
given points. -/
theorem chain_near (cφ : Continuous φ) (iφ : Function.Injective φ) (mem : ∀ c, φ c ∈ P.pts L) {s : SignType} (hs : s ≠ 0)
    {F : Set A} (fin : F.Finite) (off : ∀ z ∈ F, z ∉ P.pts L) :
    ∀ {q : ℕ} (t : Fin q → ℝ), StrictMono t → ∀ U : Fin q → Set A, (∀ i, U i ∈ 𝓝 (φ (t i))) →
      ∃ v : Fin q → A, (∀ i, v i ∈ U i) ∧ o.Chain v s ∧ ∀ i j, i < j → ∀ z ∈ F, o.χ (v i) (v j) z = o.χ (φ (t i)) (φ (t j)) z := by
  intro q
  induction q with
  | zero => exact fun _ _ _ _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ q ih =>
    intro t mono U hU
    let last := Fin.last q
    let c := Fin.castSucc (n := q)
    have lt (i : Fin q) : t (c i) < t last := mono (Fin.castSucc_lt_last i)
    -- the last point first
    have nz (i : Fin q) {z : A} (hz : z ∈ F) : o.χ (φ (t (c i))) (φ (t last)) z ≠ 0 :=
      o.line_ne (mem _) (mem _) (fun e => (lt i).ne (iφ e)) (off z hz)
    have ev : ∀ᶠ v in 𝓝 (φ (t last)), v ∈ U last ∧ ∀ i : Fin q, ∀ z ∈ F, o.χ (φ (t (c i))) v z = o.χ (φ (t (c i))) (φ (t last)) z := by
      refine Filter.eventually_and.mpr ⟨hU last, Filter.eventually_all.mpr fun i => (fin.eventually_all).mpr fun z hz => ?_⟩
      have g : Continuous fun v : A => (φ (t (c i)), v, z) := by fun_prop
      exact (g.tendsto (φ (t last))).eventually (o.near (nz i hz))
    obtain ⟨w, ⟨hw, side⟩, offw, sw⟩ := o.close cφ iφ mem (t last) hs ev
    -- the other points near their places
    have e1 (i : Fin q) : ∀ᶠ v in 𝓝 (φ (t (c i))), v ∈ U (c i) ∧ ∀ z ∈ F, o.χ v w z = o.χ (φ (t (c i))) w z := by
      refine Filter.eventually_and.mpr ⟨hU _, (fin.eventually_all).mpr fun z hz => ?_⟩
      have g : Continuous fun v : A => (v, w, z) := by fun_prop
      exact (g.tendsto (φ (t (c i)))).eventually (o.near (by rw [side i z hz]; exact nz i hz))
    have e2 (i j : Fin q) (h : i < j) : ∃ V ∈ 𝓝 (φ (t (c i))), ∃ W ∈ 𝓝 (φ (t (c j))), ∀ a ∈ V, ∀ b ∈ W, o.χ a b w = s := by
      have k := sw _ _ (mono (Fin.castSucc_lt_castSucc_iff.mpr h))
      have g : Continuous fun v : A × A => (v.1, v.2, w) := by fun_prop
      have := (g.tendsto (φ (t (c i)), φ (t (c j)))).eventually (o.near (by rw [k]; exact hs))
      obtain ⟨V, hV, W, hW, sub⟩ := mem_nhds_prod_iff.mp this
      exact ⟨V, hV, W, hW, fun a ha b hb => (sub (mk_mem_prod ha hb)).trans k⟩
    choose V hV W hW VW using e2
    let U' : Fin q → Set A := fun i => {v | v ∈ U (c i) ∧ ∀ z ∈ F, o.χ v w z = o.χ (φ (t (c i))) w z} ∩
      ((⋂ j, ⋂ h : i < j, V i j h) ∩ ⋂ j, ⋂ h : j < i, W j i h)
    have hU' (i : Fin q) : U' i ∈ 𝓝 (φ (t (c i))) := by
      refine Filter.inter_mem (e1 i) (Filter.inter_mem ?_ ?_) <;>
        refine (Filter.iInter_mem).mpr fun j => (Filter.iInter_mem).mpr fun h => ?_
      · exact hV i j h
      · exact hW j i h
    obtain ⟨v, inU, ch, sd⟩ := ih (fun i => t (c i)) (fun i j h => mono (Fin.castSucc_lt_castSucc_iff.mpr h)) U' hU'
    refine ⟨Fin.snoc v w, fun i => ?_, fun i j k hij hjk => ?_, fun i j hij z hz => ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last]; exact hw
      · rw [Fin.snoc_castSucc]; exact (inU i).1.1
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt (hjk.trans_le (Fin.le_last k)))
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt (hij.trans (Fin.castSucc_lt_last j)))
      have hij := Fin.castSucc_lt_castSucc_iff.mp hij
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      refine Fin.lastCases ?_ (fun k hjk => ?_) k hjk
      · intro _
        rw [Fin.snoc_last]
        have a := mem_iInter.mp (mem_iInter.mp (inU i).2.1 j) hij
        have b := mem_iInter.mp (mem_iInter.mp (inU j).2.2 i) hij
        exact VW i j hij _ a _ b
      · rw [Fin.snoc_castSucc]; exact ch i j k hij (Fin.castSucc_lt_castSucc_iff.mp hjk)
    · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt (hij.trans_le (Fin.le_last j)))
      rw [Fin.snoc_castSucc]
      refine Fin.lastCases ?_ (fun j hij => ?_) j hij
      · intro _
        rw [Fin.snoc_last]
        exact ((inU i).1.2 z hz).trans (side i z hz)
      · rw [Fin.snoc_castSucc]; exact sd i j (Fin.castSucc_lt_castSucc_iff.mp hij) z hz

/-- **Lemma 4.3.** Let t₁, ..., t_q lie on a line h in the order of a chart φ.
Inside any given neighborhoods there are points v₁, ..., v_q all of whose
ordered triples have the prescribed sign s. If the finite set F lies strictly
on one side of h, then it lies on one side τ of every line v_i v_j with i < j,
which is also its side of t_i t_j. -/
theorem convex_chain (cφ : Continuous φ) (iφ : Function.Injective φ) (rg : range φ = P.pts L) {s : SignType} (hs : s ≠ 0)
    {F : Set A} (fin : F.Finite) (off : ∀ z ∈ F, z ∉ P.pts L) (one : ∀ z ∈ F, ∀ w ∈ F, SameSide L z w)
    {q : ℕ} (t : Fin q → ℝ) (mono : StrictMono t) (U : Fin q → Set A) (hU : ∀ i, U i ∈ 𝓝 (φ (t i))) :
    ∃ v : Fin q → A, (∀ i, v i ∈ U i) ∧ o.Chain v s ∧
      ∃ τ : SignType, τ ≠ 0 ∧ ∀ i j, i < j → ∀ z ∈ F, o.χ (v i) (v j) z = τ ∧ o.χ (φ (t i)) (φ (t j)) z = τ := by
  have mem (c : ℝ) : φ c ∈ P.pts L := rg ▸ mem_range_self c
  obtain ⟨v, a, b, c⟩ := o.chain_near cφ iφ mem hs fin off t mono U hU
  refine ⟨v, a, b, ?_⟩
  rcases F.eq_empty_or_nonempty with rfl | ⟨z0, h0⟩
  · exact ⟨1, by decide, fun _ _ _ z hz => absurd hz (notMem_empty z)⟩
  have ne : φ 0 ≠ φ 1 := fun e => zero_ne_one (iφ e)
  refine ⟨o.χ (φ 0) (φ 1) z0, o.line_ne (mem _) (mem _) ne (off z0 h0), fun i j h z hz => ?_⟩
  have e : o.χ (φ (t i)) (φ (t j)) z = o.χ (φ 0) (φ 1) z0 := by
    rw [o.along cφ iφ mem (off z hz) (mono h) zero_lt_one]
    refine o.side_const ne ?_
    rw [← P.join_unique ne (mem 0) (mem 1)]
    exact one z hz z0 h0
  exact ⟨(c i j h z hz).trans e, e⟩
end Orientation
end AffinePlane
end MRCN.Plane
