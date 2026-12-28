import MRCN.ConvexChain

/-! # Lemma 4.4: a finite window with endpoint caps

For finitely many lines and points off them there is a compact convex window
that holds the points and all crossings of the lines in its interior. At the
two ends of each chord one can insert arbitrarily small ordered clusters whose
union is in convex position. The window is a box in the coordinates of two
sweeps. Its second side is taken so long that every line leaves through the
two sides of the first sweep, and no corner needs attention. -/
set_option autoImplicit false
namespace MRCN.Plane
open Set Topology
namespace AffinePlane
variable {A : Type} [TopologicalSpace A] {P : AffinePlane A}

/-- r lies on the closed segment from p to q. -/
def Between (P : AffinePlane A) (p r q : A) : Prop := ∃ (L : P.Line) (φ : ℝ → A), Continuous φ ∧ Function.Injective φ ∧ range φ = P.pts L ∧
  ∃ a b c, a ≤ b ∧ b ≤ c ∧ φ a = p ∧ φ b = r ∧ φ c = q

/-- W contains the segment between any two of its points. -/
def Convex (P : AffinePlane A) (W : Set A) : Prop := ∀ p ∈ W, ∀ q ∈ W, ∀ r, P.Between p r q → r ∈ W

namespace Sweep
variable {D : P.Line} (w : P.Sweep D) {L : P.Line}

/-- A sweep parameter is monotone along every line. -/
theorem along {φ : ℝ → A} (cφ : Continuous φ) (iφ : Function.Injective φ) (mem : ∀ c, φ c ∈ P.pts L) :
    Monotone (w.f ∘ φ) ∨ Antitone (w.f ∘ φ) := by
  by_cases h : P.Par L D
  · left
    intro a b _
    refine le_of_eq ((w.mem_iff (p := φ a) (q := φ b)).mp ?_)
    rw [← P.parallel_unique (mem a) h]; exact mem b
  · have inj : Function.Injective (w.f ∘ φ) := fun a b e => iφ (w.inj_on h (mem a) (mem b) e)
    exact ((w.cont.comp cφ).strictMono_of_inj inj).imp StrictMono.monotone StrictAnti.antitone

theorem between {p r q : A} (h : P.Between p r q) {lo hi : ℝ} (hp : w.f p ∈ Icc lo hi) (hq : w.f q ∈ Icc lo hi) : w.f r ∈ Icc lo hi := by
  obtain ⟨L, φ, cφ, iφ, rg, a, b, c, ab, bc, rfl, rfl, rfl⟩ := h
  rcases w.along cφ iφ (fun c => rg ▸ mem_range_self c) with m | m
  · exact ⟨hp.1.trans (m ab), (m bc).trans hq.2⟩
  · exact ⟨hq.1.trans (m bc), (m ab).trans hp.2⟩

/-- The open side w < c of a line parallel to D is path connected. -/
theorem same_side {p : A} {z z' : A} (hz : w.f z < w.f p) (hz' : w.f z' < w.f p) : SameSide (P.parallel D p) z z' := by
  obtain ⟨E, hE⟩ := exists_not_par D
  obtain ⟨y⟩ := P.exists_sweep E
  let e := coords w y fun g => hE g.symm
  have conv : _root_.Convex ℝ {c : ℝ × ℝ | c.1 < w.f p} := convex_halfSpace_lt (IsLinearMap.mk (fun _ _ => rfl) fun _ _ => rfl) _
  obtain ⟨γ, hγ⟩ := (conv.isPathConnected ⟨e z, hz⟩).joinedIn (e z) hz (e z') hz'
  refine ⟨(γ.map e.symm.continuous).cast (e.symm_apply_apply z).symm (e.symm_apply_apply z').symm, fun t m => ?_⟩
  have m : e.symm (γ t) ∈ P.pts (P.parallel D p) := m
  have h : (e (e.symm (γ t))).1 < w.f p := by rw [e.apply_symm_apply]; exact hγ t
  exact h.ne (w.mem_iff.mp m).symm
end Sweep

namespace Orientation
variable (o : P.Orientation)

/-- A cap at the point α of L, where the sweep w has all of G and β below α.
The first and the last site lie on different sides of L. -/
theorem cap {D L : P.Line} (w : P.Sweep D) (hL : ¬P.Par L D) {α β : A} (hα : α ∈ P.pts L) (hβ : β ∈ P.pts L) (lt : w.f β < w.f α)
    {G : Set A} (fin : G.Finite) (low : ∀ z ∈ G, w.f z < w.f α) {U : Set A} (hU : U ∈ 𝓝 α) {s : SignType} (hs : s ≠ 0) (q : ℕ) :
    ∃ a : Fin q → A, (∀ i, a i ∈ U ∧ w.f (a i) < w.f α) ∧ o.Chain a s ∧ (∀ i j, i < j → ∀ z ∈ G, o.χ (a i) (a j) z = s) ∧
      ∀ i j : Fin q, i.val = 0 → j.val + 1 = q → i < j → o.χ α β (a i) = s ∧ o.χ α β (a j) = -s := by
  -- a parallel support slightly below α
  have onc := w.on_line hL
  have onα : w.on L (w.f α) = α := w.on_f hL hα
  have ev : ∀ᶠ c in 𝓝 (w.f α), w.on L c ∈ interior U ∧ w.f β < c ∧ ∀ z ∈ G, w.f z < c := by
    refine Filter.eventually_and.mpr ⟨(onc.tendsto _).eventually (by rw [onα]; exact isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hU)),
      Filter.eventually_and.mpr ⟨lt_mem_nhds lt, (fin.eventually_all).mpr fun z hz => lt_mem_nhds (low z hz)⟩⟩
  obtain ⟨c, ⟨inU, βc, Gc⟩, cα⟩ := ((ev.filter_mono (nhdsWithin_le_nhds (s := Iio (w.f α)))).and self_mem_nhdsWithin).exists
  have cα : c < w.f α := cα
  let γ := w.on L c
  have fγ : w.f γ = c := w.f_on hL c
  have γL : γ ∈ P.pts L := w.on_mem hL c
  let H := P.parallel D γ
  have offH {z : A} (h : w.f z < c) : z ∉ P.pts H := fun m => h.ne (by rw [← w.mem_iff.mp m, fγ])
  have HL : L ≠ H := fun e => hL (e ▸ par_parallel D γ)
  -- a chart of the support with the prescribed direction
  obtain ⟨φ, cφ, iφ, rg, dir⟩ : ∃ φ : ℝ → A, Continuous φ ∧ Function.Injective φ ∧ range φ = P.pts H ∧ o.χ (φ 0) (φ 1) β = s := by
    obtain ⟨φ, emb, rg⟩ := P.chart H
    have mem (c : ℝ) : φ c ∈ P.pts H := rg ▸ mem_range_self c
    have nz := o.line_ne (mem 0) (mem 1) (fun e => zero_ne_one (emb.injective e)) (offH βc)
    by_cases h : o.χ (φ 0) (φ 1) β = s
    · exact ⟨φ, emb.continuous, emb.injective, rg, h⟩
    · refine ⟨fun t => φ (-t), emb.continuous.comp continuous_neg, emb.injective.comp neg_injective, ?_, ?_⟩
      · rw [← rg]; exact neg_surjective.range_comp φ
      · have e := o.along emb.continuous emb.injective mem (offH βc) (show (-1:ℝ) < 0 by norm_num) zero_lt_one
        have : o.χ (φ 0) (φ (-1)) β = -o.χ (φ 0) (φ 1) β := by rw [o.swap (φ (-1)), e]
        change o.χ (φ (-0)) (φ (-1)) β = s
        rw [neg_zero, this]
        revert h nz hs
        generalize o.χ (φ 0) (φ 1) β = x
        clear * -
        revert x s; decide
  have mem (c : ℝ) : φ c ∈ P.pts H := rg ▸ mem_range_self c
  have ne01 : φ 0 ≠ φ 1 := fun e => zero_ne_one (iφ e)
  have all {z : A} (hz : w.f z < c) {a b : ℝ} (h : a < b) : o.χ (φ a) (φ b) z = s := by
    rw [o.along cφ iφ mem (offH hz) h zero_lt_one, ← dir]
    refine o.side_const ne01 ?_
    rw [← P.join_unique ne01 (mem 0) (mem 1)]
    exact w.same_side (by rw [fγ]; exact hz) (by rw [fγ]; exact βc)
  obtain ⟨u, hu⟩ : γ ∈ range φ := rg ▸ P.parallel_mem D γ
  -- the sites
  have evu : ∀ᶠ t in 𝓝 u, φ t ∈ interior U := (cφ.tendsto u).eventually (by rw [hu]; exact isOpen_interior.mem_nhds inU)
  obtain ⟨e, he, ball⟩ := Metric.eventually_nhds_iff.mp evu
  let d := e / (q+1)
  have qp : (0:ℝ) < q+1 := by positivity
  have hd : 0 < d := div_pos he qp
  let t : Fin q → ℝ := fun i => u + d*(2*i.val - (q-1))
  have mono : StrictMono t := fun i j h => by
    have : (i.val:ℝ) < j.val := by exact_mod_cast h
    simp only [t]; nlinarith
  have inside (i : Fin q) : φ (t i) ∈ interior U := by
    refine ball ?_
    have h1 : (i.val:ℝ) + 1 ≤ q := by exact_mod_cast i.isLt
    have h0 : (0:ℝ) ≤ i.val := Nat.cast_nonneg _
    have de : d*(q+1) = e := div_mul_cancel₀ e qp.ne'
    rw [Real.dist_eq, abs_lt]
    simp only [t]
    constructor <;> nlinarith
  have offL {a : ℝ} (h : a ≠ u) : φ a ∉ P.pts L := fun m => h (iφ ((only HL m (mem a) γL (hu ▸ mem u)).trans hu.symm))
  have αβ : α ≠ β := fun e => lt.ne (congrArg w.f e.symm)
  have hwH (a : ℝ) : w.f (φ a) = c := by rw [← fγ]; exact (w.mem_iff.mp (mem a)).symm
  let V : Fin q → Set A := fun i => {v | v ∈ U ∧ w.f v < w.f α ∧ (t i ≠ u → o.χ α β v = o.χ α β (φ (t i)))}
  have hV (i : Fin q) : V i ∈ 𝓝 (φ (t i)) := by
    refine Filter.eventually_and.mpr ⟨mem_interior_iff_mem_nhds.mp (inside i), Filter.eventually_and.mpr
      ⟨(w.cont.tendsto _).eventually (gt_mem_nhds (by rw [hwH]; exact cα)), ?_⟩⟩
    by_cases h : t i = u
    · exact Filter.Eventually.of_forall fun _ n => absurd h n
    · have g : Continuous fun v : A => (α, β, v) := by fun_prop
      filter_upwards [(g.tendsto (φ (t i))).eventually (o.near (o.line_ne hα hβ αβ (offL h)))] with v hv _ using hv
  obtain ⟨a, inV, ch, sd⟩ := o.chain_near cφ iφ mem hs fin (fun z hz => offH (Gc z hz)) t mono V hV
  refine ⟨a, fun i => ⟨(inV i).1, (inV i).2.1⟩, ch, fun i j h z hz => (sd i j h z hz).trans (all (Gc z hz) (mono h)), ?_⟩
  -- the extreme sites
  have move {v : A} (hv : v ∉ P.pts L) : o.χ α β v = o.χ γ β v := by
    have inj : Function.Injective (w.on L) := fun a b e => by rw [← w.f_on hL a, e, w.f_on hL]
    have := o.along onc inj (w.on_mem hL) hv lt βc
    rw [onα, w.on_f hL hβ] at this
    rw [o.swap β α, this, ← o.swap β]
  intro i j hi hj hij
  have q2 : (1:ℝ) < q := by
    have : 1 < q := by have : i.val < j.val := hij; omega
    exact_mod_cast this
  have ti : t i < u := by simp only [t, hi, Nat.cast_zero]; nlinarith
  have tj : u < t j := by
    have : (j.val:ℝ) + 1 = q := by exact_mod_cast hj
    simp only [t]; nlinarith
  constructor
  · rw [(inV i).2.2 ti.ne, move (offL ti.ne), ← all βc ti, hu]
    exact o.cyc _ _ _
  · rw [(inV j).2.2 tj.ne', move (offL tj.ne'), ← all βc tj, hu, ← o.swap]
    exact o.cyc _ _ _

/-- Caps at both ends of a chord αβ. -/
theorem caps {D E L : P.Line} (w : P.Sweep D) (y : P.Sweep E) (hw : ¬P.Par L D) (hy : ¬P.Par L E) {α β : A} (hα : α ∈ P.pts L) (hβ : β ∈ P.pts L)
    (l1 : w.f β < w.f α) (l2 : y.f α < y.f β) {F : Set A} (fin : F.Finite) (off : ∀ z ∈ F, z ∉ P.pts L)
    (F1 : ∀ z ∈ F, w.f z < w.f α) (F2 : ∀ z ∈ F, y.f z < y.f β) {U V : Set A} (hU : U ∈ 𝓝 α) (hV : V ∈ 𝓝 β)
    {s : SignType} (hs : s ≠ 0) (q : ℕ) :
    ∃ a b : Fin q → A, (∀ i, a i ∈ U ∧ w.f (a i) < w.f α) ∧ (∀ i, b i ∈ V ∧ y.f (b i) < y.f β) ∧ o.Chain (Fin.append a b) s ∧
      (∀ i j, i < j → ∀ z ∈ F, o.χ (a i) (a j) z = s ∧ o.χ (b i) (b j) z = s) ∧
      (∀ i j, ∀ z ∈ F, o.χ (a i) (b j) z = o.χ α β z) ∧
      ∀ i j : Fin q, i.val = 0 → j.val + 1 = q → i < j →
        o.χ α β (a i) = s ∧ o.χ α β (a j) = -s ∧ o.χ α β (b i) = -s ∧ o.χ α β (b j) = s := by
  have αβ : α ≠ β := fun e => l1.ne (congrArg w.f e.symm)
  obtain ⟨U1, hU1, V1, hV1, side⟩ : ∃ U1 ∈ 𝓝 α, ∃ V1 ∈ 𝓝 β, ∀ a ∈ U1, ∀ b ∈ V1, ∀ z ∈ F, o.χ a b z = o.χ α β z := by
    have ev : ∀ᶠ v : A × A in 𝓝 (α, β), ∀ z ∈ F, o.χ v.1 v.2 z = o.χ α β z := by
      refine (fin.eventually_all).mpr fun z hz => ?_
      have g : Continuous fun v : A × A => (v.1, v.2, z) := by fun_prop
      exact (g.tendsto (α, β)).eventually (o.near (o.line_ne hα hβ αβ (off z hz)))
    obtain ⟨U1, h1, V1, h2, sub⟩ := mem_nhds_prod_iff.mp ev
    exact ⟨U1, h1, V1, h2, fun a ha b hb => sub (mk_mem_prod ha hb)⟩
  have hy' : {v | y.f v < y.f β} ∈ 𝓝 α := (y.cont.tendsto α).eventually (gt_mem_nhds l2)
  obtain ⟨a, a1, a2, a3, a4⟩ := o.cap w hw hα hβ l1 (G := insert β F) (fin.insert β) (by
    rintro z (rfl | hz)
    · exact l1
    · exact F1 z hz) (Filter.inter_mem hU (Filter.inter_mem hU1 hy')) hs q
  have ev : ∀ᶠ v in 𝓝 β, ∀ i j, i < j → o.χ (a i) (a j) v = s := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    by_cases h : i < j
    · have g : Continuous fun v : A => (a i, a j, v) := by fun_prop
      have k := a3 i j h β (mem_insert _ _)
      filter_upwards [(g.tendsto β).eventually (o.near (by rw [k]; exact hs))] with v hv _ using hv.trans k
    · exact Filter.Eventually.of_forall fun _ n => absurd n h
  obtain ⟨b, b1, b2, b3, b4⟩ := o.cap y hy hβ hα l2 (G := range a ∪ F) ((finite_range a).union fin) (by
    rintro z (⟨i, rfl⟩ | hz)
    · exact (a1 i).1.2.2
    · exact F2 z hz) (Filter.inter_mem hV (Filter.inter_mem hV1 ev)) hs q
  refine ⟨a, b, fun i => ⟨(a1 i).1.1, (a1 i).2⟩, fun i => ⟨(b1 i).1.1, (b1 i).2⟩, ?_,
    fun i j h z hz => ⟨a3 i j h z (.inr hz), b3 i j h z (.inr hz)⟩, fun i j => side _ (a1 i).1.2.1 _ (b1 j).1.2.1, fun i j hi hj h => ?_⟩
  · intro i j k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> intro ij jk <;>
      simp only [Fin.append_left, Fin.append_right] <;>
      simp only [Fin.lt_def, Fin.coe_castAdd, Fin.coe_natAdd] at ij jk
    · exact a2 i j k ij jk
    · exact (b1 k).1.2.2 i j ij
    · omega
    · rw [← o.cyc]; exact b3 j k (by rw [Fin.lt_def]; omega) _ (.inl (mem_range_self i))
    · omega
    · omega
    · omega
    · exact b2 i j k (by rw [Fin.lt_def]; omega) (by rw [Fin.lt_def]; omega)
  · obtain ⟨p1, p2⟩ := a4 i j hi hj h
    obtain ⟨p3, p4⟩ := b4 i j hi hj h
    exact ⟨p1, p2, by rw [o.swap β α, p3], by rw [o.swap β α, p4, neg_neg]⟩
end Orientation

/-! ## The window -/

/-- Two directions that avoid finitely many lines. -/
theorem directions {ι : Type} [Finite ι] (L : ι → P.Line) : ∃ D E, ¬P.Par D E ∧ ∀ i, ¬P.Par (L i) D ∧ ¬P.Par (L i) E := by
  obtain ⟨H⟩ : Nonempty P.Line := ⟨P.join P.triangle.choose P.triangle.choose⟩
  obtain ⟨r, hr⟩ := exists_off H
  obtain ⟨φ, emb, rg⟩ := P.chart H
  have mem (c : ℝ) : φ c ∈ P.pts H := rg ▸ mem_range_self c
  have ne (c : ℝ) : r ≠ φ c := fun e => hr (e ▸ mem c)
  let N : ℝ → P.Line := fun c => P.join r (φ c)
  have key {a b : ℝ} (h : P.Par (N a) (N b)) : a = b := by
    have e := h.eq (P.join_mem (ne a)).1 (P.join_mem (ne b)).1
    refine emb.injective (only (L := N a) (M := H) (fun e => hr (e ▸ (P.join_mem (ne a)).1)) (P.join_mem (ne a)).2 (mem a) ?_ (mem b))
    rw [e]; exact (P.join_mem (ne b)).2
  let bad : Set ℝ := ⋃ i, {c | P.Par (L i) (N c)}
  have fin : bad.Finite := finite_iUnion fun i => Set.Subsingleton.finite fun a ha b hb => key (Par.trans (Par.symm ha) hb)
  obtain ⟨a, ha⟩ := fin.infinite_compl.nonempty
  obtain ⟨b, hb⟩ := (fin.insert a).infinite_compl.nonempty
  have hb' : b ≠ a ∧ b ∉ bad := by simpa [not_or] using hb
  exact ⟨N a, N b, fun h => hb'.1 (key h).symm, fun i => ⟨fun h => ha (mem_iUnion.mpr ⟨i, h⟩), fun h => hb'.2 (mem_iUnion.mpr ⟨i, h⟩)⟩⟩

omit [TopologicalSpace A] in
theorem exists_bound {K : Set A} (fin : K.Finite) (f : A → ℝ) : ∃ B : ℝ, 0 < B ∧ ∀ z ∈ K, |f z| < B := by
  obtain ⟨b, hb⟩ := (fin.image fun z => |f z|).bddAbove
  exact ⟨max b 0 + 1, by positivity, fun z hz => (hb (mem_image_of_mem _ hz)).trans_lt ((le_max_left _ _).trans_lt (lt_add_one _))⟩

/-- **Lemma 4.4.** Let L_i be finitely many lines and F a finite set of points
off them. There is a compact convex window W whose interior contains F, all
crossings of the lines and a point of each line. The boundary of W meets L_i in
two points α_i and β_i. Arbitrarily close to them there are clusters a and b
of any size q, inside W, such that

* every ordered triple of a₁, ..., a_q, b₁, ..., b_q has the sign s, so the
  union is in convex position with each cluster contiguous, and a line through
  two points of one cluster has the other cluster on its interior side;
* F lies on that interior side as well;
* a join of the two clusters has every point of F on the same side as αβ.

If q ≥ 2, the two extreme sites of each cluster lie on different sides of L_i,
as used in Lemma 4.5. -/
theorem window (o : P.Orientation) {ι : Type} [Finite ι] (L : ι → P.Line) {F : Set A} (fin : F.Finite) (off : ∀ i, ∀ z ∈ F, z ∉ P.pts (L i)) :
    ∃ W : Set A, IsCompact W ∧ P.Convex W ∧ F ⊆ interior W ∧ (∀ i j, L i ≠ L j → P.pts (L i) ∩ P.pts (L j) ⊆ interior W) ∧
      (∀ i, (P.pts (L i) ∩ interior W).Nonempty) ∧ ∃ α β : ι → A, ∀ i, α i ≠ β i ∧ P.pts (L i) ∩ frontier W = {α i, β i} ∧
        ∀ U ∈ 𝓝 (α i), ∀ V ∈ 𝓝 (β i), ∀ s : SignType, s ≠ 0 → ∀ q : ℕ, ∃ a b : Fin q → A,
          (∀ j, a j ∈ U ∩ interior W) ∧ (∀ j, b j ∈ V ∩ interior W) ∧ o.Chain (Fin.append a b) s ∧
          (∀ j k, j < k → ∀ z ∈ F, o.χ (a j) (a k) z = s ∧ o.χ (b j) (b k) z = s) ∧
          (∀ j k, ∀ z ∈ F, o.χ (a j) (b k) z = o.χ (α i) (β i) z) ∧
          ∀ j k : Fin q, j.val = 0 → k.val + 1 = q → j < k →
            o.χ (α i) (β i) (a j) = s ∧ o.χ (α i) (β i) (a k) = -s ∧ o.χ (α i) (β i) (b j) = -s ∧ o.χ (α i) (β i) (b k) = s := by
  obtain ⟨D, E, hDE, np⟩ := directions L
  obtain ⟨x⟩ := P.exists_sweep D
  obtain ⟨y⟩ := P.exists_sweep E
  choose pt hpt using fun i => nonempty (L i)
  -- the points that must lie inside
  let K : Set A := F ∪ (range pt ∪ ⋃ i, ⋃ j, {p | L i ≠ L j ∧ p ∈ P.pts (L i) ∧ p ∈ P.pts (L j)})
  have finK : K.Finite := fin.union ((finite_range pt).union (finite_iUnion fun i => finite_iUnion fun j =>
    Set.Subsingleton.finite fun p hp q hq => only hp.1 hp.2.1 hp.2.2 hq.2.1 hq.2.2))
  obtain ⟨B, B0, hB⟩ := exists_bound finK x.f
  obtain ⟨C, C0, hC⟩ := exists_bound (K := K ∪ (range (fun i => x.on (L i) (-B)) ∪ range fun i => x.on (L i) B))
    (finK.union ((finite_range _).union (finite_range _))) y.f
  let e := coords x y hDE
  let W : Set A := e ⁻¹' (Icc (-B) B ×ˢ Icc (-C) C)
  let O : Set A := {p | x.f p ∈ Ioo (-B) B ∧ y.f p ∈ Ioo (-C) C}
  have int : interior W = O := by
    rw [← e.preimage_interior, interior_prod_eq, interior_Icc, interior_Icc]; rfl
  have comp : IsCompact W := (e.isClosedEmbedding).isCompact_preimage (isCompact_Icc.prod isCompact_Icc)
  have front : frontier W = W \ O := by
    have := P.t2
    rw [comp.isClosed.frontier_eq, int]
  have inK : K ⊆ O := fun p hp => ⟨abs_lt.mp (hB p hp), abs_lt.mp (hC p (.inl hp))⟩
  refine ⟨W, comp, fun p hp q hq r h => ⟨x.between h hp.1 hq.1, y.between h hp.2 hq.2⟩, ?_⟩
  rw [front, int]
  refine ⟨fun z hz => inK (.inl hz), fun i j ne p hp => inK (.inr (.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, ne, hp⟩⟩))),
    fun i => ⟨pt i, hpt i, inK (.inr (.inl (mem_range_self i)))⟩, fun i => x.on (L i) (-B), fun i => x.on (L i) B, fun i => ?_⟩
  have hx := (np i).1
  have hy := (np i).2
  have fa : x.f (x.on (L i) (-B)) = -B := x.f_on hx _
  have fb : x.f (x.on (L i) B) = B := x.f_on hx _
  have ya := abs_lt.mp (hC _ (.inr (.inl (mem_range_self i))))
  have yb := abs_lt.mp (hC _ (.inr (.inr (mem_range_self i))))
  have lt : -B < B := by linarith
  -- between the two sides the line stays strictly inside the second strip
  have strip (c : ℝ) (h : c ∈ Icc (-B) B) : y.f (x.on (L i) c) ∈ Ioo (-C) C := by
    have inj : Function.Injective (x.on (L i)) := fun a b e => by rw [← x.f_on hx a, e, x.f_on hx]
    rcases y.along (x.on_line hx) inj (x.on_mem hx) with m | m
    · exact ⟨ya.1.trans_le (m h.1), (m h.2).trans_lt yb.2⟩
    · exact ⟨yb.1.trans_le (m h.2), (m h.1).trans_lt ya.2⟩
  refine ⟨fun e => lt.ne (fa.symm.trans ((congrArg x.f e).trans fb)), ?_, fun U hU V hV s hs q => ?_⟩
  · ext p
    constructor
    · rintro ⟨hp, hW, hO⟩
      have hp' := x.on_f hx hp
      have hW : x.f p ∈ Icc (-B) B ∧ y.f p ∈ Icc (-C) C := hW
      by_contra n
      rw [mem_insert_iff, mem_singleton_iff, not_or] at n
      refine hO ⟨⟨hW.1.1.lt_of_ne fun e => n.1 (by rw [← hp', ← e]), hW.1.2.lt_of_ne fun e => n.2 (by rw [← hp', e])⟩, ?_⟩
      rw [← hp']; exact strip _ hW.1
    · have go {c : ℝ} (h : c ∈ Icc (-B) B) (n : c ∉ Ioo (-B) B) : x.on (L i) c ∈ P.pts (L i) ∩ (W \ O) := by
        have k := strip c h
        refine ⟨x.on_mem hx c, ⟨?_, k.1.le, k.2.le⟩, fun g => n (by rw [← x.f_on hx c]; exact g.1)⟩
        change x.f _ ∈ Icc _ _
        rwa [x.f_on hx]
      rintro (rfl | rfl)
      · exact go ⟨le_rfl, lt.le⟩ fun g => g.1.false
      · exact go ⟨lt.le, le_rfl⟩ fun g => g.2.false
  · have near {p : A} (h : y.f p ∈ Ioo (-C) C) : {v | y.f v ∈ Ioo (-C) C} ∈ 𝓝 p := (y.cont.tendsto p).eventually (isOpen_Ioo.mem_nhds h)
    have nx1 : {v | x.f v < B} ∈ 𝓝 (x.on (L i) (-B)) := (x.cont.tendsto _).eventually (gt_mem_nhds (by rw [fa]; exact lt))
    have nx2 : {v | -B < x.f v} ∈ 𝓝 (x.on (L i) B) := (x.cont.tendsto _).eventually (lt_mem_nhds (by rw [fb]; exact lt))
    obtain ⟨a, b, h1, h2, rest⟩ := o.caps x.neg x hx hx (x.on_mem hx (-B)) (x.on_mem hx B)
      (by change -x.f _ < -x.f _; rw [fa, fb]; linarith) (by rw [fa, fb]; exact lt) fin (off i)
      (fun z hz => by change -x.f _ < -x.f _; rw [fa]; have := (inK (.inl hz)).1.1; linarith)
      (fun z hz => by rw [fb]; exact (inK (.inl hz)).1.2)
      (Filter.inter_mem hU (Filter.inter_mem (near ya) nx1)) (Filter.inter_mem hV (Filter.inter_mem (near yb) nx2)) hs q
    refine ⟨a, b, fun j => ⟨(h1 j).1.1, ⟨?_, (h1 j).1.2.2⟩, (h1 j).1.2.1⟩, fun j => ⟨(h2 j).1.1, ⟨(h2 j).1.2.2, ?_⟩, (h2 j).1.2.1⟩, rest⟩
    · have := (h1 j).2
      change -x.f _ < -x.f _ at this
      rw [fa] at this; linarith
    · have := (h2 j).2
      rwa [fb] at this
end AffinePlane
end MRCN.Plane
