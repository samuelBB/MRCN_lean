import MRCN.TopPlane

/-! # Orientation of a topological affine plane

`Orientation` is a sign for every triple of points: zero exactly on collinear
triples, alternating, and locally constant on the others. Every topological
affine plane has one, `exists_orientation`. The proof takes two sweeps as
coordinates x and y and puts r on the positive side of pq by comparing heights.
The one geometric fact is `cross`: two lines cross at their common point. -/
set_option autoImplicit false
namespace MRCN.Plane
open Set Topology
namespace AffinePlane
variable {A : Type} [TopologicalSpace A] (P : AffinePlane A)

/-- An orientation sign for triples of points. -/
structure Orientation where
  χ : A → A → A → SignType
  swap : ∀ p q r, χ q p r = -χ p q r
  cyc : ∀ p q r, χ q r p = χ p q r
  zero : ∀ {p q r}, p ≠ q → (χ p q r = 0 ↔ r ∈ P.pts (P.join p q))
  loc : ∀ s ≠ 0, IsOpen {t : A × A × A | χ t.1 t.2.1 t.2.2 = s}

variable {P}

/-! ## A continuous function with one zero -/

theorem pos_right {d : ℝ → ℝ} {a : ℝ} (hd : Continuous d) (z : ∀ c, d c = 0 → c = a) {b c : ℝ} (hb : a < b) (hc : a < c)
    (h : 0 < d b) : 0 < d c := by
  by_contra n
  have := isPreconnected_Ioi (a := a) |>.intermediate_value (mem_Ioi.mpr hc) (mem_Ioi.mpr hb) hd.continuousOn
  obtain ⟨t, ht, e⟩ := this ⟨not_lt.mp n, h.le⟩
  exact (mem_Ioi.mp ht).ne' (z t e)

theorem pos_left {d : ℝ → ℝ} {a : ℝ} (hd : Continuous d) (z : ∀ c, d c = 0 → c = a) {b c : ℝ} (hb : b < a) (hc : c < a)
    (h : 0 < d b) : 0 < d c :=
  neg_neg c ▸ pos_right (d := fun t => d (-t)) (a := -a) (hd.comp continuous_neg) (fun c e => by have := z _ e; linarith)
    (b := -b) (neg_lt_neg hb) (neg_lt_neg hc) (by simpa using h)

section
variable {D E : P.Line} (x : P.Sweep D) (y : P.Sweep E) (hDE : ¬P.Par D E) {L M : P.Line} {p q r : A}

/-- The height of L over c. -/
def height (L : P.Line) (c : ℝ) : ℝ := y.f (x.on L c)

theorem height_cont (h : ¬P.Par L D) : Continuous (height x y L) := y.cont.comp (x.on_line h)
theorem height_f (h : ¬P.Par L D) (a : p ∈ P.pts L) : height x y L (x.f p) = y.f p := congrArg y.f (x.on_f h a)
include hDE in
theorem height_eq (h : ¬P.Par L D) (e : height x y L (x.f p) = y.f p) : p ∈ P.pts L := by
  rw [← pair_inj x y hDE (x.f_on h (x.f p)) e]; exact x.on_mem h _

include hDE in
/-- If L lies above M on both sides of a common point, then some parallel to L
meets M twice. -/
theorem not_above (hL : ¬P.Par L D) (hM : ¬P.Par M D) (pL : p ∈ P.pts L) (pM : p ∈ P.pts M) (ne : L ≠ M) {b c : ℝ} (hb : b < x.f p) (hc : x.f p < c)
    (h1 : height x y M b < height x y L b) : ¬height x y M c < height x y L c := by
  intro h2
  -- the parallel through the point t below p
  let V := P.parallel D p
  have hV : ¬P.Par V E := fun g => hDE ((par_parallel D p).symm.trans g)
  let q : ℝ → A := fun t => y.on V (y.f p - t)
  have q0 : q 0 = p := by simp only [q, sub_zero]; exact y.on_f hV (P.parallel_mem D p)
  have qc : Continuous q := (y.on_line hV).comp (continuous_const.sub continuous_id)
  have xq (t : ℝ) : x.f (q t) = x.f p := (x.mem_iff.mp (y.on_mem hV _)).symm
  have yq (t : ℝ) : y.f (q t) = y.f p - t := y.f_on hV _
  have np (t : ℝ) : ¬P.Par (P.parallel L (q t)) D := fun g => hL ((par_parallel L _).symm.trans g)
  have hc' (a : ℝ) : Continuous fun t => height x y (P.parallel L (q t)) a := by
    refine y.cont.comp (x.on_cont.comp_continuous (f := fun t => (P.parallel L (q t), a)) ?_ np)
    exact (P.parallel_cont.comp (continuous_const.prodMk qc)).prodMk continuous_const
  have L0 : P.parallel L (q 0) = L := by rw [q0, parallel_eq pL]
  have ev (a : ℝ) (h : height x y M a < height x y L a) : ∀ᶠ t in 𝓝 (0:ℝ), height x y M a < height x y (P.parallel L (q t)) a :=
    (hc' a).continuousAt.eventually (lt_mem_nhds (by simpa only [L0] using h))
  obtain ⟨t, ht, t1, t2⟩ : ∃ t : ℝ, 0 < t ∧ height x y M b < height x y (P.parallel L (q t)) b ∧
      height x y M c < height x y (P.parallel L (q t)) c := by
    have a := ((ev b h1).and (ev c h2)).filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    obtain ⟨t, a, b⟩ := (a.and self_mem_nhdsWithin).exists
    exact ⟨t, b, a⟩
  let N := P.parallel L (q t)
  let d : ℝ → ℝ := fun a => height x y N a - height x y M a
  have dc : Continuous d := (height_cont x y (np t)).sub (height_cont x y hM)
  have low : d (x.f p) < 0 := by
    have e1 : height x y N (x.f p) = y.f p - t := by
      rw [← xq t, height_f x y (np t) (P.parallel_mem _ _), yq]
    simp only [d, e1, height_f x y hM pM]; linarith
  obtain ⟨a1, m1, z1⟩ := intermediate_value_Icc' hb.le dc.continuousOn ⟨low.le, (sub_pos.mpr t1).le⟩
  obtain ⟨a2, m2, z2⟩ := intermediate_value_Icc hc.le dc.continuousOn ⟨low.le, (sub_pos.mpr t2).le⟩
  have on (a : ℝ) (z : d a = 0) : x.on N a ∈ P.pts N ∧ x.on N a ∈ P.pts M := by
    refine ⟨x.on_mem (np t) a, height_eq x y hDE hM ?_⟩
    rw [x.f_on (np t)]
    exact (sub_eq_zero.mp z).symm
  have lt : a1 < a2 := by
    rcases (m1.2.trans m2.1).lt_or_eq with h | h
    · exact h
    · have e : a1 = x.f p := le_antisymm m1.2 (h ▸ m2.1)
      rw [e] at z1; exact absurd z1 low.ne
  have NM : N = M := by
    by_contra n
    have := only n (on a1 z1).1 (on a1 z1).2 (on a2 z2).1 (on a2 z2).2
    have := congrArg x.f this
    rw [x.f_on (np t), x.f_on (np t)] at this
    exact lt.ne this
  exact ne (((par_parallel L (q t)).symm.trans (.inl NM)).eq pL pM)

include hDE in
/-- Two lines cross at a common point. -/
theorem cross (hL : ¬P.Par L D) (hM : ¬P.Par M D) (pL : p ∈ P.pts L) (pM : p ∈ P.pts M) (ne : L ≠ M) :
    ∃ s : SignType, s ≠ 0 ∧ ∀ c, SignType.sign (height x y L c - height x y M c) = s * SignType.sign (c - x.f p) := by
  let d : ℝ → ℝ := fun c => height x y L c - height x y M c
  have dc : Continuous d := (height_cont x y hL).sub (height_cont x y hM)
  have z (c : ℝ) (e : d c = 0) : c = x.f p := by
    have m : x.on L c ∈ P.pts M := height_eq x y hDE hM (by rw [x.f_on hL]; exact (sub_eq_zero.mp e).symm)
    rw [← only ne (x.on_mem hL c) m pL pM, x.f_on hL]
  have z' (c : ℝ) (e : -d c = 0) : c = x.f p := z c (neg_eq_zero.mp e)
  have d0 : d (x.f p) = 0 := by simp only [d, height_f x y hL pL, height_f x y hM pM, sub_self]
  have up {b c : ℝ} (hb : b < x.f p) (hc : x.f p < c) : ¬(0 < d b ∧ 0 < d c) := fun h =>
    not_above x y hDE hL hM pL pM ne hb hc (sub_pos.mp h.1) (sub_pos.mp h.2)
  have down {b c : ℝ} (hb : b < x.f p) (hc : x.f p < c) : ¬(d b < 0 ∧ d c < 0) := fun h =>
    not_above x y hDE hM hL pM pL ne.symm hb hc (sub_neg.mp h.1) (sub_neg.mp h.2)
  have l1 : x.f p - 1 < x.f p := by linarith
  have r1 : x.f p < x.f p + 1 := by linarith
  have nz : d (x.f p + 1) ≠ 0 := fun e => r1.ne' (z _ e)
  have nz' : d (x.f p - 1) ≠ 0 := fun e => l1.ne (z _ e)
  rcases nz.lt_or_gt with h | h
  · refine ⟨-1, by decide, fun c => ?_⟩
    change SignType.sign (d c) = _
    rcases lt_trichotomy c (x.f p) with hc | rfl | hc
    · have : 0 < d c := by
        have a : 0 < d (x.f p - 1) := (nz'.lt_or_gt).resolve_left fun g => down l1 r1 ⟨g, h⟩
        exact pos_left dc z l1 hc a
      rw [sign_pos this, sign_neg (sub_neg.mpr hc)]; decide
    · rw [d0]; simp
    · have : 0 < -d c := pos_right (d := fun t => -d t) dc.neg z' r1 hc (neg_pos.mpr h)
      rw [sign_neg (neg_pos.mp this), sign_pos (sub_pos.mpr hc)]; decide
  · refine ⟨1, by decide, fun c => ?_⟩
    change SignType.sign (d c) = _
    rcases lt_trichotomy c (x.f p) with hc | rfl | hc
    · have : 0 < -d c := by
        have a : 0 < -d (x.f p - 1) := neg_pos.mpr ((nz'.lt_or_gt).resolve_right fun g => up l1 r1 ⟨g, h⟩)
        exact pos_left (d := fun t => -d t) dc.neg z' l1 hc a
      rw [sign_neg (neg_pos.mp this), sign_neg (sub_neg.mpr hc)]; decide
    · rw [d0]; simp
    · rw [sign_pos (pos_right dc z r1 hc h), sign_pos (sub_pos.mpr hc)]; decide

/-! ## The sign of a triple -/

open Classical in
/-- Above or below the line pq, read from left to right; or left or right of a
vertical line. -/
noncomputable def side (p q r : A) : SignType :=
  if x.f p = x.f q then SignType.sign (y.f q - y.f p) * SignType.sign (x.f p - x.f r)
  else SignType.sign (x.f q - x.f p) * SignType.sign (y.f r - height x y (P.join p q) (x.f r))

theorem sign_flip (a b : ℝ) : SignType.sign (a - b) = -SignType.sign (b - a) := by rw [← Left.sign_neg, neg_sub]

theorem steep (h : x.f p ≠ x.f q) : ¬P.Par (P.join p q) D := by
  have ne : p ≠ q := fun e => h (congrArg x.f e)
  intro g
  apply h
  rw [x.same, ← P.parallel_unique (P.join_mem ne).1 g, ← P.parallel_unique (P.join_mem ne).2 g]

include hDE in
theorem side_zero (ne : p ≠ q) : side x y p q r = 0 ↔ r ∈ P.pts (P.join p q) := by
  unfold side
  split
  · rename_i h
    have hy : y.f q - y.f p ≠ 0 := fun e => ne (pair_inj x y hDE h (sub_eq_zero.mp e).symm)
    have J : P.join p q = P.parallel D p := (P.join_unique ne (P.parallel_mem D p) (x.mem_iff.mpr h)).symm
    rw [J, x.mem_iff, mul_eq_zero, sign_eq_zero_iff, sign_eq_zero_iff, sub_eq_zero (a := x.f p)]
    exact or_iff_right hy
  · rename_i h
    have np := steep x h
    rw [mul_eq_zero, sign_eq_zero_iff, sign_eq_zero_iff, sub_eq_zero, sub_eq_zero]
    refine (or_iff_right (fun e => h e.symm)).trans ⟨fun e => height_eq x y hDE np e.symm, fun m => (height_f x y np m).symm⟩

theorem side_swap (p q r : A) : side x y q p r = -side x y p q r := by
  unfold side
  by_cases h : x.f p = x.f q
  · rw [if_pos h.symm, if_pos h, ← h, sign_flip (y.f p), neg_mul]
  · rw [if_neg (fun e => h e.symm), if_neg h, sign_flip (x.f p), neg_mul, P.join_comm q p fun e => h (congrArg x.f e.symm)]

theorem side_self (p r : A) : side x y p p r = 0 := by
  unfold side; rw [if_pos rfl, sub_self, sign_zero, zero_mul]

theorem side_of_ne (h : x.f p ≠ x.f q) (r : A) :
    side x y p q r = SignType.sign (x.f q - x.f p) * SignType.sign (y.f r - height x y (P.join p q) (x.f r)) := if_neg h
theorem side_of_eq (h : x.f p = x.f q) (r : A) :
    side x y p q r = SignType.sign (y.f q - y.f p) * SignType.sign (x.f p - x.f r) := if_pos h

include hDE in
theorem side_cyc (p q r : A) : side x y q r p = side x y p q r := by
  by_cases pq : p = q
  · subst pq
    rw [side_self]
    by_cases pr : p = r
    · subst pr; exact side_self x y p p
    · exact (side_zero x y hDE pr).mpr (P.join_mem pr).1
  by_cases col : r ∈ P.pts (P.join p q)
  · rw [(side_zero x y hDE pq).mpr col]
    by_cases qr : q = r
    · subst qr; exact side_self x y q p
    · refine (side_zero x y hDE qr).mpr ?_
      rw [← P.join_unique qr (P.join_mem pq).2 col]; exact (P.join_mem pq).1
  have qr : q ≠ r := fun e => col (e ▸ (P.join_mem pq).2)
  have m1 := (P.join_mem pq).1
  have m2 := (P.join_mem pq).2
  have n1 := (P.join_mem qr).1
  have n2 := (P.join_mem qr).2
  have com (a b : SignType) : -a * b = b * -a := by rw [neg_mul, mul_neg, mul_comm]
  by_cases h1 : x.f p = x.f q
  · have h2 : x.f q ≠ x.f r := fun e => col (by
      rw [← P.join_unique pq (P.parallel_mem D p) (x.mem_iff.mpr h1), x.mem_iff, h1, e])
    rw [side_of_eq x y h1, side_of_ne x y h2, h1, height_f x y (steep x h2) n1, sign_flip (y.f p), sign_flip (x.f r), neg_mul_neg, mul_comm]
  · have np := steep x h1
    by_cases h2 : x.f q = x.f r
    · rw [side_of_eq x y h2, side_of_ne x y h1, ← h2, height_f x y np m2, mul_comm]
    · have nq := steep x h2
      rw [side_of_ne x y h1, side_of_ne x y h2]
      by_cases h3 : x.f p = x.f r
      · have e : height x y (P.join q r) (x.f p) = y.f r := by rw [h3]; exact height_f x y nq n2
        have e' : height x y (P.join p q) (x.f r) = y.f p := by rw [← h3]; exact height_f x y np m1
        rw [e, e', ← h3, sign_flip (x.f p), sign_flip (y.f p), neg_mul_neg]
      · have ne : P.join p q ≠ P.join q r := fun e => col (e ▸ n2)
        obtain ⟨s, -, hs⟩ := cross x y hDE np nq m2 n1 ne
        rw [← height_f x y nq n2, ← height_f x y np m1, hs (x.f p), sign_flip (height x y (P.join q r) (x.f r)), hs (x.f r), sign_flip (x.f p)]
        generalize SignType.sign (x.f q - x.f p) = a
        generalize SignType.sign (x.f r - x.f q) = b
        clear hs
        revert s a b; decide

theorem side_near (h : x.f p ≠ x.f q) (nz : side x y p q r ≠ 0) :
    ∀ᶠ t in 𝓝 (p, q, r), side x y t.1 t.2.1 t.2.2 = side x y p q r := by
  let G : A × A × A → ℝ := fun t => (x.f t.2.1 - x.f t.1) * (y.f t.2.2 - height x y (P.join t.1 t.2.1) (x.f t.2.2))
  have cx : Continuous fun t : A × A × A => x.f t.1 := x.cont.comp continuous_fst
  have cq : Continuous fun t : A × A × A => x.f t.2.1 := x.cont.comp (continuous_fst.comp continuous_snd)
  have cr : Continuous fun t : A × A × A => t.2.2 := continuous_snd.comp continuous_snd
  have op : IsOpen {t : A × A × A | x.f t.1 ≠ x.f t.2.1} := isOpen_ne_fun cx cq
  have ev : ∀ᶠ t in 𝓝 (p, q, r), x.f t.1 ≠ x.f t.2.1 := op.mem_nhds h
  have cj : ContinuousOn (fun t : A × A × A => P.join t.1 t.2.1) {t | x.f t.1 ≠ x.f t.2.1} :=
    P.join_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn fun t ht e => ht (congrArg x.f e)
  have ch : ContinuousOn (fun t : A × A × A => height x y (P.join t.1 t.2.1) (x.f t.2.2)) {t | x.f t.1 ≠ x.f t.2.1} :=
    y.cont.comp_continuousOn (x.on_cont.comp (cj.prodMk (x.cont.comp cr).continuousOn) fun t ht => steep x ht)
  have cG : ContinuousAt G (p, q, r) := by
    have : ContinuousOn G {t | x.f t.1 ≠ x.f t.2.1} :=
      (cq.sub cx).continuousOn.mul ((y.cont.comp cr).continuousOn.sub ch)
    exact this.continuousAt (op.mem_nhds h)
  have eG {t : A × A × A} (ht : x.f t.1 ≠ x.f t.2.1) : side x y t.1 t.2.1 t.2.2 = SignType.sign (G t) := by
    rw [side_of_ne x y ht, ← sign_mul]
  have nG : G (p, q, r) ≠ 0 := fun e => nz (by rw [eG (t := (p, q, r)) h, e, sign_zero])
  have cs : ContinuousAt (fun t => SignType.sign (G t)) (p, q, r) := (continuousAt_sign_of_ne_zero nG).comp cG
  filter_upwards [ev, cs.eventually (IsOpen.mem_nhds (isOpen_discrete {SignType.sign (G (p, q, r))}) rfl)] with t h1 h2
  rw [eG h1, eG (t := (p, q, r)) h]; exact h2
end

/-- Every topological affine plane can be oriented. -/
theorem exists_orientation (P : AffinePlane A) : Nonempty P.Orientation := by
  obtain ⟨D⟩ : Nonempty P.Line := ⟨P.join P.triangle.choose P.triangle.choose⟩
  obtain ⟨E, h⟩ := exists_not_par D
  obtain ⟨x⟩ := P.exists_sweep D
  obtain ⟨y⟩ := P.exists_sweep E
  have hDE : ¬P.Par D E := fun g => h g.symm
  refine ⟨⟨side x y, side_swap x y, side_cyc x y hDE, side_zero x y hDE, fun s hs => ?_⟩⟩
  rw [isOpen_iff_mem_nhds]
  rintro ⟨p, q, r⟩ e
  have e : side x y p q r = s := e
  have nz : side x y p q r ≠ 0 := e ▸ hs
  by_cases h : x.f p = x.f q
  · have h' : x.f q ≠ x.f r := fun g => nz (by rw [side_of_eq x y h, h, g, sub_self, sign_zero, mul_zero])
    have c : Continuous fun t : A × A × A => (t.2.1, t.2.2, t.1) := by fun_prop
    have := (c.tendsto (p, q, r)).eventually (side_near x y (r := p) h' (by rwa [side_cyc x y hDE]))
    filter_upwards [this] with t ht
    simp only [side_cyc x y hDE] at ht
    exact ht.trans e
  · filter_upwards [side_near x y h nz] with t ht
    exact ht.trans e

/-! ## Consequences for lines -/

namespace Orientation
variable (o : P.Orientation) {L : P.Line} {p q r : A}

theorem self (p r : A) : o.χ p p r = 0 := by
  have := o.swap p p r
  revert this; generalize o.χ p p r = a; revert a; decide

theorem ne_of (h : o.χ p q r ≠ 0) : p ≠ q := fun e => h (by rw [e, o.self])
theorem off (h : o.χ p q r ≠ 0) : r ∉ P.pts (P.join p q) := fun e => h ((o.zero (o.ne_of h)).mpr e)

theorem near (h : o.χ p q r ≠ 0) : ∀ᶠ t in 𝓝 (p, q, r), o.χ t.1 t.2.1 t.2.2 = o.χ p q r := (o.loc _ h).mem_nhds rfl

theorem contAt (h : o.χ p q r ≠ 0) : ContinuousAt (fun t : A × A × A => o.χ t.1 t.2.1 t.2.2) (p, q, r) :=
  continuousAt_const.congr (by filter_upwards [o.near h] with t ht using ht.symm)

/-- Two points of a line and a point off it, in either order along the line. -/
theorem line_ne (hp : p ∈ P.pts L) (hq : q ∈ P.pts L) (ne : p ≠ q) (hr : r ∉ P.pts L) : o.χ p q r ≠ 0 := by
  rw [Ne, o.zero ne, ← P.join_unique ne hp hq]; exact hr

/-- The sign only depends on the order along the line. -/
theorem along {φ : ℝ → A} (cφ : Continuous φ) (iφ : Function.Injective φ) (mem : ∀ s, φ s ∈ P.pts L) (hr : r ∉ P.pts L) {s t s' t' : ℝ}
    (h : s < t) (h' : s' < t') : o.χ (φ s) (φ t) r = o.χ (φ s') (φ t') r := by
  have conv : Convex ℝ {c : ℝ × ℝ | c.1 < c.2} := by
    intro a ha b hb u v hu hv e
    simp only [mem_setOf_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at *
    rcases hu.eq_or_lt with rfl | hu
    · have : v = 1 := by linarith
      subst this; linarith
    · nlinarith [mul_lt_mul_of_pos_left ha hu, mul_le_mul_of_nonneg_left hb.le hv]
  have c : ContinuousOn (fun c : ℝ × ℝ => o.χ (φ c.1) (φ c.2) r) {c | c.1 < c.2} := by
    intro c hc
    have nz := o.line_ne (mem c.1) (mem c.2) (fun e => (ne_of_lt hc) (iφ e)) hr
    have g : Continuous fun c : ℝ × ℝ => (φ c.1, φ c.2, r) := by fun_prop
    exact (ContinuousAt.comp (f := fun c : ℝ × ℝ => (φ c.1, φ c.2, r)) (o.contAt nz) g.continuousAt).continuousWithinAt
  exact conv.isPreconnected.constant c (x := (s, t)) (y := (s', t')) h h'

/-- Points on different sides of t on a line through t lie on different sides
of any other line through t. -/
theorem across {φ : ℝ → A} (cφ : Continuous φ) (iφ : Function.Injective φ) (mem : ∀ s, φ s ∈ P.pts L) {a : A} (ha : a ∉ P.pts L)
    {s t u : ℝ} (h : s < t) (h' : t < u) : o.χ a (φ t) (φ u) = -o.χ a (φ t) (φ s) := by
  have e := o.along cφ iφ mem ha h h'
  rw [← o.cyc a (φ t) (φ u), ← e, ← o.cyc (φ s) (φ t) a, o.swap a (φ t)]

/-- The sign is constant on each side of a line. -/
theorem side_const (h : p ≠ q) {z w : A} (j : JoinedIn (P.pts (P.join p q))ᶜ z w) : o.χ p q z = o.χ p q w := by
  obtain ⟨γ, hγ⟩ := j
  have c : Continuous fun t => o.χ p q (γ t) := by
    rw [continuous_iff_continuousAt]
    intro t
    have g : Continuous fun t => (p, q, γ t) := by fun_prop
    exact ContinuousAt.comp (f := fun t => (p, q, γ t)) (o.contAt fun e => hγ t ((o.zero h).mp e)) g.continuousAt
  have := isPreconnected_univ.constant c.continuousOn (mem_univ (0 : unitInterval)) (mem_univ 1)
  simpa using this
end Orientation
end AffinePlane
end MRCN.Plane
