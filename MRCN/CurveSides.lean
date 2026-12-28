import MRCN.CurveMeet
import MRCN.SideOrder

/-! # The two sides of a curve across the disk
The upper side of a curve is what can be reached, without touching the curve,
from the circle on the left of its last point. Two curves with different
ends change sides exactly at their common point. Two curves with the same
ends lie on opposite sides of each other.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk
open Antipodal
variable {R : ℝ}

def turnLeft (p : Pt) : Pt := (-p.2, p.1)

theorem disk_convex (R : ℝ) : Convex ℝ {x : Pt | normSq x ≤ R} := by
  intro x hx y hy a b ha hb ab
  simp only [Set.mem_setOf_eq, normSq] at hx hy ⊢
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have e : b = 1 - a := by linarith
  subst e
  have k := mul_nonneg ha hb
  have k1 := mul_nonneg k (sq_nonneg (x.1 - y.1))
  have k2 := mul_nonneg k (sq_nonneg (x.2 - y.2))
  have l1 := mul_le_mul_of_nonneg_left hx ha
  have l2 := mul_le_mul_of_nonneg_left hy hb
  linear_combination k1 + k2 + l1 + l2

namespace Curve
variable (C D : Curve R)

/-- The closed disk without the curve. -/
def off : Set Pt := {x | normSq x ≤ R ∧ ∀ t, C.path t ≠ x}

theorem ends (t : unitInterval) : t = 0 ∨ t = 1 ∨ interior t := by
  by_cases a : t = 0
  · exact .inl a
  by_cases b : t = 1
  · exact .inr (.inl b)
  exact .inr (.inr ⟨unitInterval.pos_iff_ne_zero.2 a, unitInterval.lt_one_iff_ne_one.2 b⟩)

theorem rim0 : normSq (C.path 0) = R := by
  rw [C.start]
  have := C.rim
  simp only [normSq, Prod.fst_neg, Prod.snd_neg, neg_sq] at this ⊢
  exact this

theorem in_disk (t : unitInterval) : normSq (C.path t) ≤ R := by
  rcases ends t with rfl | rfl | h
  · exact C.rim0.le
  · exact C.rim.le
  · exact (C.inner t h).le

theorem cr_end {t : unitInterval} (h : normSq (C.path t) = R) (q : Pt) :
    cr q (C.path t) = cr q (C.path 1) ∨ cr q (C.path t) = -cr q (C.path 1) := by
  rcases ends t with rfl | rfl | i
  · right
    rw [C.start]
    simp only [cr, Prod.fst_neg, Prod.snd_neg]
    ring
  · exact .inl rfl
  · exact ((C.inner t i).ne h).elim

theorem cr_self (p : Pt) : cr p p = 0 := by unfold cr; ring

theorem rim_off {q : Pt} (hq : normSq q = R) (h : cr (C.path 1) q ≠ 0) : q ∈ C.off := by
  refine ⟨hq.le, fun t e => h ?_⟩
  rw [← e] at hq ⊢
  rcases C.cr_end hq (C.path 1) with a | a <;> rw [a, cr_self]
  exact neg_zero

theorem arc (hR : 0 < R) {q r : Pt} (hq : normSq q = R) (hr : normSq r = R) {s : ℝ}
    (a : 0 < s * cr (C.path 1) q) (b : 0 < s * cr (C.path 1) r) : JoinedIn C.off q r := by
  let p := C.path 1
  let H : Set Pt := {x | 0 < s * cr p x}
  have cH : Convex ℝ H := by
    intro x hx y hy a b ha hb ab
    have e : s * cr p (a • x + b • y) = a * (s * cr p x) + b * (s * cr p y) := by
      simp only [cr, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    change 0 < s * cr p (a • x + b • y)
    rw [e]
    have hx' : 0 < s * cr p x := hx
    have hy' : 0 < s * cr p y := hy
    rcases ha.eq_or_lt with z | pa
    · have : b = 1 := by linarith
      rw [← z, this]; linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos pa hx') (mul_nonneg hb hy'.le)
  have ns {x : Pt} (hx : x ∈ H) : 0 < normSq x := by
    by_contra c
    have c1 : x.1 = 0 := by unfold normSq at c; nlinarith [sq_nonneg x.1, sq_nonneg x.2]
    have c2 : x.2 = 0 := by unfold normSq at c; nlinarith [sq_nonneg x.1, sq_nonneg x.2]
    have : 0 < s * cr p x := hx
    simp [cr, c1, c2] at this
  let f : Pt → Pt := fun x => Real.sqrt (R / normSq x) • x
  have cn : Continuous normSq := by unfold normSq; fun_prop
  have cf : ContinuousOn f H :=
    (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.div cn.continuousOn fun x hx => (ns hx).ne')).smul continuousOn_id
  have fix {x : Pt} (hx : normSq x = R) : f x = x := by
    simp only [f, hx, div_self hR.ne', Real.sqrt_one, one_smul]
  have sub : f '' H ⊆ C.off := by
    rintro _ ⟨x, hx, rfl⟩
    have hn := ns hx
    apply C.rim_off
    · have : normSq (f x) = Real.sqrt (R / normSq x) ^ 2 * normSq x := by
        simp only [f, normSq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [this, Real.sq_sqrt (div_pos hR hn).le, div_mul_cancel₀ _ hn.ne']
    · have : cr (C.path 1) (f x) = Real.sqrt (R / normSq x) * cr (C.path 1) x := by
        simp only [f, cr, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [this]
      have hx' : 0 < s * cr (C.path 1) x := hx
      exact mul_ne_zero (Real.sqrt_pos.2 (div_pos hR hn)).ne' (right_ne_zero_of_mul hx'.ne')
  have := ((cH.isPathConnected ⟨q, a⟩).image' cf).joinedIn _ ⟨q, a, fix hq⟩ _ ⟨r, b, fix hr⟩
  exact this.mono sub

theorem near {x : Pt} (hx : x ∈ C.off) :
    ∃ ε > 0, ∀ y, normSq y ≤ R → dist y x < ε → JoinedIn C.off y x := by
  have op : IsOpen (Set.range C.path)ᶜ :=
    (isCompact_range C.path.continuous).isClosed.isOpen_compl
  obtain ⟨ε, pos, sub⟩ := Metric.isOpen_iff.1 op x (by rintro ⟨t, e⟩; exact hx.2 t e)
  refine ⟨ε, pos, fun y hy d => ?_⟩
  have cb : Convex ℝ (Metric.ball x ε) := by
    obtain ⟨u, v⟩ := x
    rw [← ball_prod_same, Real.ball_eq_Ioo, Real.ball_eq_Ioo]
    exact (convex_Ioo _ _).prod (convex_Ioo _ _)
  have c := cb.inter (disk_convex R)
  refine ((c.isPathConnected ⟨x, Metric.mem_ball_self pos, hx.1⟩).joinedIn y ⟨d, hy⟩ x
    ⟨Metric.mem_ball_self pos, hx.1⟩).mono ?_
  rintro z ⟨a, b⟩
  exact ⟨b, fun t e => sub a ⟨t, e⟩⟩

/-- A piece of a path in the disk that avoids the curve joins its ends. -/
theorem stretch (c : C(unitInterval, Pt)) (inside : ∀ t, normSq (c t) ≤ R) (a b : unitInterval)
    (av : ∀ r, (a ≤ r ∧ r ≤ b) ∨ (b ≤ r ∧ r ≤ a) → ∀ t, C.path t ≠ c r) :
    JoinedIn C.off (c a) (c b) := by
  let g : ℝ → Pt := fun r => c (Set.projIcc 0 1 zero_le_one r)
  have cg : Continuous g := c.continuous.comp continuous_projIcc
  have h := (((convex_uIcc (a : ℝ) b).isPathConnected ⟨a, Set.left_mem_uIcc⟩).image' (f := g)
    cg.continuousOn).joinedIn (c a) ⟨a, Set.left_mem_uIcc, by simp [g]⟩ (c b)
      ⟨b, Set.right_mem_uIcc, by simp [g]⟩
  refine h.mono ?_
  rintro _ ⟨r, hr, rfl⟩
  have bd : r ∈ Set.Icc (0 : ℝ) 1 := by
    rcases Set.mem_uIcc.1 hr with h | h
    · exact ⟨a.2.1.trans h.1, h.2.trans b.2.2⟩
    · exact ⟨b.2.1.trans h.1, h.2.trans a.2.2⟩
  have e : g r = c ⟨r, bd⟩ := congrArg c (Set.projIcc_of_mem _ bd)
  rw [e]
  exact ⟨inside _, av ⟨r, bd⟩ (Set.mem_uIcc.1 hr)⟩

def Above (x : Pt) : Prop := JoinedIn C.off x (turnLeft (C.path 1))

open scoped Classical in
def sgn (x : Pt) : SignType :=
  if ∃ t, C.path t = x then 0 else if C.Above x then 1 else -1

theorem sgn_zero {x : Pt} : C.sgn x = 0 ↔ ∃ t, C.path t = x := by
  unfold sgn
  split
  · next h => exact ⟨fun _ => h, fun _ => rfl⟩
  · split <;> simp_all

theorem sgn_off {x : Pt} (h : ∀ t, C.path t ≠ x) : C.sgn x ≠ 0 := fun e =>
  (C.sgn_zero.1 e).elim h

theorem sgn_joined {x y : Pt} (h : JoinedIn C.off x y) : C.sgn x = C.sgn y := by
  have a : ¬∃ t, C.path t = x := fun ⟨t, e⟩ => h.source_mem.2 t e
  have b : ¬∃ t, C.path t = y := fun ⟨t, e⟩ => h.target_mem.2 t e
  have c : C.Above x ↔ C.Above y := ⟨fun k => h.symm.trans k, fun k => h.trans k⟩
  simp only [sgn, if_neg a, if_neg b]
  by_cases k : C.Above x
  · rw [if_pos k, if_pos (c.1 k)]
  · rw [if_neg k, if_neg fun l => k (c.2 l)]

theorem left_rim : normSq (turnLeft (C.path 1)) = R := by
  have := C.rim
  simp only [normSq, turnLeft] at this ⊢
  linarith

theorem left_cr : cr (C.path 1) (turnLeft (C.path 1)) = R := by
  have := C.rim
  simp only [normSq, turnLeft, cr] at this ⊢
  linarith

theorem sgn_up (hR : 0 < R) {q : Pt} (hq : normSq q = R) (h : 0 < cr (C.path 1) q) :
    C.sgn q = 1 := by
  have a : C.Above q := C.arc hR hq C.left_rim (s := 1) (by simpa using h)
    (by rw [C.left_cr]; simpa using hR)
  rw [sgn, if_neg (fun ⟨t, e⟩ => a.source_mem.2 t e), if_pos a]

theorem sgn_down (hR : 0 < R) {q : Pt} (hq : normSq q = R) (h : cr (C.path 1) q < 0) :
    C.sgn q = -1 := by
  have o := C.rim_off hq h.ne
  have a : ¬C.Above q := by
    intro a
    let γ := a.symm.somePath
    obtain ⟨s, t, e⟩ := C.meets γ.toContinuousMap
      (fun t => (a.symm.somePath_mem t).1)
      (by simpa [γ] using C.left_rim) (by simpa [γ] using hq)
      (by simpa [γ, C.left_cr] using hR) (by simpa [γ] using h)
    exact (a.symm.somePath_mem t).2 s e
  rw [sgn, if_neg (fun ⟨t, e⟩ => o.2 t e), if_neg a]

theorem sgn_near {x : Pt} (hx : x ∈ C.off) :
    ∃ ε > 0, ∀ y, normSq y ≤ R → dist y x < ε → C.sgn y = C.sgn x := by
  obtain ⟨ε, pos, h⟩ := C.near hx
  exact ⟨ε, pos, fun y a b => C.sgn_joined (h y a b)⟩

end Curve

abbrev Open (R : ℝ) := {x : Pt // normSq x < R}

theorem Curve.open_sgn (C : Curve R) {e : SignType} (he : e ≠ 0) :
    IsOpen {x : Open R | C.sgn x.1 = e} := by
  rw [Metric.isOpen_iff]
  intro x hx
  have hx' : C.sgn x.1 = e := hx
  obtain ⟨ε, pos, h⟩ := C.sgn_near (x := x.1)
    ⟨x.2.le, fun t eq => he (hx'.symm.trans (C.sgn_zero.2 ⟨t, eq⟩))⟩
  exact ⟨ε, pos, fun y hy => (h y.1 y.2.le hy).trans hx'⟩

private theorem ball_convex (R : ℝ) : Convex ℝ {x : Pt | normSq x < R} := by
  intro x hx y hy a b ha hb ab
  let S := max (normSq x) (normSq y)
  have h : normSq (a • x + b • y) ≤ S := disk_convex S (show normSq x ≤ S from le_max_left _ _)
    (show normSq y ≤ S from le_max_right _ _) ha hb ab
  change normSq (a • x + b • y) < R
  exact h.trans_lt (max_lt hx hy)

theorem open_connected (R : ℝ) : IsPreconnected (Set.univ : Set (Open R)) := by
  have := (ball_convex R).isPreconnected
  exact (isPreconnected_iff_preconnectedSpace.1 this).isPreconnected_univ

/-- The open disk stays connected after removing a point: it is a union of
four overlapping convex pieces. -/
theorem open_punctured (z : Open R) : IsPreconnected ({z}ᶜ : Set (Open R)) := by
  have emb : Topology.IsInducing (Subtype.val : Open R → Pt) := Topology.IsInducing.subtypeVal
  rw [← emb.isPreconnected_image]
  let O : Set Pt := {x | normSq x < R}
  let A : Set Pt := O ∩ {x | x.1 < z.1.1}
  let B : Set Pt := O ∩ {x | z.1.1 < x.1}
  let U : Set Pt := O ∩ {x | x.2 < z.1.2}
  let V : Set Pt := O ∩ {x | z.1.2 < x.2}
  have cO := ball_convex R
  have cA : IsPreconnected A :=
    (cO.inter (convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ).isLinear _)).isPreconnected
  have cB : IsPreconnected B :=
    (cO.inter (convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear _)).isPreconnected
  have cU : IsPreconnected U :=
    (cO.inter (convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear _)).isPreconnected
  have cV : IsPreconnected V :=
    (cO.inter (convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear _)).isPreconnected
  have oO : IsOpen O := isOpen_lt (by unfold normSq; fun_prop) continuous_const
  obtain ⟨ε, pos, sub⟩ := Metric.isOpen_iff.1 oO z.1 z.2
  have pt (s t : ℝ) (hs : |s| < ε) (ht : |t| < ε) : (z.1.1 + s, z.1.2 + t) ∈ O := by
    apply sub
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    simpa using ⟨hs, ht⟩
  have h2 : |ε / 2| < ε := by rw [abs_of_pos (by linarith)]; linarith
  have h2' : |-(ε / 2)| < ε := by rwa [abs_neg]
  have AU : IsPreconnected (A ∪ U) := IsPreconnected.union (z.1.1 + -(ε/2), z.1.2 + -(ε/2))
    ⟨pt _ _ h2' h2', by simpa using pos⟩ ⟨pt _ _ h2' h2', by simpa using pos⟩ cA cU
  have AUV : IsPreconnected (A ∪ U ∪ V) := IsPreconnected.union (z.1.1 + -(ε/2), z.1.2 + ε/2)
    (.inl ⟨pt _ _ h2' h2, by simpa using pos⟩) ⟨pt _ _ h2' h2, by simpa using pos⟩ AU cV
  have all : IsPreconnected (A ∪ U ∪ V ∪ B) := IsPreconnected.union (z.1.1 + ε/2, z.1.2 + ε/2)
    (.inr ⟨pt _ _ h2 h2, by simpa using pos⟩) ⟨pt _ _ h2 h2, by simpa using pos⟩ AUV cB
  convert all using 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    by_cases a : y.1.1 = z.1.1
    · have b : y.1.2 ≠ z.1.2 := fun b => hy (Subtype.ext (Prod.ext a b))
      rcases lt_or_gt_of_ne b with b | b
      · exact .inl (.inl (.inr ⟨y.2, b⟩))
      · exact .inl (.inr ⟨y.2, b⟩)
    · rcases lt_or_gt_of_ne a with a | a
      · exact .inl (.inl (.inl ⟨y.2, a⟩))
      · exact .inr ⟨y.2, a⟩
  · intro h
    have key : x ∈ O ∧ x ≠ z.1 := by
      rcases h with ((h | h) | h) | h <;> refine ⟨h.1, ?_⟩ <;> rintro rfl <;>
        exact absurd h.2 (by simp)
    exact ⟨⟨x, key.1⟩, fun e => key.2 (congrArg Subtype.val e), rfl⟩

/-- The last point of an oriented curve lies on the right half of the circle. -/
def RightEnd (p : Pt) : Prop := 0 < p.1 ∨ (p.1 = 0 ∧ 0 < p.2)

theorem cr_pos {p q : Pt} (hp : normSq p = R) (hq : normSq q = R) (rp : RightEnd p)
    (rq : RightEnd q) (h : p.2 < q.2) : 0 < cr p q := by
  unfold normSq at hp hq
  unfold cr
  have p0 : 0 ≤ p.1 := rp.elim le_of_lt fun a => a.1.ge
  have q0 : 0 ≤ q.1 := rq.elim le_of_lt fun a => a.1.ge
  rcases le_or_gt 0 p.2 with a | a
  · have : q.1 < p.1 := by nlinarith
    nlinarith
  have p1 : 0 < p.1 := rp.elim id fun b => absurd b.2 a.not_gt
  rcases le_or_gt 0 q.2 with b | b
  · rcases q0.eq_or_lt with c | c
    · have : 0 < q.2 := rq.elim (fun d => absurd c.symm d.ne') fun d => d.2
      rw [← c]; nlinarith
    · nlinarith [mul_pos (neg_pos.2 a) c, mul_nonneg p1.le b]
  · have : p.1 < q.1 := by nlinarith
    nlinarith

theorem same_end {p q : Pt} (hp : normSq p = R) (hq : normSq q = R) (rp : RightEnd p)
    (rq : RightEnd q) (h : p.2 = q.2) : p = q := by
  unfold normSq at hp hq
  have p0 : 0 ≤ p.1 := rp.elim le_of_lt fun a => a.1.ge
  have q0 : 0 ≤ q.1 := rq.elim le_of_lt fun a => a.1.ge
  refine Prod.ext ?_ h
  have : p.1 ^ 2 = q.1 ^ 2 := by rw [h] at hp; linarith
  exact (sq_eq_sq₀ p0 q0).1 this

theorem cr_comm (p q : Pt) : cr p q = -cr q p := by unfold cr; ring

theorem cr_neg (p q : Pt) : cr p (-q) = -cr p q := by
  simp only [cr, Prod.fst_neg, Prod.snd_neg]; ring

namespace Curve
variable {C D : Curve R}

/-- Away from the single common point, one curve avoids the other. -/
theorem avoid (cr0 : cr (C.path 1) (D.path 1) ≠ 0) {t₀ : unitInterval}
    (only : ∀ t u, interior t → interior u → C.path t = D.path u → t = t₀)
    {r : unitInterval} (hr : r ≠ t₀) (u : unitInterval) : D.path u ≠ C.path r := by
  intro e
  have hD := fun h => D.cr_end (t := u) h (C.path 1)
  rcases ends r with a | a | a
  · have rim : normSq (D.path u) = R := by rw [e, a]; exact C.rim0
    have z : cr (C.path 1) (D.path u) = 0 := by rw [e, a, C.start, cr_neg, cr_self, neg_zero]
    rcases hD rim with h | h <;> rw [z] at h
    · exact cr0 h.symm
    · exact cr0 (neg_eq_zero.1 h.symm)
  · have rim : normSq (D.path u) = R := by rw [e, a]; exact C.rim
    have z : cr (C.path 1) (D.path u) = 0 := by rw [e, a, cr_self]
    rcases hD rim with h | h <;> rw [z] at h
    · exact cr0 h.symm
    · exact cr0 (neg_eq_zero.1 h.symm)
  · have inn : normSq (D.path u) < R := by rw [e]; exact C.inner r a
    rcases ends u with b | b | b
    · rw [b, D.rim0] at inn; exact lt_irrefl _ inn
    · rw [b, D.rim] at inn; exact lt_irrefl _ inn
    · exact hr (only r u a b e.symm)

theorem before {t₀ : unitInterval} (av : ∀ r, r ≠ t₀ → ∀ u, D.path u ≠ C.path r)
    {t : unitInterval} (h : t < t₀) : D.sgn (C.path t) = D.sgn (-C.path 1) := by
  rw [← C.start]
  refine D.sgn_joined (D.stretch C.path C.in_disk t 0 fun r hr => av r ?_)
  rcases hr with a | a
  · exact ((a.2.trans unitInterval.nonneg').trans_lt h).ne
  · exact (a.2.trans_lt h).ne

theorem after {t₀ : unitInterval} (av : ∀ r, r ≠ t₀ → ∀ u, D.path u ≠ C.path r)
    {t : unitInterval} (h : t₀ < t) : D.sgn (C.path t) = D.sgn (C.path 1) := by
  refine D.sgn_joined (D.stretch C.path C.in_disk t 1 fun r hr => av r ?_)
  rcases hr with a | a
  · exact (h.trans_le a.1).ne'
  · exact (h.trans_le (unitInterval.le_one'.trans a.1)).ne'

theorem neg_rim : normSq (-C.path 1) = R := by rw [← C.start]; exact C.rim0

private theorem read {s : SignType} {t t₀ : unitInterval} {a b : SignType} (ab : a = -b)
    (hb : b ≠ 0) (l : t < t₀ → s = a) (m : t = t₀ → s = 0) (r : t₀ < t → s = b) :
    (s = a ↔ t < t₀) ∧ (s = b ↔ t₀ < t) := by
  subst ab
  have k1 : -b ≠ b := (by decide : ∀ b : SignType, b ≠ 0 → -b ≠ b) b hb
  have k2 : -b ≠ 0 := (by decide : ∀ b : SignType, b ≠ 0 → -b ≠ 0) b hb
  rcases lt_trichotomy t t₀ with h | h | h
  · simp [l h, h, h.not_gt, k1]
  · simp [m h, h, k2.symm, hb.symm]
  · simp [r h, h, h.not_gt, k1.symm]

theorem crossing (hR : 0 < R) (h : 0 < cr (C.path 1) (D.path 1)) (once : C.Once D) :
    ∃ t₀ u₀, interior t₀ ∧ interior u₀ ∧
      (∀ t, (D.sgn (C.path t) = 1 ↔ t < t₀) ∧ (D.sgn (C.path t) = -1 ↔ t₀ < t)) ∧
      ∀ u, (C.sgn (D.path u) = 1 ↔ u₀ < u) ∧ (C.sgn (D.path u) = -1 ↔ u < u₀) := by
  have h' : cr (D.path 1) (C.path 1) < 0 := by rw [cr_comm]; linarith
  rcases once with ⟨-, -, z, ⟨t₀, u₀, ht, hu, e, f⟩, uniq⟩ | ⟨same | opp, -⟩
  · have av (r) (hr : r ≠ t₀) := avoid (C := C) (D := D) h.ne' (t₀ := t₀) (r := r) (fun t u a b g =>
      C.inj ((uniq _ ⟨t, u, a, b, rfl, g.symm⟩).trans e.symm)) hr
    have av' (r) (hr : r ≠ u₀) := avoid (C := D) (D := C) h'.ne (t₀ := u₀) (r := r) (fun u t b a g =>
      D.inj ((uniq _ ⟨t, u, a, b, g.symm, rfl⟩).trans f.symm)) hr
    refine ⟨t₀, u₀, ht, hu, fun t => ?_, fun u => ?_⟩
    · refine read (by decide) (by decide) (fun l => ?_) (fun m => ?_) (fun r => ?_)
      · rw [before av l]
        exact D.sgn_up hR neg_rim (by rw [cr_neg]; linarith)
      · exact D.sgn_zero.2 ⟨u₀, by rw [f, m, e]⟩
      · rw [after av r]
        exact D.sgn_down hR C.rim h'
    · refine (read (by decide) (by decide) (fun l => ?_) (fun m => ?_) (fun r => ?_)).symm
      · rw [before av' l]
        exact C.sgn_down hR neg_rim (by rw [cr_neg]; linarith)
      · exact C.sgn_zero.2 ⟨t₀, by rw [e, m, f]⟩
      · rw [after av' r]
        exact C.sgn_up hR D.rim h
  · rw [same, cr_self] at h; exact (lt_irrefl _ h).elim
  · rw [opp, D.start, cr_comm, cr_neg, cr_self] at h; simp at h

private theorem inner_avoid (none : ∀ t u, interior t → interior u → C.path t ≠ D.path u)
    {t : unitInterval} (ht : interior t) (u : unitInterval) : D.path u ≠ C.path t := by
  intro e
  have inn : normSq (D.path u) < R := by rw [e]; exact C.inner t ht
  rcases ends u with b | b | b
  · rw [b, D.rim0] at inn; exact lt_irrefl _ inn
  · rw [b, D.rim] at inn; exact lt_irrefl _ inn
  · exact none t u ht b e.symm

private theorem constant (none : ∀ t u, interior t → interior u → C.path t ≠ D.path u)
    {s t : unitInterval} (hs : interior s) (ht : interior t) :
    D.sgn (C.path s) = D.sgn (C.path t) := by
  refine D.sgn_joined (D.stretch C.path C.in_disk s t fun r hr => inner_avoid none ?_)
  rcases hr with a | a
  · exact ⟨hs.1.trans_le a.1, a.2.trans_lt ht.2⟩
  · exact ⟨ht.1.trans_le a.1, a.2.trans_lt hs.2⟩

private theorem deep (hR : 0 < R) (same : C.path 1 = D.path 1) {e : SignType} (he : e ≠ 0) :
    ∃ x : Open R, C.sgn x.1 = e ∧ D.sgn x.1 = e := by
  obtain ⟨q, hq, a, b, oa, ob⟩ : ∃ q, normSq q = R ∧ C.sgn q = e ∧ D.sgn q = e ∧
      q ∈ C.off ∧ q ∈ D.off := by
    have k : cr (D.path 1) (turnLeft (C.path 1)) = R := by rw [same, D.left_cr]
    have n : normSq (-turnLeft (C.path 1)) = R := by
      have := C.left_rim
      simp only [normSq, Prod.fst_neg, Prod.snd_neg, neg_sq] at this ⊢
      exact this
    have : e = 1 ∨ e = -1 := by revert e; decide
    rcases this with rfl | rfl
    · exact ⟨_, C.left_rim, C.sgn_up hR C.left_rim (by rw [C.left_cr]; exact hR),
        D.sgn_up hR C.left_rim (by rw [k]; exact hR), C.rim_off C.left_rim (by rw [C.left_cr]; exact hR.ne'),
        D.rim_off C.left_rim (by rw [k]; exact hR.ne')⟩
    · have c1 : cr (C.path 1) (-turnLeft (C.path 1)) = -R := by rw [cr_neg, C.left_cr]
      have c2 : cr (D.path 1) (-turnLeft (C.path 1)) = -R := by rw [cr_neg, k]
      exact ⟨_, n, C.sgn_down hR n (by rw [c1]; linarith), D.sgn_down hR n (by rw [c2]; linarith),
        C.rim_off n (by rw [c1]; linarith), D.rim_off n (by rw [c2]; linarith)⟩
  obtain ⟨ε, p, f⟩ := C.sgn_near oa
  obtain ⟨δ, p', g⟩ := D.sgn_near ob
  have cont : Continuous fun r : ℝ => r • q := continuous_id.smul continuous_const
  obtain ⟨η, pη, close⟩ := Metric.continuous_iff.1 cont 1 (min ε δ) (lt_min p p')
  let r : ℝ := 1 - min (η / 2) (1 / 2)
  have m0 : 0 < min (η / 2) (1 / 2 : ℝ) := lt_min (by linarith) (by norm_num)
  have m1 : min (η / 2) (1 / 2 : ℝ) ≤ 1 / 2 := min_le_right _ _
  have m2 : min (η / 2) (1 / 2 : ℝ) ≤ η / 2 := min_le_left _ _
  have d : dist (r • q) q < min ε δ := by
    have := close r (by rw [Real.dist_eq, abs_lt]; constructor <;> simp only [r] <;> linarith)
    simpa using this
  have inn : normSq (r • q) < R := by
    have : normSq (r • q) = r ^ 2 * R := by
      rw [← hq]; simp only [normSq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [this]
    have : r ^ 2 < 1 := by simp only [r]; nlinarith
    nlinarith
  exact ⟨⟨r • q, inn⟩, (f _ inn.le (d.trans_le (min_le_left _ _))).trans a,
    (g _ inn.le (d.trans_le (min_le_right _ _))).trans b⟩

/-- Curves with the same ends lie on opposite sides of each other. -/
theorem parallel (hR : 0 < R) (same : C.path 1 = D.path 1)
    (none : ∀ t u, interior t → interior u → C.path t ≠ D.path u) :
    (∀ t, interior t → D.sgn (C.path t) = 1 ∧ C.sgn (D.path t) = -1) ∨
    (∀ t, interior t → D.sgn (C.path t) = -1 ∧ C.sgn (D.path t) = 1) := by
  let h : unitInterval := ⟨1/2, by norm_num, by norm_num⟩
  have ih : interior h := ⟨by change (0:ℝ) < 1/2; norm_num, by change (1/2:ℝ) < 1; norm_num⟩
  have none' : ∀ t u, interior t → interior u → D.path t ≠ C.path u :=
    fun t u a b e => none u t b a e.symm
  have c1 {t} (ht : interior t) := constant none ht ih
  have c2 {t} (ht : interior t) := constant none' ht ih
  have n1 : D.sgn (C.path h) ≠ 0 := D.sgn_off (inner_avoid none ih)
  have n2 : C.sgn (D.path h) ≠ 0 := C.sgn_off (inner_avoid none' ih)
  have ne : D.sgn (C.path h) ≠ C.sgn (D.path h) := by
    intro eq
    generalize he : D.sgn (C.path h) = e at c1 n1 eq
    rw [← eq] at c2
    have ne' : -e ≠ 0 := (by decide : ∀ b : SignType, b ≠ 0 → -b ≠ 0) e n1
    obtain ⟨x, xC, xD⟩ := deep hR same ne'
    let W : Set (Open R) := {x | C.sgn x.1 = -e} ∩ {x | D.sgn x.1 = -e}
    let V : Set (Open R) := {x | C.sgn x.1 = e} ∪ {x | D.sgn x.1 = e}
    have cover : (Set.univ : Set (Open R)) ⊆ W ∪ V := by
      intro y _
      have tri (s : SignType) : s = 0 ∨ s = e ∨ s = -e :=
        (by decide : ∀ b s : SignType, b ≠ 0 → s = 0 ∨ s = b ∨ s = -b) e s n1
      have on {A : Curve R} (z : A.sgn y.1 = 0) : ∃ t, interior t ∧ A.path t = y.1 := by
        obtain ⟨t, ht⟩ := A.sgn_zero.1 z
        refine ⟨t, ?_, ht⟩
        rcases ends t with b | b | b
        · exact absurd y.2 (by rw [← ht, b, A.rim0]; exact lt_irrefl _)
        · exact absurd y.2 (by rw [← ht, b, A.rim]; exact lt_irrefl _)
        · exact b
      rcases tri (C.sgn y.1) with a | a | a
      · obtain ⟨t, ht, f⟩ := on a
        exact .inr (.inr (by change D.sgn y.1 = e; rw [← f]; exact c1 ht))
      · exact .inr (.inl a)
      rcases tri (D.sgn y.1) with b | b | b
      · obtain ⟨t, ht, f⟩ := on b
        exact .inr (.inl (by change C.sgn y.1 = e; rw [← f]; exact c2 ht))
      · exact .inr (.inr b)
      · exact .inl ⟨a, b⟩
    obtain ⟨y, -, yW, yV⟩ := open_connected R W V
      ((C.open_sgn ne').inter (D.open_sgn ne')) ((C.open_sgn n1).union (D.open_sgn n1)) cover
      ⟨x, trivial, xC, xD⟩ ⟨⟨C.path h, C.inner h ih⟩, trivial, .inr he⟩
    have k : e ≠ -e := (by decide : ∀ b : SignType, b ≠ 0 → b ≠ -b) e n1
    rcases yV with b | b
    · exact k (b.symm.trans yW.1)
    · exact k (b.symm.trans yW.2)
  have dec : ∀ a b : SignType, a ≠ 0 → b ≠ 0 → a ≠ b → (a = 1 ∧ b = -1) ∨ (a = -1 ∧ b = 1) := by
    decide
  rcases dec _ _ n1 n2 ne with ⟨a, b⟩ | ⟨a, b⟩
  · exact .inl fun t ht => ⟨(c1 ht).trans a, (c2 ht).trans b⟩
  · exact .inr fun t ht => ⟨(c1 ht).trans a, (c2 ht).trans b⟩

end Curve

def inn (t : Span) : unitInterval := ⟨t.1, t.2.1.le, t.2.2.le⟩

theorem inn_interior (t : Span) : interior (inn t) := t.2

theorem inn_inj : Function.Injective inn := fun _ _ e =>
  Subtype.ext (congrArg (fun z : unitInterval => (z : ℝ)) e)

/-- A family of oriented curves meeting once, listed by the height of the ends. -/
theorem curves_wires {J : Type} [LinearOrder J] (hR : 0 < R) (C : J → Curve R)
    (right : ∀ i, RightEnd ((C i).path 1)) (once : ∀ i j, i ≠ j → (C i).Once (C j))
    (mono : ∀ i j, i < j → ((C i).path 1).2 ≤ ((C j).path 1).2) :
    ∃ W : Wires J (Open R), (∀ i x, W.sgn i x = (C i).sgn x.1) ∧
      ∀ i t, (W.line i t).1 = (C i).path (inn t) := by
  classical
  let ht i := ((C i).path 1).2
  have data (i j) (h : ht i < ht j) : ∃ t₀ u₀ : Span,
      (∀ t : Span, ((C j).sgn ((C i).path (inn t)) = 1 ↔ t < t₀) ∧
        ((C j).sgn ((C i).path (inn t)) = -1 ↔ t₀ < t)) ∧
      (∀ t : Span, ((C i).sgn ((C j).path (inn t)) = 1 ↔ u₀ < t) ∧
        ((C i).sgn ((C j).path (inn t)) = -1 ↔ t < u₀)) := by
    have ne : i ≠ j := by rintro rfl; exact lt_irrefl _ h
    obtain ⟨t₀, u₀, a, b, p, q⟩ := Curve.crossing hR
      (cr_pos (C i).rim (C j).rim (right i) (right j) h) (once i j ne)
    exact ⟨⟨t₀, a⟩, ⟨u₀, b⟩, fun t => p (inn t), fun t => q (inn t)⟩
  choose f g hf hg using data
  let meet (i j : J) : Span := if h : ht i < ht j then f i j h else
    if h : ht j < ht i then g j i h else ⟨1/2, by norm_num⟩
  have m1 {i j} (h : ht i < ht j) : meet i j = f i j h := dif_pos h
  have m2 {i j} (h : ht i < ht j) : meet j i = g i j h := by
    simp only [meet, dif_neg h.not_gt, dif_pos h]
  refine ⟨{
    line := fun i t => ⟨(C i).path (inn t), (C i).inner _ (inn_interior t)⟩
    inj := fun i _ _ e => inn_inj ((C i).inj (congrArg Subtype.val e))
    sgn := fun i x => (C i).sgn x.1
    zero := ?_
    opos := fun i => (C i).open_sgn (by decide)
    oneg := fun i => (C i).open_sgn (by decide)
    height := ht
    mono := mono
    meet := meet
    low := fun i j h t => by rw [m1 h]; exact hf i j h t
    high := fun i j h t => by rw [m2 h]; exact hg i j h t
    par := ?_
    conn := open_punctured }, fun _ _ => rfl, fun _ _ => rfl⟩
  · intro i x
    rw [(C i).sgn_zero]
    constructor
    · rintro ⟨t, e⟩
      rcases Curve.ends t with b | b | b
      · exact absurd x.2 (by rw [← e, b, (C i).rim0]; exact lt_irrefl _)
      · exact absurd x.2 (by rw [← e, b, (C i).rim]; exact lt_irrefl _)
      · exact ⟨⟨t, b⟩, Subtype.ext e⟩
    · rintro ⟨t, e⟩
      exact ⟨inn t, congrArg Subtype.val e⟩
  · intro i j ne h
    have same := same_end (C i).rim (C j).rim (right i) (right j) h
    have none : ∀ t u, interior t → interior u → (C i).path t ≠ (C j).path u := by
      rcases once i j ne with ⟨a, -⟩ | ⟨-, a⟩
      · exact (a same).elim
      · exact a
    rcases Curve.parallel hR same none with p | p
    · exact .inl fun t => p _ (inn_interior t)
    · exact .inr fun t => p _ (inn_interior t)

end MRCN.Split.Pseudolinear.Disk
