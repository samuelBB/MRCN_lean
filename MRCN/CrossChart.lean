import MRCN.XMonoChart

/-!
# A weaker chart interface: crossing instead of injective sides

`Chart.transverse` asks a side coordinate to be injective along every join
that meets its support. Downstream it is used only to show that a support
meeting the open join of `f` separates the two vertices of `f`
(`opposite_of_meeting`). `CrossChart` keeps every other `Chart` field and
assumes exactly that separation (`crossing`). `Chart.toCross` shows the new
interface is implied by the old one. The order bridge is repeated for it,
ending in `crossRepresents` and `Example.Witness.drawing_gap_cross`.

`XCross` relaxes `XMono`: two different curves cross once at `x₀`, with
their difference changing sign there, but need not have monotone difference.
This is the usual meaning of two x-monotone curves crossing exactly once.
`XCross.chart` builds a `CrossChart`, and `drawing_gap_xcross` reduces
Theorem 1.4 to one compatible uniform `XCross` configuration of the witness
order.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace MRCN.Split.Pseudolinear
open Set Finset
open scoped Classical

variable {X P I Q : Type} [TopologicalSpace P]

/-- A chart whose supports only need to separate the ends of a join they meet. -/
structure CrossChart (X P : Type) [TopologicalSpace P] where
  vertex : X → P
  join : Pair X → C(unitInterval, P)
  join_zero : ∀ e, join e 0 = vertex e.1
  join_one : ∀ e, join e 1 = vertex e.2
  join_reverse : ∀ e t, join e.swap (unitInterval.symm t) = join e t
  side : Pair X → C(P, ℝ)
  on_support : ∀ e, e.1 ≠ e.2 → ∀ t, side e (join e t) = 0
  support_reverse : ∀ e, {p | side e.swap p = 0} = {p | side e p = 0}
  unique_meeting : ∀ e f, e.1 ≠ e.2 → f.1 ≠ f.2 →
    {p | side e p = 0} ≠ {p | side f p = 0} → ∀ p q : P,
      side e p = 0 → side f p = 0 → side e q = 0 → side f q = 0 → p = q
  crossing : ∀ e f, e.1 ≠ e.2 → f.1 ≠ f.2 → {p | side e p = 0} ≠ {p | side f p = 0} →
    ∀ t, interior t → side e (join f t) = 0 → side e (vertex f.1) * side e (vertex f.2) < 0
  sweep : C(P, ℝ)
  sweep_injective : ∀ e, e.1 ≠ e.2 → Function.Injective (fun t => sweep (join e t))

private theorem interior_zero' {v : unitInterval → ℝ} (hc : Continuous v)
    (opposite : v 0 * v 1 < 0) : ∃ t, interior t ∧ v t = 0 := by
  have a : v 0 ≠ 0 := fun h => by simp [h] at opposite
  have b : v 1 ≠ 0 := fun h => by simp [h] at opposite
  have zero : (0 : ℝ) ∈ Set.uIcc (v 0) (v 1) := by
    rcases mul_neg_iff.mp opposite with h | h
    · exact Set.mem_uIcc.mpr (Or.inr ⟨h.2.le,h.1.le⟩)
    · exact Set.mem_uIcc.mpr (Or.inl ⟨h.1.le,h.2.le⟩)
  obtain ⟨t,_,ht⟩ := intermediate_value_uIcc hc.continuousOn zero
  have h0 : t ≠ 0 := fun e => a (e ▸ ht)
  have h1 : t ≠ 1 := fun e => b (e ▸ ht)
  exact ⟨t,⟨lt_of_le_of_ne bot_le h0.symm,lt_of_le_of_ne le_top h1⟩,ht⟩

/-- The old interface implies the new one. -/
def Chart.toCross (A : Chart X P) : CrossChart X P where
  vertex := A.vertex
  join := A.join
  join_zero := A.join_zero
  join_one := A.join_one
  join_reverse := A.join_reverse
  side := A.side
  on_support := A.on_support
  support_reverse := A.support_reverse
  unique_meeting := A.unique_meeting
  crossing e f he hf hd t ht hz := by
    have hi := A.transverse e f he hf hd ⟨A.join f t,hz,A.on_support f hf t⟩
    have h : (A.side e (A.join f 0) < A.side e (A.join f t) ∧
        A.side e (A.join f t) < A.side e (A.join f 1)) ∨
        (A.side e (A.join f 1) < A.side e (A.join f t) ∧
        A.side e (A.join f t) < A.side e (A.join f 0)) := by
      rcases ((A.side e).continuous.comp (A.join f).continuous).strictMono_of_inj_boundedOrder' hi
        with mono | anti
      · exact Or.inl ⟨mono ht.1,mono ht.2⟩
      · exact Or.inr ⟨anti ht.2,anti ht.1⟩
    rw [hz,A.join_zero,A.join_one] at h
    rcases h with u | u
    · exact mul_neg_of_neg_of_pos u.1 u.2
    · exact mul_neg_of_pos_of_neg u.2 u.1
  sweep := A.sweep
  sweep_injective := A.sweep_injective

namespace CrossChart

variable (A : CrossChart X P)

def support (e : Pair X) : Set P := {p | A.side e p = 0}

def crosses (e f : Pair X) : Prop :=
  separate e f ∧ e.1 ≠ e.2 ∧ f.1 ≠ f.2 ∧ A.support e ≠ A.support f ∧
    ∃ s t, interior s ∧ interior t ∧ A.join e s = A.join f t

theorem crosses_symm (e f : Pair X) : A.crosses e f ↔ A.crosses f e := by
  constructor <;> rintro ⟨h,he,hf,hd,s,t,hs,ht,eq⟩
  · exact ⟨(separate_comm e f).mp h,hf,he,hd.symm,t,s,ht,hs,eq.symm⟩
  · exact ⟨(separate_comm e f).mpr h,hf,he,hd.symm,t,s,ht,hs,eq.symm⟩

def opposite (e f : Pair X) : Prop :=
  A.side e (A.vertex f.1) * A.side e (A.vertex f.2) < 0

theorem crosses_iff_opposite (e f : Pair X) (he : e.1 ≠ e.2) (hf : f.1 ≠ f.2)
    (apart : separate e f) : A.crosses e f ↔ A.opposite e f ∧ A.opposite f e := by
  constructor
  · rintro ⟨_,_,_,hd,s,t,hs,ht,eq⟩
    exact ⟨A.crossing e f he hf hd t ht (eq ▸ A.on_support e he s),
      A.crossing f e hf he hd.symm s hs (eq.symm ▸ A.on_support f hf t)⟩
  · rintro ⟨ab,cd⟩
    have hd : A.support e ≠ A.support f := by
      intro eq
      have h : A.vertex f.1 ∈ A.support f := by
        change A.side f (A.vertex f.1) = 0
        rw [← A.join_zero f]
        exact A.on_support f hf 0
      rw [← eq] at h
      change A.side e (A.vertex f.1) = 0 at h
      simp [opposite,h] at ab
    have h₁ : A.side e (A.join f 0) * A.side e (A.join f 1) < 0 := by
      simpa only [A.join_zero,A.join_one] using ab
    have h₂ : A.side f (A.join e 0) * A.side f (A.join e 1) < 0 := by
      simpa only [A.join_zero,A.join_one] using cd
    obtain ⟨t,ht,hz⟩ := interior_zero' ((A.side e).continuous.comp (A.join f).continuous) h₁
    obtain ⟨s,hs,hz'⟩ := interior_zero' ((A.side f).continuous.comp (A.join e).continuous) h₂
    exact ⟨apart,he,hf,hd,s,t,hs,ht,A.unique_meeting e f he hf hd _ _
      (A.on_support e he s) hz' hz (A.on_support f hf t)⟩

theorem crossing_law : Law A.crosses := by
  refine ⟨A.crosses_symm,fun _ _ h => h.1,?_⟩
  intro e
  refine ⟨fun x => decide (0 < A.side e (A.vertex x)),?_⟩
  intro f h
  have ab := ((A.crosses_iff_opposite e f h.2.1 h.2.2.1 h.1).mp h).1
  rcases mul_neg_iff.mp ab with z | z
  · simp [z.1,z.2.not_gt]
  · simp [z.1.not_gt,z.2]

def Compatible (t : Turns X) : Prop :=
  ∀ a b, ∃ k : Bool, ∀ c, [a,b,c].Nodup → A.side (a,b) (A.vertex c) ≠ 0 →
    t.side a b c = (k == signBit (A.side (a,b) (A.vertex c)))

def Uniform : Prop := ∀ a b c, [a,b,c].Nodup → A.side (a,b) (A.vertex c) ≠ 0

variable {A} {t : Turns X}

private theorem opposite_bit (h : A.Compatible t) {a b c d : X} (nd : [a,b,c,d].Nodup)
    (u : A.side (a,b) (A.vertex c) ≠ 0) (v : A.side (a,b) (A.vertex d) ≠ 0) :
    (t.side a b c != t.side a b d) = true ↔ A.opposite (a,b) (c,d) := by
  obtain ⟨k,w⟩ := h a b
  simp at nd
  rw [w c (by simp; grind) u,w d (by simp; grind) v]
  have flip : ∀ i j k : Bool, ((k == i) != (k == j)) = (i != j) := by decide
  rw [flip]
  exact bit_opp u v

theorem preserved (h : A.Compatible t) (e f : Pair X) (cr : A.crosses e f) :
    t.cross e f := by
  rcases e with ⟨a,b⟩
  rcases f with ⟨c,d⟩
  obtain ⟨s,u⟩ := (A.crosses_iff_opposite _ _ cr.2.1 cr.2.2.1 cr.1).mp cr
  have nd : [a,b,c,d].Nodup := by
    have ne := cr.1
    have l := cr.2.1
    have r := cr.2.2.1
    simp only [separate] at ne
    simp only at l r
    simp; grind
  refine ⟨nd,?_⟩
  change discord (t.side c d a) (t.side c d b) (t.side a b c) (t.side a b d) = true
  have m := ne_of_lt s
  have n := ne_of_lt u
  obtain ⟨l,r⟩ := mul_ne_zero_iff.mp m
  obtain ⟨j,k⟩ := mul_ne_zero_iff.mp n
  rw [discord,Bool.and_eq_true]
  exact ⟨(opposite_bit h (a:=c) (b:=d) (c:=a) (d:=b) (by simp at nd; simp; grind) j k).mpr u,
    (opposite_bit h nd l r).mpr s⟩

theorem same_test (h : A.Compatible t) (g : A.Uniform) : A.crosses = t.cross := by
  funext e f
  apply propext
  refine ⟨preserved h e f,?_⟩
  rcases e with ⟨a,b⟩
  rcases f with ⟨c,d⟩
  rintro ⟨nd,hit⟩
  change [a,b,c,d].Nodup at nd
  have n := nd
  simp at nd
  apply (A.crosses_iff_opposite _ _ nd.1.1 nd.2.2 (by simp [separate]; grind)).mpr
  change discord (t.side c d a) (t.side c d b) (t.side a b c) (t.side a b d) = true at hit
  rw [discord,Bool.and_eq_true] at hit
  exact ⟨(opposite_bit h n (g _ _ _ (by simp; grind)) (g _ _ _ (by simp; grind))).mp hit.2,
    (opposite_bit h (a:=c) (b:=d) (c:=a) (d:=b) (by simp; grind)
      (g _ _ _ (by simp; grind)) (g _ _ _ (by simp; grind))).mp hit.1⟩

end CrossChart

/-- Transfer of the marked bounded arcs into a crossing chart. -/
structure CrossExtension (G : I → Pair X) (arc : I → unitInterval → Q) (A : CrossChart X P) where
  place : Q → P
  inj : Function.Injective place
  arcs : ∀ i, (A.join (G i)) '' {s | interior s} = place '' (arc i '' {s | interior s})
  supports : ∀ i j, i ≠ j → A.support (G i) ≠ A.support (G j)

theorem cross_arcCross_iff {G : I → Pair X} {arc : I → unitInterval → Q} {A : CrossChart X P}
    (E : CrossExtension G arc A) (i j : I) :
    arcCross G arc i j ↔ A.crosses (G i) (G j) := by
  constructor
  · rintro ⟨sep,he,hf,s,t,hs,ht,h⟩
    have hij : i ≠ j := by rintro rfl; exact sep.1 rfl
    have a : E.place (arc i s) ∈ (A.join (G i)) '' {u | interior u} := by
      rw [E.arcs i]
      exact ⟨_,⟨s,hs,rfl⟩,rfl⟩
    have b : E.place (arc j t) ∈ (A.join (G j)) '' {u | interior u} := by
      rw [E.arcs j]
      exact ⟨_,⟨t,ht,rfl⟩,rfl⟩
    obtain ⟨a,ha,ea⟩ := a
    obtain ⟨b,hb,eb⟩ := b
    exact ⟨sep,he,hf,E.supports i j hij,a,b,ha,hb,ea.trans ((congrArg E.place h).trans eb.symm)⟩
  · rintro ⟨sep,he,hf,_,s,t,hs,ht,h⟩
    have a : A.join (G i) s ∈ E.place '' (arc i '' {u | interior u}) := by
      rw [← E.arcs i]
      exact ⟨s,hs,rfl⟩
    have b : A.join (G j) t ∈ E.place '' (arc j '' {u | interior u}) := by
      rw [← E.arcs j]
      exact ⟨t,ht,rfl⟩
    obtain ⟨_,⟨a,ha,rfl⟩,ea⟩ := a
    obtain ⟨_,⟨b,hb,rfl⟩,eb⟩ := b
    exact ⟨sep,he,hf,a,b,ha,hb,E.inj (ea.trans (h.trans eb.symm))⟩

variable [Fintype I]

theorem cross_arcCount {G : I → Pair X} {arc : I → unitInterval → Q} {A : CrossChart X P}
    (E : CrossExtension G arc A) : arcTotal G arc (fun _ => 1) = score G A.crosses := by
  let f (i j : I) := mark (A.crosses (G i) (G j))
  let h (i j : I) := if rank i < rank j then f i j else 0
  have pair (i j : I) : f i j = h i j + h j i := by
    rcases lt_trichotomy (rank i) (rank j) with less | equal | greater
    · simp [h,less,less.not_gt]
    · obtain rfl := rank_inj equal
      have diag : ¬ A.crosses (G i) (G i) := fun x => x.1.1 rfl
      simp [h,f,diag,mark]
    · simp [h,greater,greater.not_gt,f,A.crosses_symm (G i) (G j)]
  have sum : (∑ i, ∑ j, f i j) = 2 * (∑ i, ∑ j, h i j) := by
    simp_rw [pair,sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => h j i),two_mul]
  have tot : arcTotal G arc (fun _ => 1) = Fold.total G (fun _ => 1) A.crosses := by
    unfold arcTotal Fold.total
    simp_rw [cross_arcCross_iff E]
    simp only [one_mul]
    change (∑ i, ∑ j, h i j) = (∑ i, ∑ j, f i j) / 2
    rw [sum]
    ring
  rw [tot,Fold.total_unit _ _ A.crossing_law]

theorem cross_arc_value {G : I → Pair X} {arc : I → unitInterval → Q} {A : CrossChart X P}
    {t : Turns X} (E : CrossExtension G arc A) (h : A.Compatible t) (g : A.Uniform) :
    arcTotal G arc (fun _ => 1) = score G t.cross := by
  rw [cross_arcCount E,CrossChart.same_test h g]

omit [Fintype I] in
/-- Representation input for the weaker chart interface. -/
def CrossRepresents (G : I → Pair X) (allowed : (I → unitInterval → Q) → Prop) (t : Turns X) :=
  ∃ arc, allowed arc ∧ ∃ (P : Type) (_ : TopologicalSpace P) (A : CrossChart X P),
    Nonempty (CrossExtension G arc A) ∧ A.Compatible t ∧ A.Uniform

omit [Fintype I] in
/-- The old representation input implies the new one. -/
theorem Represents.toCross {G : I → Pair X} {allowed : (I → unitInterval → Q) → Prop}
    {t : Turns X} (h : Represents G allowed t) : CrossRepresents G allowed t := by
  obtain ⟨a,ok,P,top,A,⟨E⟩,c,u⟩ := h
  exact ⟨a,ok,P,top,A.toCross,⟨⟨E.place,E.inj,E.arcs,E.supports⟩⟩,c,u⟩

/-- An x-monotone configuration whose curves cross once, with a sign change. -/
structure XCross (X : Type) where
  pt : X → ℝ × ℝ
  x_inj : Function.Injective fun a => (pt a).1
  fn : Pair X → C(ℝ, ℝ)
  swap : ∀ e, fn e.swap = fn e
  through : ∀ e, fn e (pt e.1).1 = (pt e.1).2
  cross : ∀ e f, fn e ≠ fn f → ∃ x₀ s : ℝ, fn e x₀ = fn f x₀ ∧
    ∀ x, x ≠ x₀ → 0 < s * (x - x₀) * (fn f x - fn e x)

namespace XCross
variable {X : Type} (M : XCross X)

theorem through' (e : Pair X) : M.fn e (M.pt e.2).1 = (M.pt e.2).2 := by
  have := M.through e.swap
  rwa [M.swap] at this

def xof (e : Pair X) (t : ℝ) : ℝ := (1 - t) * (M.pt e.1).1 + t * (M.pt e.2).1

theorem xof_injective {e : Pair X} (h : e.1 ≠ e.2) : Function.Injective (M.xof e) := by
  intro s t hst
  have ne : (M.pt e.1).1 ≠ (M.pt e.2).1 := fun q => h (M.x_inj q)
  have : (s - t) * ((M.pt e.2).1 - (M.pt e.1).1) = 0 := by unfold xof at hst; linarith
  rcases mul_eq_zero.1 this with z | z
  · linarith
  · exact absurd (by linarith) ne

def joinMap (e : Pair X) : C(unitInterval, ℝ × ℝ) :=
  ⟨fun t => (M.xof e t, M.fn e (M.xof e t)), by unfold xof; fun_prop⟩

def sideMap (e : Pair X) : C(ℝ × ℝ, ℝ) := ⟨fun p => p.2 - M.fn e p.1, by fun_prop⟩

theorem fn_ne_of {e f : Pair X} (h : {p | M.sideMap e p = 0} ≠ {p | M.sideMap f p = 0}) :
    M.fn e ≠ M.fn f := by
  intro q
  apply h
  ext p
  simp [sideMap, q]

/-- The only meeting abscissa of two different curves. -/
theorem meet_eq {e f : Pair X} {x₀ s : ℝ}
    (pos : ∀ x, x ≠ x₀ → 0 < s * (x - x₀) * (M.fn f x - M.fn e x)) {x : ℝ}
    (hx : M.fn e x = M.fn f x) : x = x₀ := by
  by_contra h
  have := pos x h
  rw [hx, sub_self, mul_zero] at this
  exact lt_irrefl 0 this

/-- The crossing chart of such a configuration. -/
def chart : CrossChart X (ℝ × ℝ) where
  vertex := M.pt
  join := M.joinMap
  join_zero e := by
    simp only [joinMap, ContinuousMap.coe_mk, xof, Set.Icc.coe_zero]
    ext <;> simp [M.through]
  join_one e := by
    simp only [joinMap, ContinuousMap.coe_mk, xof, Set.Icc.coe_one]
    ext <;> simp [M.through']
  join_reverse e t := by
    simp only [joinMap, ContinuousMap.coe_mk, xof, unitInterval.coe_symm_eq, Prod.fst_swap,
      Prod.snd_swap, M.swap]
    have : (1 - (1 - (t : ℝ))) * (M.pt e.2).1 + (1 - t) * (M.pt e.1).1 =
        (1 - (t : ℝ)) * (M.pt e.1).1 + t * (M.pt e.2).1 := by ring
    rw [this]
  side := M.sideMap
  on_support e _ t := by
    show (M.joinMap e t).2 - M.fn e (M.joinMap e t).1 = 0
    simp [joinMap]
  support_reverse e := by
    ext p
    simp [sideMap, M.swap]
  unique_meeting e f _ _ hz p q hp hfp hq hfq := by
    have ne := M.fn_ne_of hz
    obtain ⟨x₀, s, -, pos⟩ := M.cross e f ne
    change p.2 - M.fn e p.1 = 0 at hp
    change p.2 - M.fn f p.1 = 0 at hfp
    change q.2 - M.fn e q.1 = 0 at hq
    change q.2 - M.fn f q.1 = 0 at hfq
    have a := M.meet_eq pos (x := p.1) (by linarith)
    have b := M.meet_eq pos (x := q.1) (by linarith)
    have x1 : p.1 = q.1 := a.trans b.symm
    exact Prod.ext x1 (by rw [x1] at hp; linarith)
  crossing e f _ hf hz t ht h0 := by
    have ne := M.fn_ne_of hz
    obtain ⟨x₀, s, -, pos⟩ := M.cross e f ne
    change M.fn f (M.xof f t) - M.fn e (M.xof f t) = 0 at h0
    have hm := M.meet_eq pos (x := M.xof f t) (by linarith)
    change ((M.pt f.1).2 - M.fn e (M.pt f.1).1) * ((M.pt f.2).2 - M.fn e (M.pt f.2).1) < 0
    rw [← M.through f, ← M.through' f]
    set a := (M.pt f.1).1
    set b := (M.pt f.2).1
    have ab : a ≠ b := fun q => hf (M.x_inj q)
    have x0 : x₀ = (1 - t) * a + t * b := hm.symm
    have t0 : (0 : ℝ) < t := ht.1
    have t1 : (t : ℝ) < 1 := ht.2
    have sq : 0 < (a - b) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 ab)))
    have prod : (a - x₀) * (b - x₀) < 0 := by
      rw [x0]
      nlinarith [mul_pos t0 (sub_pos.2 t1)]
    have pa := pos a (fun q => by rw [q] at prod; simp at prod)
    have pb := pos b (fun q => by rw [q] at prod; simp at prod)
    have key : (s * (a - x₀) * (M.fn f a - M.fn e a)) * (s * (b - x₀) * (M.fn f b - M.fn e b)) =
        (s ^ 2 * ((a - x₀) * (b - x₀))) * ((M.fn f a - M.fn e a) * (M.fn f b - M.fn e b)) := by
      ring
    have neg : s ^ 2 * ((a - x₀) * (b - x₀)) < 0 := by
      have : s ≠ 0 := by
        rintro rfl
        simp at pa
      exact mul_neg_of_pos_of_neg (by positivity) prod
    have := mul_pos pa pb
    rw [key] at this
    by_contra hc
    push_neg at hc
    linarith [mul_nonpos_of_nonpos_of_nonneg neg.le hc]
  sweep := ContinuousMap.fst
  sweep_injective e h s t hst := Subtype.ext (M.xof_injective h hst)

theorem support_ne (u : M.chart.Uniform) {e f : Pair X} (he : e.1 ≠ e.2)
    (out : f.1 ≠ e.1 ∧ f.1 ≠ e.2 ∨ f.2 ≠ e.1 ∧ f.2 ≠ e.2) :
    M.chart.support e ≠ M.chart.support f := by
  intro eq
  have on : ∀ c, c = f.1 ∨ c = f.2 → M.chart.side e (M.chart.vertex c) = 0 := by
    intro c hc
    have : M.pt c ∈ M.chart.support f := by
      show (M.pt c).2 - M.fn f (M.pt c).1 = 0
      rcases hc with rfl | rfl
      · rw [M.through f, sub_self]
      · rw [M.through' f, sub_self]
    rw [← eq] at this
    exact this
  rcases out with ⟨a, b⟩ | ⟨a, b⟩
  · exact u e.1 e.2 f.1 (by simp [he, Ne.symm a, Ne.symm b]) (on _ (Or.inl rfl))
  · exact u e.1 e.2 f.2 (by simp [he, Ne.symm a, Ne.symm b]) (on _ (Or.inr rfl))

end XCross

/-- Arcs drawn by an x-monotone pseudolinear configuration with crossing curves. -/
def crossDrawn {I X : Type} (G : I → Pair X) (arc : I → unitInterval → ℝ × ℝ) : Prop :=
  ∃ M : XCross X, M.chart.Uniform ∧ arc = fun i => ⇑(M.chart.join (G i))

theorem XCross.extension {I X : Type} (G : I → Pair X) (simple : Graph.Simple G)
    (M : XCross X) (hu : M.chart.Uniform) :
    Nonempty (CrossExtension G (fun i => ⇑(M.chart.join (G i))) M.chart) := by
  refine ⟨⟨id, Function.injective_id, fun i => by simp, fun i j ij => ?_⟩⟩
  obtain ⟨loop, inj, noswap⟩ := simple
  apply M.support_ne hu (loop i)
  by_contra h
  have p1 : (G j).1 = (G i).1 ∨ (G j).1 = (G i).2 := by
    by_contra c
    push_neg at c
    exact h (Or.inl c)
  have p2 : (G j).2 = (G i).1 ∨ (G j).2 = (G i).2 := by
    by_contra c
    push_neg at c
    exact h (Or.inr c)
  rcases p1 with p1 | p1 <;> rcases p2 with p2 | p2
  · exact loop j (p1.trans p2.symm)
  · exact ij (inj (Prod.ext p1.symm p2.symm))
  · exact noswap i j (Prod.ext p2.symm p1.symm)
  · exact loop j (p1.trans p2.symm)

theorem crossRepresents {I X : Type} (G : I → Pair X) (simple : Graph.Simple G) (t : Turns X)
    (M : XCross X) (hc : M.chart.Compatible t) (hu : M.chart.Uniform) :
    CrossRepresents G (crossDrawn G) t :=
  ⟨fun i => ⇑(M.chart.join (G i)), ⟨M, hu, rfl⟩, ℝ × ℝ, inferInstance, M.chart,
    M.extension G simple hu, hc, hu⟩

end MRCN.Split.Pseudolinear

namespace MRCN.Example.Witness
open Split Split.Pseudolinear

/-- Theorem 1.4 from the weaker representation input. -/
theorem drawing_gap_cross {Q : Type}
    {allowed : (Graph.Label fixed → unitInterval → Q) → Prop}
    (rep : CrossRepresents (Graph.ends fixed 0 1) allowed orders.turns) :
    ∃ arc, allowed arc ∧ ∀ d : Node → Pt, Graph.properCount fixed 0 1 d + 104 ≤
        arcTotal (Graph.ends fixed 0 1) arc (fun _ => 1) := by
  obtain ⟨a,ok,P,top,A,⟨ext⟩,h,g⟩ := rep
  exact ⟨a,ok,fun d => by rw [cross_arc_value ext h g]; exact gap d⟩

end MRCN.Example.Witness

namespace MRCN.Example.Witness
open Split Split.Pseudolinear

/-- Theorem 1.4 for x-monotone pseudolinear drawings whose curves only need to
cross once with a sign change, from one compatible uniform configuration. -/
theorem drawing_gap_xcross (M : XCross Node) (hc : M.chart.Compatible orders.turns)
    (hu : M.chart.Uniform) :
    ∃ arc, crossDrawn (Graph.ends fixed 0 1) arc ∧ ∀ d : Node → Pt,
      Graph.properCount fixed 0 1 d + 104 ≤ arcTotal (Graph.ends fixed 0 1) arc (fun _ => 1) :=
  drawing_gap_cross (crossRepresents _ (Graph.simple fixed 0 1 (by decide)) _ M hc hu)

end MRCN.Example.Witness
