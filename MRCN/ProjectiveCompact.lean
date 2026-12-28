import MRCN.ProjectiveHypothesis
import Mathlib.Topology.MetricSpace.Closeds

/-! # A compact space of lines for a plane of simple closed curves

On a compact emetric space, the nonempty compact sets with the Hausdorff
edistance form a compact space. For a `LoopPlane` containing three lines
without a common point, its lines form a closed subset there. Limits of points
of converging sets give the join of two distinct limit points (closed joins).
A limit cannot collapse to one point, since it meets every line and three
lines have no common point. Incidence with compact sets is closed. Charts and
the choice of metric on `Plane R` are separate.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk
open EMetric Filter Topology TopologicalSpace

section
variable {Q : Type} [EMetricSpace Q]

/-- Incidence of points with nonempty compact sets is closed. -/
theorem isClosed_mem_compacts :
    IsClosed {x : Q × NonemptyCompacts Q | x.1 ∈ (x.2 : Set Q)} := by
  have c : Continuous fun x : Q × NonemptyCompacts Q => infEdist x.1 (x.2 : Set Q) :=
    continuous_infEdist_hausdorffEdist.comp
      (continuous_fst.prodMk (EMetric.NonemptyCompacts.continuous_toCloseds.comp continuous_snd))
  have e : {x : Q × NonemptyCompacts Q | x.1 ∈ (x.2 : Set Q)} =
      (fun x : Q × NonemptyCompacts Q => infEdist x.1 (x.2 : Set Q)) ⁻¹' {0} := by
    ext x
    simp only [Set.mem_setOf_eq,Set.mem_preimage,Set.mem_singleton_iff]
    rw [← mem_closure_iff_infEdist_zero,x.2.isCompact.isClosed.closure_eq]
  rw [e]
  exact isClosed_singleton.preimage c

variable {K : ℕ → NonemptyCompacts Q} {K₀ : NonemptyCompacts Q}

theorem tendsto_hausdorffEdist (hK : Tendsto K atTop (𝓝 K₀)) :
    Tendsto (fun n => hausdorffEdist (K₀ : Set Q) (K n)) atTop (𝓝 0) := by
  refine (tendsto_iff_edist_tendsto_0.1 hK).congr fun n => ?_
  show hausdorffEdist (K n : Set Q) K₀ = _
  exact hausdorffEdist_comm

/-- Every point of a limit is a limit of points of the sets. -/
theorem exists_seq_tendsto (hK : Tendsto K atTop (𝓝 K₀)) {p : Q} (hp : p ∈ (K₀ : Set Q)) :
    ∃ q : ℕ → Q, (∀ n, q n ∈ (K n : Set Q)) ∧ Tendsto q atTop (𝓝 p) := by
  have ex (n : ℕ) : ∃ y ∈ (K n : Set Q), infEdist p (K n : Set Q) = edist p y :=
    (K n).isCompact.exists_infEdist_eq_edist (K n).nonempty p
  choose q hq e using ex
  refine ⟨q,hq,?_⟩
  rw [tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_hausdorffEdist hK) (fun _ => zero_le _) fun n => ?_
  rw [edist_comm,← e n]
  exact infEdist_le_hausdorffEdist_of_mem hp

/-- A limit of sets that all meet a closed set meets it. -/
theorem meets_limit (hK : Tendsto K atTop (𝓝 K₀)) {m : Set Q} (hm : IsClosed m)
    (h : ∀ n, ((K n : Set Q) ∩ m).Nonempty) : ((K₀ : Set Q) ∩ m).Nonempty := by
  by_contra emp
  have pos : ∀ y ∈ (K₀ : Set Q), 0 < infEdist y m := by
    intro y hy
    rw [pos_iff_ne_zero,ne_eq,← mem_closure_iff_infEdist_zero,hm.closure_eq]
    exact fun ym => emp ⟨y,hy,ym⟩
  obtain ⟨x₀,hx₀,hmin⟩ := K₀.isCompact.exists_isMinOn K₀.nonempty
    (continuous_infEdist (s := m)).continuousOn
  obtain ⟨n,hn⟩ := ((tendsto_hausdorffEdist hK).eventually (gt_mem_nhds (pos x₀ hx₀))).exists
  obtain ⟨q,hqK,hqm⟩ := h n
  obtain ⟨y,hy,hd⟩ := exists_edist_lt_of_hausdorffEdist_lt hqK
    (show hausdorffEdist (K n : Set Q) K₀ < infEdist x₀ m by rw [hausdorffEdist_comm]; exact hn)
  have low : infEdist x₀ m ≤ infEdist y m := isMinOn_iff.1 hmin y hy
  have up : infEdist y m ≤ edist y q := infEdist_le_edist_of_mem hqm
  rw [edist_comm] at hd
  exact absurd (low.trans_lt (up.trans_lt hd)) (lt_irrefl _)

end

namespace LoopPlane
variable {Q : Type} [EMetricSpace Q] (P : LoopPlane Q)

theorem closed_line {l : Set Q} (hl : l ∈ P.lines) : IsClosed l := by
  obtain ⟨_,_,_,_,_,_,_,f,emb,rng⟩ := P.loop l hl
  rw [← rng]
  exact emb.isClosed_range

theorem line_nonempty {l : Set Q} (hl : l ∈ P.lines) : l.Nonempty := by
  obtain ⟨_,_,_,a,_,_,_,f,_,rng⟩ := P.loop l hl
  rw [← rng]
  exact ⟨_,Quot.mk _ a,rfl⟩

theorem meets {l m : Set Q} (hl : l ∈ P.lines) (hm : m ∈ P.lines) : (l ∩ m).Nonempty := by
  by_cases e : l = m
  · rw [e,Set.inter_self]
    exact P.line_nonempty hm
  · obtain ⟨p,hp,-⟩ := P.meet l hl m hm e
    exact ⟨p,hp⟩

/-- Off a line through `z` there is a point, if three lines have no common
point and one of them misses `z`. -/
theorem exists_off {i j k ℓ : Set Q} (hi : i ∈ P.lines) (hj : j ∈ P.lines) (hk : k ∈ P.lines)
    (hℓ : ℓ ∈ P.lines) (nc : ∀ p, ¬(p ∈ i ∧ p ∈ j ∧ p ∈ k)) {z : Q} (hz : z ∈ ℓ) (zi : z ∉ i) :
    ∃ u, u ∉ ℓ := by
  obtain ⟨a,ai,aj⟩ := P.meets hi hj
  obtain ⟨b,bi,bk⟩ := P.meets hi hk
  have ne : i ≠ ℓ := fun e => zi (e ▸ hz)
  by_contra all
  push_neg at all
  have ab : a = b := (P.meet i hi ℓ hℓ ne).unique ⟨ai,all a⟩ ⟨bi,all b⟩
  exact nc a ⟨ai,aj,ab ▸ bk⟩

/-- With three lines without a common point, the lines form a closed set of
nonempty compact sets. -/
theorem isClosed_lines {l₁ l₂ l₃ : Set Q} (h₁ : l₁ ∈ P.lines) (h₂ : l₂ ∈ P.lines)
    (h₃ : l₃ ∈ P.lines) (nc : ∀ p, ¬(p ∈ l₁ ∧ p ∈ l₂ ∧ p ∈ l₃)) :
    IsClosed {K : NonemptyCompacts Q | (K : Set Q) ∈ P.lines} := by
  classical
  refine IsSeqClosed.isClosed ?_
  intro K K₀ hmem hK
  have lim : ∀ {m : Set Q}, m ∈ P.lines → ((K₀ : Set Q) ∩ m).Nonempty := fun hm =>
    meets_limit hK (P.closed_line hm) fun n => P.meets (hmem n) hm
  obtain ⟨x,hx,hx1⟩ := lim h₁
  have two : ∃ y ∈ (K₀ : Set Q), y ≠ x := by
    by_contra hno
    push_neg at hno
    obtain ⟨y₂,hy₂,hy₂'⟩ := lim h₂
    obtain ⟨y₃,hy₃,hy₃'⟩ := lim h₃
    exact nc x ⟨hx1,hno y₂ hy₂ ▸ hy₂',hno y₃ hy₃ ▸ hy₃'⟩
  obtain ⟨y,hy,hyx⟩ := two
  obtain ⟨xs,hxs,txs⟩ := exists_seq_tendsto hK hx
  obtain ⟨ys,hys,tys⟩ := exists_seq_tendsto hK hy
  obtain ⟨ℓ,⟨hℓ,xℓ,yℓ⟩,-⟩ := P.join x y hyx.symm
  have ev : ∀ᶠ n in atTop, xs n ≠ ys n :=
    (txs.prodMk_nhds tys).eventually
      ((isOpen_ne_fun continuous_fst continuous_snd).eventually_mem (show x ≠ y from hyx.symm))
  -- the limit lies on the join of the two limit points
  have sub : ∀ p ∈ (K₀ : Set Q), p ∈ ℓ := by
    intro p hp
    obtain ⟨ps,hps,tps⟩ := exists_seq_tendsto hK hp
    let F : ℕ → Distinct Q × Q := fun n =>
      if h : xs n ≠ ys n then (⟨(xs n,ys n),h⟩,ps n) else (⟨(x,y),hyx.symm⟩,p)
    have tF : Tendsto F atTop (𝓝 (⟨(x,y),hyx.symm⟩,p)) := by
      have emb : IsEmbedding (fun z : Distinct Q × Q => (z.1.val,z.2)) :=
        IsEmbedding.subtypeVal.prodMap IsEmbedding.id
      rw [emb.tendsto_nhds_iff]
      refine ((txs.prodMk_nhds tys).prodMk_nhds tps).congr' ?_
      filter_upwards [ev] with n hn
      simp only [F,Function.comp_apply,dif_pos hn]
    have mem : ∀ᶠ n in atTop, F n ∈ {z : Distinct Q × Q |
        ∀ l ∈ P.lines, z.1.val.1 ∈ l → z.1.val.2 ∈ l → z.2 ∈ l} := by
      filter_upwards [ev] with n hn
      simp only [F,dif_pos hn]
      intro l hl a b
      have e : l = (K n : Set Q) := (P.join _ _ hn).unique ⟨hl,a,b⟩ ⟨hmem n,hxs n,hys n⟩
      rw [e]
      exact hps n
    exact P.closedJoin.mem_of_tendsto tF mem ℓ hℓ xℓ yℓ
  -- every point of the join is in the limit
  have sup : ∀ z ∈ ℓ, z ∈ (K₀ : Set Q) := by
    intro z hz
    have off : ∃ u, u ∉ ℓ := by
      by_cases z₁ : z ∈ l₁
      · by_cases z₂ : z ∈ l₂
        · have z₃ : z ∉ l₃ := fun z₃ => nc z ⟨z₁,z₂,z₃⟩
          exact P.exists_off h₃ h₁ h₂ hℓ (fun p ⟨a,b,c⟩ => nc p ⟨b,c,a⟩) hz z₃
        · exact P.exists_off h₂ h₁ h₃ hℓ (fun p ⟨a,b,c⟩ => nc p ⟨b,a,c⟩) hz z₂
      · exact P.exists_off h₁ h₂ h₃ hℓ nc hz z₁
    obtain ⟨u,uℓ⟩ := off
    have zu : z ≠ u := fun e => uℓ (e ▸ hz)
    obtain ⟨m,⟨hm,zm,um⟩,-⟩ := P.join z u zu
    have mℓ : ℓ ≠ m := fun e => uℓ (e ▸ um)
    obtain ⟨q,qK,qm⟩ := lim hm
    have qz : q = z := (P.meet ℓ hℓ m hm mℓ).unique ⟨sub q qK,qm⟩ ⟨hz,zm⟩
    exact qz ▸ qK
  show (K₀ : Set Q) ∈ P.lines
  rw [Set.Subset.antisymm sub sup]
  exact hℓ

/-- The lines as nonempty compact sets. -/
abbrev Line := {K : NonemptyCompacts Q | (K : Set Q) ∈ P.lines}

variable [CompactSpace Q]

theorem compactSpace_line {l₁ l₂ l₃ : Set Q} (h₁ : l₁ ∈ P.lines) (h₂ : l₂ ∈ P.lines)
    (h₃ : l₃ ∈ P.lines) (nc : ∀ p, ¬(p ∈ l₁ ∧ p ∈ l₂ ∧ p ∈ l₃)) : CompactSpace P.Line :=
  isCompact_iff_compactSpace.mp (P.isClosed_lines h₁ h₂ h₃ nc).isCompact

/-- A line of the plane as a nonempty compact set. -/
def toLine {l : Set Q} (hl : l ∈ P.lines) : P.Line :=
  ⟨⟨⟨l,(P.closed_line hl).isCompact⟩,P.line_nonempty hl⟩,hl⟩

omit [CompactSpace Q] in
theorem isClosed_incidence :
    IsClosed {x : Q × P.Line | x.1 ∈ ((x.2 : NonemptyCompacts Q) : Set Q)} :=
  isClosed_mem_compacts.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

theorem join_unique (a b : Q) (h : a ≠ b) :
    ∃! l : P.Line, a ∈ ((l : NonemptyCompacts Q) : Set Q) ∧ b ∈ ((l : NonemptyCompacts Q) : Set Q) := by
  obtain ⟨l,⟨hl,al,bl⟩,u⟩ := P.join a b h
  refine ⟨P.toLine hl,⟨al,bl⟩,fun k ⟨ak,bk⟩ => ?_⟩
  have e : ((k : NonemptyCompacts Q) : Set Q) = l := u _ ⟨k.property,ak,bk⟩
  exact Subtype.ext (NonemptyCompacts.ext e)

omit [CompactSpace Q] in
theorem meet_unique (l m : P.Line) (h : l ≠ m) :
    ∃! a, a ∈ ((l : NonemptyCompacts Q) : Set Q) ∧ a ∈ ((m : NonemptyCompacts Q) : Set Q) :=
  P.meet _ l.property _ m.property fun e => h (Subtype.ext (NonemptyCompacts.ext e))

end LoopPlane
end MRCN.Split.Pseudolinear.Disk
