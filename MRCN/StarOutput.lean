import MRCN.CrossNumbering
import MRCN.DenseOutput
import MRCN.ThreeModels

/-! # The star reduction on bit lists

The map sends a MaxCut threshold instance to a crossing threshold instance by
adding a disjoint star. It is defined on every bit list, and one output is
correct for the convex, straight and pseudolinear optima. Charged cost is
treated separately. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.StarOut
open Finset Split DenseOut Incidence.Wiring
open scoped Classical

/-- The listed graph on the vertices below N. -/
def table (N : ℕ) (es : List (ℕ × ℕ)) (h : ∀ e ∈ es, e.1 < N ∧ e.2 < N) : Fin es.length → Pair (Fin N) :=
  fun j => (⟨(es[j.val]'j.isLt).1, (h _ (List.getElem_mem j.isLt)).1⟩,
    ⟨(es[j.val]'j.isLt).2, (h _ (List.getElem_mem j.isLt)).2⟩)

theorem table_simple {N : ℕ} {es : List (ℕ × ℕ)} (h : Plain N es) : Graph.Simple (table N es h.1) := by
  obtain ⟨lt, ne, nd, sw⟩ := h
  refine ⟨fun i e => ne _ (List.getElem_mem i.isLt) (congrArg Fin.val e), fun i j e => ?_, fun i j e => ?_⟩
  · exact Fin.ext ((nd.getElem_inj_iff).mp
      (Prod.ext (congrArg (fun p => p.1.val) e) (congrArg (fun p => p.2.val) e)))
  · refine sw _ (List.getElem_mem j.isLt) ?_
    have : (es[j.val]'j.isLt).swap = es[i.val]'i.isLt :=
      Prod.ext (congrArg (fun p => p.1.val) e).symm (congrArg (fun p => p.2.val) e).symm
    rw [this]
    exact List.getElem_mem i.isLt

/-- Threshold MaxCut on simple graphs, as a language. -/
def cutLanguage (x : List Bool) : Prop :=
  ∃ N c es, ∃ h : Plain N es, x = graphBits N c es ∧ c ≤ mc (table N es h.1)

/-- Threshold crossing number on simple graphs in each drawing model. -/
def crossLanguage (κ : Kind) (y : List Bool) : Prop :=
  ∃ N K es, ∃ h : Plain N es, y = graphBits N K es ∧ K ≤ κ.best (table N es h.1)

/-! ## The output graph -/

def apart (e f : ℕ × ℕ) : Bool := e.1 != f.1 && e.1 != f.2 && e.2 != f.1 && e.2 != f.2

/-- Twice the number of independent edge pairs. -/
def loose (es : List (ℕ × ℕ)) : ℕ := (es.map fun e => es.countP (apart e)).sum

/-- The star size. The multiplier q is one for exact thresholds and a larger
constant for a fixed approximation ratio. -/
def leaves (q : ℕ) (es : List (ℕ × ℕ)) : ℕ := q * (loose es / 2 + 1)

def spokeList (N t : ℕ) : List (ℕ × ℕ) := (List.range t).map fun j => (N, N + (1 + j))

def starList (q N : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) := es ++ spokeList N (leaves q es)

def starBits (q N c : ℕ) (es : List (ℕ × ℕ)) : List Bool :=
  graphBits (N + (1 + leaves q es)) (leaves q es * c) (starList q N es)

theorem countP_sum {α : Type} (p : α → Bool) (l : List α) :
    l.countP p = ∑ j : Fin l.length, tick (p (l[j.val]'j.isLt) = true) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.countP_cons, ih]
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ]
    rw [Nat.add_comm]
    congr 1
    by_cases e : p a = true
    · rw [if_pos e, yes e]
    · rw [if_neg e, no e]

theorem map_sum {α : Type} (f : α → ℕ) (l : List α) :
    (l.map f).sum = ∑ j : Fin l.length, f (l[j.val]'j.isLt) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Fin.sum_univ_succ, Fin.val_zero,
      List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]

theorem loose_eq {N : ℕ} {es : List (ℕ × ℕ)} (h : ∀ e ∈ es, e.1 < N ∧ e.2 < N) :
    loose es / 2 = independent (table N es h) := by
  unfold independent Split.score pairs tally loose
  rw [map_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [countP_sum]
  refine sum_congr rfl fun j _ => ?_
  congr 1
  simp [apart, separate, table, Fin.ext_iff, and_assoc]

theorem spoke_length (N t : ℕ) : (spokeList N t).length = t := by simp [spokeList]

variable {q : ℕ}

theorem star_lt {N : ℕ} {es : List (ℕ × ℕ)} (h : ∀ e ∈ es, e.1 < N ∧ e.2 < N) :
    ∀ e ∈ starList q N es, e.1 < N + (1 + leaves q es) ∧ e.2 < N + (1 + leaves q es) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · have := h e he
    omega
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    have := List.mem_range.mp hj
    dsimp only
    omega

/-- The serialized graph is the disjoint star graph up to labels. -/
def number {N : ℕ} {es : List (ℕ × ℕ)} (h : ∀ e ∈ es, e.1 < N ∧ e.2 < N) :
    Numbering (Split.star (table N es h) (leaves q es)) (table _ (starList q N es) (star_lt h)) where
  vertex := (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
  edge := finSumFinEquiv.trans (finCongr (by simp [starList, spoke_length]))
  ends := by
    rintro (i | j)
    · refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;>
        simp [table, Split.star, src, lift, starList, List.getElem_append_left]
    · refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;>
        simp [table, Split.star, spokes, fan, joiner, starList, spokeList]

theorem star_plain {N : ℕ} {es : List (ℕ × ℕ)} (h : Plain N es) :
    Plain (N + (1 + leaves q es)) (starList q N es) := by
  obtain ⟨lt, ne, nd, sw⟩ := h
  have old {e} (he : e ∈ es) := lt e he
  have new {e} (he : e ∈ spokeList N (leaves q es)) : e.1 = N ∧ N < e.2 := by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
    exact ⟨rfl, by dsimp only; omega⟩
  refine ⟨star_lt lt, fun e he => ?_, ?_, fun e he hs => ?_⟩
  · rcases List.mem_append.mp he with he | he
    · exact ne e he
    · have := new he
      omega
  · refine List.nodup_append.mpr ⟨nd, ?_, fun a ha b hb e => ?_⟩
    · refine List.Nodup.map (fun a b e => ?_) List.nodup_range
      have := congrArg Prod.snd e
      dsimp only at this
      omega
    · subst e
      have := old ha
      have := new hb
      omega
  · rcases List.mem_append.mp he with he | he <;> rcases List.mem_append.mp hs with hs | hs
    · exact sw e he hs
    · have := old he
      have := new hs
      simp only [Prod.fst_swap, Prod.snd_swap] at this
      omega
    · have := new he
      have := old hs
      simp only [Prod.fst_swap, Prod.snd_swap] at this
      omega
    · have := new he
      have := new hs
      simp only [Prod.fst_swap, Prod.snd_swap] at this
      omega

/-- All three optima of the serialized graph lie in the star interval. -/
theorem best_interval (hq : 0 < q) {N : ℕ} {es : List (ℕ × ℕ)} (h : ∀ e ∈ es, e.1 < N ∧ e.2 < N) (κ : Kind) :
    let H := table _ (starList q N es) (star_lt h)
    leaves q es * mc (table N es h) ≤ κ.best H ∧ κ.best H < leaves q es * (mc (table N es h) + 1) := by
  intro H
  have lo := (star_interval (table N es h) (leaves q es) Split.convex).1.trans (number h).lower
  have hi := (number h).upper.trans (star_interval (table N es h) (leaves q es) abstractOrders).2
  have a : Kind.convex.best H ≤ κ.best H ∧ κ.best H ≤ Kind.pseudolinear.best H := by
    have cs := Kind.convex_le_straight H
    have sp := Kind.straight_le_pseudolinear H
    cases κ
    · exact ⟨le_rfl, cs.trans sp⟩
    · exact ⟨cs, sp⟩
    · exact ⟨cs.trans sp, le_rfl⟩
  have e := loose_eq h
  have l : independent (table N es h) + 1 ≤ leaves q es := by
    rw [← e]
    exact Nat.le_mul_of_pos_left _ hq
  refine ⟨lo.trans a.1, (a.2.trans hi).trans_lt ?_⟩
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem threshold (hq : 0 < q) {N : ℕ} {es : List (ℕ × ℕ)} (h : ∀ e ∈ es, e.1 < N ∧ e.2 < N) (κ : Kind) (c : ℕ) :
    c ≤ mc (table N es h) ↔ leaves q es * c ≤ κ.best (table _ (starList q N es) (star_lt h)) := by
  obtain ⟨lo, hi⟩ := best_interval hq h κ
  constructor
  · exact fun a => (Nat.mul_le_mul_left _ a).trans lo
  · intro a
    exact Nat.lt_succ_iff.mp (lt_of_mul_lt_mul_left (a.trans_lt hi) (Nat.zero_le _))

/-! ## Approximate values -/

theorem best_eq {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J] {G : I → Pair X}
    {H : J → Pair Y} (M : Numbering G H) (κ : Kind) : κ.best G = κ.best H := by
  let W : Numbering H G := ⟨M.vertex.symm, M.edge.symm, fun j => by
    obtain ⟨i, rfl⟩ := M.edge.surjective j
    rw [M.ends]
    exact Prod.ext (by simp) (by simp)⟩
  have straight {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J] {G : I → Pair X}
      {H : J → Pair Y} (M : Numbering G H) : opt Split.straight H ≤ opt Split.straight G := by
    obtain ⟨_, ⟨d, _, rfl⟩, e⟩ := attained Split.straight H
    have s : Split.score G (geom (d ∘ M.vertex)) = Split.score H (geom d) := by
      apply M.reindex
      intro i j
      rw [M.ends, M.ends]
      rfl
    rw [← e, ← s]
    exact le_opt Split.straight G ⟨_, trivial, rfl⟩
  cases κ
  · exact le_antisymm M.lower W.lower
  · exact le_antisymm (straight W) (straight M)
  · exact le_antisymm W.upper M.upper

/-- Corollary 3.5 on the serialized graph. For a fixed gap l < ρh there are a
fixed multiplier and a fixed rational cutoff that decide the MaxCut promise
from any ρ-approximate value of any of the three optima. -/
theorem serialized_gap {ρ hi lo : ℝ} (pos : 0 ≤ ρ) (gap : lo < ρ*hi) :
    ∃ (q : ℕ) (b : ℚ), 0 < q ∧ ∀ {N : ℕ} {es : List (ℕ × ℕ)} (h : Plain N es) (Q : ℕ), 0 < Q →
      ∀ (κ : Kind) (v : ℝ), let z := κ.best (table _ (starList q N es) (star_lt h.1))
        ρ*z ≤ v → v ≤ z →
        (hi*Q ≤ mc (table N es h.1) → (b:ℝ) < v/(leaves q es*(Q:ℝ))) ∧
        ((mc (table N es h.1):ℝ) ≤ lo*Q → v/(leaves q es*(Q:ℝ)) < b) := by
  obtain ⟨q, b, hq, H⟩ := approximation_gap pos gap
  refine ⟨q, b, hq, fun {N es} h Q hQ κ v => ?_⟩
  have e : q * (independent (table N es h.1) + 1) = leaves q es := by rw [← loose_eq h.1]; rfl
  have r := (H (table N es h.1) (table_simple h) Q hQ).2 κ v
  have k : ∀ t, t = leaves q es → κ.best (Split.star (table N es h.1) t) =
      κ.best (table _ (starList q N es) (star_lt h.1)) := by
    rintro _ rfl
    exact best_eq (number h.1) κ
  simp only [k _ e, e] at r
  exact r

/-! ## The total map -/

def unflat : List ℕ → List (ℕ × ℕ)
  | a :: b :: xs => (a, b) :: unflat xs
  | _ => []

theorem unflat_flat (es : List (ℕ × ℕ)) : unflat (flat es) = es := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [flat_cons, unflat, ih]

def decode (x : List Bool) : Option (ℕ × ℕ × List (ℕ × ℕ)) :=
  match readFields x with
  | N :: c :: rest => if graphBits N c (unflat rest) = x ∧ Plain N (unflat rest) then some (N, c, unflat rest) else none
  | _ => none

theorem decode_iff (x : List Bool) (N c : ℕ) (es : List (ℕ × ℕ)) :
    decode x = some (N, c, es) ↔ graphBits N c es = x ∧ Plain N es := by
  constructor
  · intro h
    unfold decode at h
    split at h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        assumption
      · contradiction
    · contradiction
  · rintro ⟨rfl, p⟩
    have e : readFields (graphBits N c es) = N :: c :: flat es := readFields_value _
    unfold decode
    rw [e]
    simp only [unflat_flat]
    rw [if_pos ⟨trivial, p⟩]

def translate (q : ℕ) (x : List Bool) : List Bool :=
  match decode x with
  | some (N, c, es) => starBits q N c es
  | none => noBits

theorem no_instance (κ : Kind) : ¬crossLanguage κ noBits := by
  rintro ⟨N, K, es, h, e, le⟩
  obtain ⟨rfl, rfl, rfl⟩ := graphBits_injective e
  have b := ETR.opt_le_choose (κ.model _) (table 0 [] h.1)
  exact absurd (le.trans b) (by decide)

/-- On every bit list, the MaxCut threshold holds exactly when the crossing
threshold of the output holds, in each of the three models. -/
theorem translate_correct (hq : 0 < q) (κ : Kind) (x : List Bool) : cutLanguage x ↔ crossLanguage κ (translate q x) := by
  cases hd : decode x with
  | none =>
    refine iff_of_false ?_ (by rw [translate, hd]; exact no_instance κ)
    rintro ⟨N, c, es, h, e, -⟩
    rw [(decode_iff x N c es).mpr ⟨e.symm, h⟩] at hd
    contradiction
  | some p =>
    obtain ⟨N, c, es⟩ := p
    obtain ⟨rfl, h⟩ := (decode_iff x N c es).mp hd
    have v : translate q (graphBits N c es) = starBits q N c es := by rw [translate, hd]
    rw [v]
    constructor
    · rintro ⟨N', c', es', h', e, le⟩
      obtain ⟨rfl, rfl, rfl⟩ := graphBits_injective e
      exact ⟨_, _, _, star_plain h, rfl, (threshold hq h.1 κ c).mp le⟩
    · rintro ⟨N', K, es', h', e, le⟩
      obtain ⟨rfl, rfl, rfl⟩ := graphBits_injective e
      exact ⟨N, c, es, h, rfl, (threshold hq h.1 κ c).mpr le⟩

end MRCN.StarOut
