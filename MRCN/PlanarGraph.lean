import MRCN.PlanarConstants
import Mathlib.Logic.Relation

/-!
# The planar reduction as an abstract graph: simple, connected, bipartite, treedepth ≤ 5

`Red.Adj K arcs` is the adjacency relation of the output graph of Theorem 3.7's
reduction. Its vertices are the valid vertices `Vx`:
- `D m` for `m < na`, `E m` for `m < nb`;
- `a k` for `k ≤ Ln`, `b q` for `q ≤ r`;
- `x` and `y`.

Its edges are the `eds e` for `e : Edge`, the same edge list as the convex
drawing, with each source edge joining `a (i+1)` to the symbol of word
position `i`. The display order plays no role in the abstract graph.

- **Simple.** `eds_valid`, `eds_ne`, `eds_inj`: every listed edge joins two
  distinct valid vertices, and no edge is listed twice. So the graph has
  exactly `2·na + 2·nb + Ln` edges (`card_edge`).
- **Connected.** `connected`, for `K > 0` and at least one arc: every two
  vertices are joined by a path (`Relation.ReflTransGen Adj`).
- **Bipartite.** `bipartite`: an explicit 2-coloring.

The pinned Mathlib build does not include `SimpleGraph`, and building it is a
large job, so the graph notions here are written directly. `Connected`,
`Bipartite` and `ElimForest` are the textbook definitions over an adjacency
relation.
- **Treedepth ≤ 5.** `treedepth_le`. `ElimForest G k` is the standard
  certificate: a rooted forest on the vertices, given by parent pointers and
  depths with roots at depth 1 and every depth at most `k`, such that every
  edge joins a vertex to one of its proper ancestors. The forest here is
  `y → x → b_q → a_{i+1} → D` (with `a_0` under `x`), and `E` under its block
  vertex.
-/

set_option autoImplicit false
noncomputable section
namespace MRCN.Planar

/-- Every two vertices are joined by a path. -/
def Connected {W : Type} (A : W → W → Prop) : Prop := ∀ u v, Relation.ReflTransGen A u v

/-- A proper 2-coloring exists. -/
def Bipartite {W : Type} (A : W → W → Prop) : Prop := ∃ c : W → Fin 2, ∀ u v, A u v → c u ≠ c v

/-- An elimination forest of height at most `k`. `par v = some u` says `u` is
the parent of `v`. Every edge joins a vertex to a proper ancestor. -/
structure ElimForest {W : Type} (A : W → W → Prop) (k : ℕ) where
  par : W → Option W
  dep : W → ℕ
  dep_root : ∀ v, par v = none → dep v = 1
  dep_par : ∀ v u, par v = some u → dep v = dep u + 1
  dep_le : ∀ v, dep v ≤ k
  closure : ∀ u v, A u v →
    Relation.TransGen (fun a b => par b = some a) u v ∨
      Relation.TransGen (fun a b => par b = some a) v u

/-- Treedepth at most `k`. -/
def TreedepthLE {W : Type} (A : W → W → Prop) (k : ℕ) : Prop := Nonempty (ElimForest A k)

namespace Red
open Finset
variable {r : ℕ} (K : ℕ) (arcs : List (Fin r × Fin r))

abbrev len : ℕ := (McGarvey.word r arcs).length

/-- The symbol at word position `i`. -/
def sym (i : Fin (len arcs)) : ℕ := ((McGarvey.word r arcs).get i).val

def eds (e : Edge (na K arcs) (nb r K) (len arcs)) : V × V :=
  ends (bA K arcs) (bB r K) (sym arcs) e

def Valid : V → Prop
  | .D m => m < na K arcs
  | .E m => m < nb r K
  | .a k => k ≤ Ln arcs
  | .b q => q ≤ r
  | .x => True
  | .y => True

abbrev Vx := {v : V // Valid K arcs v}

/-- Adjacency in the output graph of the reduction. -/
def Adj (u v : Vx K arcs) : Prop :=
  u ≠ v ∧ ∃ e, eds K arcs e = (u.1, v.1) ∨ eds K arcs e = (v.1, u.1)

theorem adj_symm : Symmetric (Adj K arcs) := fun _ _ ⟨ne, e, h⟩ => ⟨ne.symm, e, h.symm⟩

theorem len_eq (loop : ∀ a ∈ arcs, a.1 ≠ a.2) : len arcs = Ln arcs :=
  (word_sum (fun _ => 0) arcs loop).2

/-! ## Simple -/

theorem eds_valid (loop : ∀ a ∈ arcs, a.1 ≠ a.2) (e : Edge (na K arcs) (nb r K) (len arcs)) :
    Valid K arcs (eds K arcs e).1 ∧ Valid K arcs (eds K arcs e).2 := by
  have hl := len_eq arcs loop
  rcases e with m | m | m | m | i
  · exact ⟨m.isLt, trivial⟩
  · exact ⟨m.isLt, bA_le_top K arcs m⟩
  · exact ⟨m.isLt, trivial⟩
  · exact ⟨m.isLt, bB_le r K m⟩
  · exact ⟨show i.val + 1 ≤ Ln arcs by have := i.isLt; omega,
      ((McGarvey.word r arcs).get i).isLt.le⟩

theorem eds_ne (e : Edge (na K arcs) (nb r K) (len arcs)) :
    (eds K arcs e).1 ≠ (eds K arcs e).2 := by
  rcases e with m | m | m | m | i <;> simp [eds, ends]

theorem eds_inj : Function.Injective (eds K arcs) := by
  intro e f h
  rcases e with m | m | m | m | i <;> rcases f with m' | m' | m' | m' | i' <;>
    simp_all [eds, ends, Fin.ext_iff]

theorem adj_mk (e : Edge (na K arcs) (nb r K) (len arcs)) (u v : Vx K arcs)
    (h : eds K arcs e = (u.1, v.1)) : Adj K arcs u v ∧ Adj K arcs v u := by
  have ne : u ≠ v := fun huv => eds_ne K arcs e (by rw [h]; exact congrArg Subtype.val huv)
  exact ⟨⟨ne, e, Or.inl h⟩, ⟨ne.symm, e, Or.inr h⟩⟩

/-! ## Connected -/

theorem exists_of_sz {n : ℕ} (b : Fin n → ℕ) (c : ℕ) (h : 0 < sz b c) : ∃ m, b m = c := by
  by_contra g
  push_neg at g
  have : sz b c = 0 := sum_eq_zero fun m _ => if_neg (g m)
  omega

theorem bundle_exists (hK : 0 < K) (k : ℕ) (hk : k ≤ Ln arcs) : ∃ m, bA K arcs m = k := by
  apply exists_of_sz
  rcases k with _ | k
  · rw [szA_zero]
    exact Nat.mul_pos hK (Nat.succ_pos _)
  · rw [szA_succ K arcs k (by omega)]
    exact Nat.mul_pos hK (by omega)

theorem block_exists (hK : 0 < K) (q : ℕ) (hq : q ≤ r) : ∃ m, bB r K m = q := by
  apply exists_of_sz
  rcases lt_or_eq_of_le hq with hq | rfl
  · rw [szB_lt K hK q hq]
    exact hK
  · rw [szB_top K hK]
    exact Nat.mul_pos hK (Nat.succ_pos _)

theorem connected (hK : 0 < K) (loop : ∀ a ∈ arcs, a.1 ≠ a.2) (ne : arcs ≠ []) :
    Connected (Adj K arcs) := by
  have hl := len_eq arcs loop
  have hpos : 0 < len arcs := by
    obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil ne
    rw [hl, Ln, List.length_cons]
    exact Nat.mul_pos (by omega) a.1.pos
  let R := Relation.ReflTransGen (Adj K arcs) ⟨V.y, trivial⟩
  have rD : ∀ m (hm : m < na K arcs), R ⟨V.D m, hm⟩ :=
    fun m hm => .single (adj_mk K arcs (.inl ⟨m, hm⟩) ⟨V.D m, hm⟩ ⟨V.y, trivial⟩ rfl).2
  have rA : ∀ k (hk : k ≤ Ln arcs), R ⟨V.a k, hk⟩ := by
    intro k hk
    obtain ⟨m, hm⟩ := bundle_exists K arcs hK k hk
    exact (rD m.val m.isLt).tail
      (adj_mk K arcs (.inr (.inl m)) ⟨V.D m.val, m.isLt⟩ ⟨V.a k, hk⟩
        (by simp [eds, ends, hm])).1
  have h1 : 0 + 1 ≤ Ln arcs := by omega
  have hs : sym arcs ⟨0, hpos⟩ ≤ r := ((McGarvey.word r arcs).get ⟨0, hpos⟩).isLt.le
  obtain ⟨m0, hm0⟩ := block_exists K hK (sym arcs ⟨0, hpos⟩) hs
  have rx : R ⟨V.x, trivial⟩ :=
    (((rA (0 + 1) h1).tail
      (adj_mk K arcs (.inr (.inr (.inr (.inr ⟨0, hpos⟩)))) ⟨V.a (0 + 1), h1⟩
        ⟨V.b (sym arcs ⟨0, hpos⟩), hs⟩ rfl).1).tail
      (adj_mk K arcs (.inr (.inr (.inr (.inl m0)))) ⟨V.E m0.val, m0.isLt⟩
        ⟨V.b (sym arcs ⟨0, hpos⟩), hs⟩ (by simp [eds, ends, hm0])).2).tail
      (adj_mk K arcs (.inr (.inr (.inl m0))) ⟨V.E m0.val, m0.isLt⟩ ⟨V.x, trivial⟩ rfl).1
  have rE : ∀ m (hm : m < nb r K), R ⟨V.E m, hm⟩ :=
    fun m hm => rx.tail
      (adj_mk K arcs (.inr (.inr (.inl ⟨m, hm⟩))) ⟨V.E m, hm⟩ ⟨V.x, trivial⟩ rfl).2
  have all : ∀ v, R v := by
    rintro ⟨v, hv⟩
    rcases v with m | m | k | q | _ | _
    · exact rD m hv
    · exact rE m hv
    · exact rA k hv
    · obtain ⟨m, hm⟩ := block_exists K hK q hv
      exact (rE m.val m.isLt).tail
        (adj_mk K arcs (.inr (.inr (.inr (.inl m)))) ⟨V.E m.val, m.isLt⟩ ⟨V.b q, hv⟩
          (by simp [eds, ends, hm])).1
    · exact rx
    · exact .refl
  intro u v
  exact (Relation.ReflTransGen.symmetric (adj_symm K arcs) (all u)).trans (all v)

/-! ## Bipartite -/

def col : V → Fin 2
  | .y => 0
  | .D _ => 1
  | .a _ => 0
  | .b _ => 1
  | .E _ => 0
  | .x => 1

theorem bipartite : Bipartite (Adj K arcs) :=
  ⟨fun v => col v.1, fun u v h => by
    show col u.1 ≠ col v.1
    obtain ⟨-, e, he | he⟩ := h <;>
    · rcases e with m | m | m | m | i <;> simp only [eds, ends, Prod.mk.injEq] at he <;>
        rw [← he.1, ← he.2] <;> simp [col]⟩

/-! ## Treedepth ≤ 5 -/

def parV : V → Option V
  | .y => none
  | .x => some .y
  | .b _ => some .x
  | .a 0 => some .x
  | .a (k + 1) => if h : k < len arcs then some (.b (sym arcs ⟨k, h⟩)) else none
  | .D m => if h : m < na K arcs then some (.a (bA K arcs ⟨m, h⟩)) else none
  | .E m => if h : m < nb r K then some (.b (bB r K ⟨m, h⟩)) else none

def depV : V → ℕ
  | .y => 1
  | .x => 2
  | .b _ => 3
  | .a 0 => 3
  | .a (_ + 1) => 4
  | .D m => if h : m < na K arcs then (if bA K arcs ⟨m, h⟩ = 0 then 4 else 5) else 1
  | .E m => if m < nb r K then 4 else 1

theorem valid_par {b c : V} (hc : Valid K arcs c) (h : parV K arcs c = some b) :
    Valid K arcs b := by
  rcases c with m | m | k | q | _ | _
  · simp only [parV] at h
    split_ifs at h
    cases h
    exact bA_le_top K arcs _
  · simp only [parV] at h
    split_ifs at h
    cases h
    exact bB_le r K _
  · rcases k with _ | k
    · simp only [parV] at h
      cases h
      trivial
    · simp only [parV] at h
      split_ifs at h
      cases h
      exact ((McGarvey.word r arcs).get _).isLt.le
  · simp only [parV] at h
    cases h
    trivial
  · simp only [parV] at h
    cases h
    trivial
  · simp [parV] at h

def par (v : Vx K arcs) : Option (Vx K arcs) :=
  (parV K arcs v.1).pmap Subtype.mk fun _ ha => valid_par K arcs v.2 ha

theorem par_eq (v u : Vx K arcs) : par K arcs v = some u ↔ parV K arcs v.1 = some u.1 := by
  unfold par
  rw [Option.pmap_eq_some_iff]
  constructor
  · rintro ⟨a, ha, hx, rfl⟩
    exact hx
  · intro h
    exact ⟨u.1, u.2, h, rfl⟩

/-- Proper ancestry in the forest, on all of `V`. -/
def anc : V → V → Prop := Relation.TransGen fun a b => parV K arcs b = some a

theorem lift {a c : V} (h : anc K arcs a c) (ha : Valid K arcs a) (hc : Valid K arcs c) :
    Relation.TransGen (fun u v : Vx K arcs => par K arcs v = some u) ⟨a, ha⟩ ⟨c, hc⟩ := by
  revert hc
  induction h with
  | single h => exact fun hc => .single ((par_eq K arcs _ _).mpr h)
  | tail _ hbc ih =>
    exact fun hc => (ih (valid_par K arcs hc hbc)).tail ((par_eq K arcs _ _).mpr hbc)

theorem anc_yx : anc K arcs V.y V.x := .single rfl

theorem anc_xb (q : ℕ) : anc K arcs V.x (V.b q) := .single rfl

theorem anc_yb (q : ℕ) : anc K arcs V.y (V.b q) := (anc_yx K arcs).tail rfl

theorem anc_ya (loop : ∀ a ∈ arcs, a.1 ≠ a.2) (k : ℕ) (hk : k ≤ Ln arcs) :
    anc K arcs V.y (V.a k) := by
  rcases k with _ | k
  · exact (anc_yx K arcs).tail rfl
  · have : k < len arcs := by rw [len_eq arcs loop]; omega
    exact (anc_yb K arcs (sym arcs ⟨k, this⟩)).tail (by simp [parV, this])

theorem anc_eds (loop : ∀ a ∈ arcs, a.1 ≠ a.2) (e : Edge (na K arcs) (nb r K) (len arcs)) :
    anc K arcs (eds K arcs e).2 (eds K arcs e).1 := by
  rcases e with m | m | m | m | i
  · exact (anc_ya K arcs loop _ (bA_le_top K arcs m)).tail (by simp [eds, ends, parV, m.isLt])
  · exact .single (by simp [eds, ends, parV, m.isLt])
  · exact (anc_xb K arcs (bB r K m)).tail (by simp [eds, ends, parV, m.isLt])
  · exact .single (by simp [eds, ends, parV, m.isLt])
  · exact .single (by simp [eds, ends, parV, i.isLt, sym])

theorem treedepth_le (loop : ∀ a ∈ arcs, a.1 ≠ a.2) : TreedepthLE (Adj K arcs) 5 := by
  have hl := len_eq arcs loop
  refine ⟨⟨par K arcs, fun v => depV K arcs v.1, ?_, ?_, ?_, ?_⟩⟩
  · rintro ⟨v, hv⟩ h
    simp only [par, Option.pmap_eq_none_iff] at h
    rcases v with m | m | k | q | _ | _
    · simp [parV, show m < na K arcs from hv] at h
    · simp [parV, show m < nb r K from hv] at h
    · rcases k with _ | k
      · simp [parV] at h
      · have : k < len arcs := by have : k + 1 ≤ Ln arcs := hv; omega
        simp [parV, this] at h
    · simp [parV] at h
    · simp [parV] at h
    · rfl
  · rintro ⟨v, hv⟩ ⟨u, hu⟩ h
    rw [par_eq] at h
    simp only at h ⊢
    rcases v with m | m | k | q | _ | _
    · have hm : m < na K arcs := hv
      simp only [parV, dif_pos hm] at h
      cases h
      simp only [depV, dif_pos hm]
      rcases hb : bA K arcs ⟨m, hm⟩ with _ | c <;> simp
    · have hm : m < nb r K := hv
      simp only [parV, dif_pos hm] at h
      cases h
      simp [depV, hm]
    · rcases k with _ | k
      · simp only [parV] at h
        cases h
        rfl
      · have : k < len arcs := by have : k + 1 ≤ Ln arcs := hv; omega
        simp only [parV, dif_pos this] at h
        cases h
        rfl
    · simp only [parV] at h
      cases h
      rfl
    · simp only [parV] at h
      cases h
      rfl
    · simp [parV] at h
  · rintro ⟨v, hv⟩
    rcases v with m | m | k | q | _ | _
    · simp only [depV]
      split_ifs <;> omega
    · simp only [depV]
      split_ifs <;> omega
    · rcases k with _ | k <;> simp [depV]
    · simp [depV]
    · simp [depV]
    · simp [depV]
  · intro u v h
    obtain ⟨-, e, he | he⟩ := h
    · have := anc_eds K arcs loop e
      rw [he] at this
      exact Or.inr (lift K arcs this v.2 u.2)
    · have := anc_eds K arcs loop e
      rw [he] at this
      exact Or.inl (lift K arcs this u.2 v.2)

end Red
end MRCN.Planar
