import MRCN.PlanarCompile
import MRCN.StarOutput

/-! # The planar reduction on bit lists

The map sends a feedback arc set instance to a crossing threshold instance on
the planar graph of Theorem 3.9. It is defined on every bit list, and one
output is correct for the convex, straight and pseudolinear optima. Charged
cost is treated separately. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.PlanarOut
open Finset Split DenseOut Incidence.Wiring StarOut Planar
open scoped Classical

/-! ## Listing a finite graph -/

def listing {n m : ℕ} (G : Fin m → Pair (Fin n)) : List (ℕ × ℕ) :=
  List.ofFn fun i => ((G i).1.val, (G i).2.val)

theorem listing_lt {n m : ℕ} (G : Fin m → Pair (Fin n)) : ∀ e ∈ listing G, e.1 < n ∧ e.2 < n := by
  intro e he
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
  exact ⟨(G i).1.isLt, (G i).2.isLt⟩

theorem listing_plain {n m : ℕ} {G : Fin m → Pair (Fin n)} (g : Graph.Simple G) : Plain n (listing G) := by
  refine ⟨listing_lt G, fun e he => ?_, List.nodup_ofFn.mpr fun i j e => ?_, fun e he hs => ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    exact fun h => g.1 i (Fin.ext h)
  · simp only [Prod.mk.injEq] at e
    exact g.2.1 (Prod.ext (Fin.ext e.1) (Fin.ext e.2))
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    obtain ⟨j, h⟩ := List.mem_ofFn.mp hs
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at h
    exact g.2.2 j i (Prod.ext (Fin.ext h.1) (Fin.ext h.2))

def listed {n m : ℕ} (G : Fin m → Pair (Fin n)) : Numbering G (table n (listing G) (listing_lt G)) where
  vertex := Equiv.refl _
  edge := finCongr (by simp [listing])
  ends i := by simp [table, listing]

theorem listing_best {n m : ℕ} (G : Fin m → Pair (Fin n)) (κ : Kind) :
    κ.best (table n (listing G) (listing_lt G)) = κ.best G := (best_eq (listed G) κ).symm

/-- Adjacency in the serialized graph is adjacency in the graph of Theorem 3.9.
With `Red.output_class` this gives the graph class of the output. -/
theorem serialized_adj {r : ℕ} (K : ℕ) (arcs : List (Fin r × Fin r)) (loop : ∀ a ∈ arcs, a.1 ≠ a.2)
    (u v : Red.Vx K arcs) :
    let G := Numbered.output K arcs loop
    let H := table _ (listing G) (listing_lt G)
    let l := Numbered.label K arcs
    Red.Adj K arcs u v ↔ ∃ j, H j = (l u, l v) ∨ H j = (l v, l u) := by
  intro G H l
  rw [Numbered.adjacency K arcs loop]
  have e (i) : H ((listed G).edge i) = G i := (listed G).ends i
  constructor
  · rintro ⟨i, h⟩
    exact ⟨(listed G).edge i, by rwa [e]⟩
  · rintro ⟨j, h⟩
    obtain ⟨i, rfl⟩ := (listed G).edge.surjective j
    exact ⟨i, by rwa [e] at h⟩

/-! ## Feedback arc sets -/

/-- Arcs on r vertices without loops, with r at most one more than the number
of arcs. Every tournament with at least one vertex satisfies the bound, which
keeps the vertex count polynomial in the input length. -/
def Digraph (r : ℕ) (es : List (ℕ × ℕ)) : Prop :=
  (∀ e ∈ es, (e.1 < r ∧ e.2 < r) ∧ e.1 ≠ e.2) ∧ r ≤ es.length + 1

/-- The same arcs with typed ends. -/
def arcsOf (r : ℕ) (es : List (ℕ × ℕ)) (h : Digraph r es) : List (Fin r × Fin r) :=
  es.pmap (fun e (p : e.1 < r ∧ e.2 < r) => (⟨e.1, p.1⟩, ⟨e.2, p.2⟩)) fun e he => (h.1 e he).1

theorem arcs_loop {r : ℕ} {es : List (ℕ × ℕ)} (h : Digraph r es) : ∀ a ∈ arcsOf r es h, a.1 ≠ a.2 := by
  intro a ha
  obtain ⟨e, he, rfl⟩ := List.mem_pmap.mp ha
  exact fun q => (h.1 e he).2 (congrArg Fin.val q)

theorem arcs_length {r : ℕ} {es : List (ℕ × ℕ)} (h : Digraph r es) : (arcsOf r es h).length = es.length := by
  simp [arcsOf]

/-- Deleting at most k arcs leaves an acyclic digraph. -/
def fasLanguage (x : List Bool) : Prop :=
  ∃ r k es, ∃ h : Digraph r es, x = graphBits r k es ∧
    ∃ F : Finset (Fin (arcsOf r es h).length), F.card ≤ k ∧ Acyc (Red.keep (arcsOf r es h) F)

/-! ## The total map -/

def planarBits (r k : ℕ) (es : List (ℕ × ℕ)) (h : Digraph r es) : List Bool :=
  let a := Numbered.compile (arcsOf r es h) (arcs_loop h) k
  graphBits a.1 a.2.2.2 (listing a.2.2.1)

theorem planar_threshold {r : ℕ} (arcs : List (Fin r × Fin r)) (loop : ∀ a ∈ arcs, a.1 ≠ a.2) (k : ℕ) (κ : Kind) :
    let a := Numbered.compile arcs loop k
    Graph.Simple a.2.2.1 ∧ (a.2.2.2 ≤ κ.best a.2.2.1 ↔
      ∃ F : Finset (Fin arcs.length), F.card ≤ k ∧ Acyc (Red.keep arcs F)) := by
  intro a
  have e : a = Numbered.reduce arcs loop k := Numbered.compile_eq arcs loop k
  rw [e]
  obtain ⟨c, s, t, -⟩ := Numbered.decisions arcs loop k
  refine ⟨Numbered.simple _ arcs loop, ?_⟩
  cases κ
  · exact c
  · exact s
  · exact t

def decode (x : List Bool) : Option (ℕ × ℕ × List (ℕ × ℕ)) :=
  match readFields x with
  | r :: k :: rest => if graphBits r k (unflat rest) = x ∧ Digraph r (unflat rest) then some (r, k, unflat rest) else none
  | _ => none

theorem decode_iff (x : List Bool) (r k : ℕ) (es : List (ℕ × ℕ)) :
    decode x = some (r, k, es) ↔ graphBits r k es = x ∧ Digraph r es := by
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
    have e : readFields (graphBits r k es) = r :: k :: flat es := readFields_value _
    unfold decode
    rw [e]
    simp only [unflat_flat]
    rw [if_pos ⟨trivial, p⟩]

def translate (x : List Bool) : List Bool :=
  match decode x with
  | some (r, k, es) => if h : Digraph r es then planarBits r k es h else noBits
  | none => noBits

theorem translate_value {r k : ℕ} {es : List (ℕ × ℕ)} (h : Digraph r es) :
    translate (graphBits r k es) = planarBits r k es h := by
  rw [translate, (decode_iff _ r k es).mpr ⟨rfl, h⟩]
  exact dif_pos h

/-- On every bit list, the feedback arc set threshold holds exactly when the
crossing threshold of the output holds, in each of the three models. -/
theorem translate_correct (κ : Kind) (x : List Bool) : fasLanguage x ↔ crossLanguage κ (translate x) := by
  cases hd : decode x with
  | none =>
    refine iff_of_false ?_ (by rw [translate, hd]; exact StarOut.no_instance κ)
    rintro ⟨r, k, es, h, e, -⟩
    rw [(decode_iff x r k es).mpr ⟨e.symm, h⟩] at hd
    contradiction
  | some p =>
    obtain ⟨r, k, es⟩ := p
    obtain ⟨rfl, h⟩ := (decode_iff x r k es).mp hd
    rw [translate_value h]
    obtain ⟨g, t⟩ := planar_threshold (arcsOf r es h) (arcs_loop h) k κ
    constructor
    · rintro ⟨r', k', es', h', e, yes⟩
      obtain ⟨rfl, rfl, rfl⟩ := graphBits_injective e
      exact ⟨_, _, _, listing_plain g, rfl, (t.mpr yes).trans (listing_best _ κ).ge⟩
    · rintro ⟨N, K, es', h', e, le⟩
      obtain ⟨rfl, rfl, rfl⟩ := graphBits_injective e
      exact ⟨r, k, es, h, rfl, t.mp (le.trans (listing_best _ κ).le)⟩

end MRCN.PlanarOut
