import MRCN.ChainList
import MRCN.AllCubic

/-! # The cubic reduction with an explicit schedule

`Chain.reduction` holds for every state that satisfies the chain invariant.
This file runs the process from any listed source and numbers the result, so
that the whole construction of Theorem 1.3 is a list computation. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace MRCN.Split.Chain
open Finset Band
open scoped Classical

/-- Subdivide edge i, listing the edges in the given order. -/
def seedOn {V I : Type} [Fintype V] [Fintype I] (G : I → Pair V) (i : I) (o : List I) (c : ∀ i, i ∈ o)
    (l : o.length = Fintype.card I) : State where
  X := V ⊕ Bool
  E := I ⊕ Bool
  schedule := o.map Sum.inl ++ [.inr false, .inr true]
  covers := by rintro (i|(_|_)) <;> simp [c]
  length := by simp [l, Fintype.card_sum]
  edges := path G i
  p := L
  q := R

variable {V I : Type} [Fintype V] [Fintype I] (G : I → Pair V) (i : I) (o : List I) (c : ∀ i, i ∈ o)
  (l : o.length = Fintype.card I)

def buildOn : State := State.run (Fintype.card I - 1) (seedOn G i o c l)

theorem preprocessOn (g : Graph.Simple G) (cub : ∀ v, degree G v = 3) :
    let A := buildOn G i o c l
    let m := Fintype.card I
    A.valid ∧ linked A.edges ∧ m ≤ A.size ∧ A.size ≤ 4*m ∧
      A.val = mc G + (A.size - m) ∧ ∃ j < m, A.size = m + 2 + 3*j := by
  have f : (seedOn G i o c l).pending + 1 ≤ Fintype.card I := start_missing G i
  have r : (seedOn G i o c l).size = Fintype.card I + 2 := by simp [State.size, seedOn, Fintype.card_sum]
  have e : (seedOn G i o c l).val = mc G + 2 := path_mc G i
  obtain ⟨a,b,j,t,u,v⟩ := State.run_spec (seedOn G i o c l) (Fintype.card I - 1)
    (initial G g cub i) (by omega)
  dsimp only [buildOn]
  exact ⟨a,b,by omega,by omega,by omega,j,by omega,by omega⟩

/-- `Chain.reduction` for an explicit schedule. -/
theorem reductionOn (g : Graph.Simple G) (cub : ∀ v, degree G v = 3)
    {k u v : ℕ} (hk : 1 ≤ k) (hm : 40*k ≤ Fintype.card I)
    (gap : k*v + Fintype.card I ≤ k*u) :
    let A := buildOn G i o c l
    let m := Fintype.card I
    let B := threshold k m A.size v
    let J := A.target hk hm
    (Graph.Simple (J 1) ∧ linked (J 1) ∧ ∀ x, degree (J 1) x = 3) ∧
    (Graph.Simple (J 0) ∧ linked (J 0) ∧ degTwo (J 0) ∧ ∀ x, degree (J 0) x ≤ 3) ∧
    ∀ d, d ≤ 1 → Fintype.card (A.labels k m d) ≤ 24*k*m ∧
      ∀ M : Model (A.vertices k m),
      let x := opt M (J d)
      (u ≤ mc G → B + 6*m*m ≤ x) ∧ (mc G ≤ v → x ≤ B) ∧
      ∀ z : ℝ, ratio k * x ≤ z → z ≤ x →
       (u ≤ mc G → (B:ℝ) < z) ∧ (mc G ≤ v → z ≤ B) := by
  obtain ⟨a,b,_,hf,shift,_⟩ := preprocessOn G i o c l g cub
  let A := buildOn G i o c l
  obtain ⟨r,s,t,w,z⟩ := structure_both A.edges (params hk hm).1 A.p A.q a.simple b a.ends
  refine ⟨r,⟨s,t,z,?_⟩,fun d hd => ⟨A.edge_bound hk hm hf d hd,
    A.target_spec hk hm hf gap shift d hd⟩⟩
  intro x
  have h := w x
  exact le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) h.le)

namespace Lists

/-- Subdivide the first edge of a numbered list. -/
def start (n : ℕ) (es : List Edge) : Net where
  n := n+2
  es := es.set 0 ((es.getD 0 (0, 0)).1, n) ++ [(n, n+1), (n+1, (es.getD 0 (0, 0)).2)]
  p := n
  q := n+1

/-- The connected cubic core of a numbered edge list. -/
def core (n : ℕ) (es : List Edge) : Net := (start n es).run (es.length - 1)

def start_tracks (f : V → ℕ) (inj : Function.Injective f) (lt : ∀ v, f v < Fintype.card V)
    (nd : o.Nodup) (z : o[0]? = some i) :
    Tracks (seedOn G i o c l) (start (Fintype.card V) (o.map fun j => pair f (G j))) where
  f := Sum.elim f fun b => if b then Fintype.card V + 1 else Fintype.card V
  inj := by
    rintro (x|(_|_)) (y|(_|_)) h <;> simp at h ⊢
    · exact congrArg Sum.inl (inj h)
    · have := lt x; omega
    · have := lt x; omega
    · have := lt y; omega
    · have := lt y; omega
  lt := by
    rintro (x|(_|_)) <;> simp [start]
    have := lt x; omega
  card := by simp [seedOn, start, Fintype.card_sum]
  nodup := by simp [seedOn, List.nodup_append, List.nodup_map_iff_inj_on, nd]
  edges := by
    obtain ⟨h0, z⟩ := List.getElem?_eq_some_iff.mp z
    have g : (o.map fun j => pair f (G j)).getD 0 (0, 0) = pair f (G i) := by
      simp [List.getD_eq_getElem?_getD, h0, z]
    simp only [start, g, seedOn, List.map_append, List.map_map, List.map_cons, List.map_nil]
    congr 1
    · apply List.ext_getElem
      · simp
      · intro j h1 h2
        rw [List.getElem_set]
        by_cases e : 0 = j
        · subst e; simp [pair, path, z, L]
        · have hj : j < o.length := by simpa using h2
          have ne : o[j] ≠ i := fun h => e ((nd.getElem_inj_iff).mp (z.trans h.symm))
          simp [e, ne, pair, path, lift]
  p := by simp [seedOn, start, L]
  q := by simp [seedOn, start, R]

/-! ## Disjoint copies -/

def copied (K n : ℕ) (es : List Edge) : List Edge :=
  (List.range K).flatMap fun c => es.map fun e => (c*n+e.1, c*n+e.2)

def order (K : ℕ) (o : List I) : List (Fin K × I) :=
  (List.finRange K).flatMap fun c => o.map fun j => (c, j)

omit [Fintype V] [Fintype I] in
theorem copied_eq (K : ℕ) (f : V → ℕ) (n : ℕ) :
    copied K n (o.map fun j => pair f (G j)) =
      (order K o).map fun a => pair (fun x : Fin K × V => x.1.val*n + f x.2) (copies G K a) := by
  unfold copied order
  rw [← List.map_coe_finRange, List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun c _ => ?_
  simp [pair, copies, Function.comp_def]

/-! ## The output list -/

/-- Edges of the band on two fans of s vertices, starting at vertex n. -/
def band (n s : ℕ) : List Edge :=
  (List.range s).flatMap fun t => ((List.range 3).filter fun j => t + j ≠ 0).map fun j =>
    (n+t, n+s+(t+j) % s)

/-- All output edges. The last list has one or two connecting edges. -/
def finish (N : Net) (s d : ℕ) : List Edge :=
  N.es ++ band N.n s ++ ((N.p, N.n) :: List.replicate d (N.q, N.n+s))

variable {A : State} {N : Net} (T : Tracks A N)

def nodeNum (s : ℕ) : Nodes A.X s s → ℕ :=
  Sum.elim T.f (Sum.elim (fun j => N.n + j.val) fun j => N.n + s + j.val)

theorem nodeNum_inj (s : ℕ) : Function.Injective (nodeNum T s) := by
  rintro (x|x|x) (y|y|y) h <;> simp only [nodeNum, Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg _ (T.inj h)
  · have := T.lt x; omega
  · have := T.lt x; omega
  · have := T.lt y; omega
  · exact congrArg _ (congrArg _ (Fin.ext (by omega)))
  · have := x.isLt; omega
  · have := T.lt y; omega
  · have := y.isLt; omega
  · exact congrArg _ (congrArg _ (Fin.ext (by omega)))

theorem nodeNum_lt (s : ℕ) (x : Nodes A.X s s) : nodeNum T s x < N.n + 2*s := by
  rcases x with x|x|x <;> simp only [nodeNum, Sum.elim_inl, Sum.elim_inr]
  · have := T.lt x; omega
  · have := x.isLt; omega
  · have := x.isLt; omega

/-- The labels of the output, in list order. -/
def bandOrder (s : ℕ) : List (Edges s) :=
  (List.finRange s).flatMap fun t => (List.finRange 3).filterMap fun j =>
    if h : t.val + j.val ≠ 0 then some ⟨(t, j), h⟩ else none

theorem bandOrder_mem (s : ℕ) (e : Edges s) : e ∈ bandOrder s := by
  obtain ⟨⟨t, j⟩, h⟩ := e
  exact List.mem_flatMap.mpr ⟨t, List.mem_finRange _, List.mem_filterMap.mpr ⟨j, List.mem_finRange _, by simp only [dif_pos h]⟩⟩

theorem band_eq (s : ℕ) :
    band N.n s = (bandOrder s).map fun e => pair (nodeNum T s) (strip e) := by
  unfold band bandOrder
  rw [← List.map_coe_finRange s, List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun t _ => ?_
  rw [show List.range 3 = [0, 1, 2] from rfl, show List.finRange 3 = [0, 1, 2] from rfl]
  by_cases h : t.val = 0
  · simp [h, pair, strip, fan, joiner, nodeNum, top, bot, raw, Band.step]
  · simp [h, pair, strip, fan, joiner, nodeNum, top, bot, raw, Band.step]

def labelOrder (s d : ℕ) : List ((A.E ⊕ Edges s) ⊕ Option (Fin d)) :=
  (A.schedule.map (.inl ∘ .inl) ++ (bandOrder s).map (.inl ∘ .inr)) ++
    (.inr none :: (List.finRange d).map (.inr ∘ some))

theorem finish_eq {s : ℕ} (hs : 3 ≤ s) (d : ℕ) :
    finish N s d = (labelOrder s d).map fun e =>
      pair (nodeNum T s) (graph hs A.edges A.p A.q d e) := by
  unfold finish labelOrder
  rw [band_eq T s, T.edges]
  simp only [List.map_append, List.map_map, List.map_cons]
  congr 1
  congr 1
  · simp [pair, graph, output, bridge, nodeNum, left, zeroIndex, T.p]
  · apply List.ext_getElem
    · simp
    · intro j h1 h2
      simp [pair, graph, output, bridge, nodeNum, right, zeroIndex, T.q]
end Lists
end MRCN.Split.Chain
