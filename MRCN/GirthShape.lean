import MRCN.GirthGraph
import MRCN.PlanarClass

/-! # Connected, 2-degenerate, girth at least 4h+2 (Theorem 1.2)

`Loop A k p` says that p 0, …, p (k-1) is a cycle with k vertices, k ≥ 3.
`HighGirth a b g` is the graph class: simple, connected and 2-degenerate, and
every cycle has length k ≥ g with N^a ≤ k^b, where N is the number of vertices. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Girth
open Finset Split Planar
open scoped Classical

/-- A cycle of length k in the graph with adjacency A. -/
def Loop {X : Type} (A : X → X → Prop) (k : ℕ) (p : ℕ → X) : Prop :=
  3 ≤ k ∧ (∀ i < k, ∀ j < k, p i = p j → i = j) ∧ ∀ i < k, A (p i) (p ((i+1) % k))

structure HighGirth (a b g : ℕ) {X E : Type} [Fintype X] [Fintype E] (G : E → Pair X) : Prop where
  simple : Graph.Simple G
  connected : linked G
  degenerate : degTwo G
  girth : ∀ k p, Loop (joined G) k p → g ≤ k ∧ Fintype.card X ^ a ≤ k ^ b

/-- The edges of a cycle: each end of each of them lies on another one. -/
theorem loop_edges {X E : Type} {G : E → Pair X} {k : ℕ} {p : ℕ → X} (c : Loop (joined G) k p) :
    ∃ S : Finset E, S.card ≤ k ∧ S.Nonempty ∧ ∀ e ∈ S, ∀ x, touches x (G e) → ∃ e' ∈ S, e' ≠ e ∧ touches x (G e') := by
  obtain ⟨hk, inj, adj⟩ := c
  have pos : 0 < k := by omega
  haveI : Nonempty E := ⟨(adj 0 pos).choose⟩
  choose! e he using adj
  refine ⟨(range k).image e, card_image_le.trans (by simp), ⟨e 0, mem_image_of_mem _ (mem_range.mpr pos)⟩, ?_⟩
  have ends (i) (hi : i < k) (x) : touches x (G (e i)) ↔ x = p i ∨ x = p ((i+1) % k) := by
    rcases he i hi with h | h <;> simp only [touches, h, eq_comm (b := x)] <;> tauto
  intro d hd x hx
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
  rw [mem_range] at hi
  -- x is the vertex p j, on the edges j and j-1
  have at_ : ∃ j < k, x = p j := by
    rcases (ends i hi x).mp hx with h | h
    · exact ⟨i, hi, h⟩
    · exact ⟨_, Nat.mod_lt _ pos, h⟩
  obtain ⟨j, hj, rfl⟩ := at_
  let l := (j + (k-1)) % k
  have hl : l < k := Nat.mod_lt _ pos
  have lj : (l+1) % k = j := by
    show ((j + (k-1)) % k + 1) % k = j
    rw [Nat.mod_add_mod, show j + (k-1) + 1 = j + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  have ne : l ≠ j := by
    intro h
    rw [h] at lj
    rcases Nat.lt_or_ge (j+1) k with a | a
    · rw [Nat.mod_eq_of_lt a] at lj; omega
    · rw [show j+1 = k by omega, Nat.mod_self] at lj; omega
  have ne2 : (j+1) % k ≠ l := by
    intro h
    have : ((j+1) % k + 1) % k = j := by rw [h]; exact lj
    rw [Nat.mod_add_mod] at this
    rcases Nat.lt_or_ge (j+2) k with a | a
    · rw [Nat.mod_eq_of_lt a] at this; omega
    · rw [show j+1+1 = k + (j+2-k) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at this; omega
  have t1 : touches (p j) (G (e j)) := (ends j hj _).mpr (.inl rfl)
  have t2 : touches (p j) (G (e l)) := (ends l hl _).mpr (.inr (by rw [lj]))
  have diff : e l ≠ e j := by
    intro h
    have : touches (p l) (G (e j)) := by rw [← h]; exact (ends l hl _).mpr (.inl rfl)
    rcases (ends j hj _).mp this with q | q
    · exact ne (inj _ hl _ hj q)
    · exact ne2 (inj _ hl _ (Nat.mod_lt _ pos) q).symm
  by_cases h : e i = e j
  · exact ⟨e l, mem_image_of_mem _ (mem_range.mpr hl), by rw [h]; exact diff, t2⟩
  · exact ⟨e j, mem_image_of_mem _ (mem_range.mpr hj), fun q => h q.symm, t1⟩

variable {I V : Type} {t h W : ℕ} (S : V → I → Bool)

theorem start_ne (f : Path I V t) : start S f ≠ finish f := by
  obtain ⟨i, ⟨s, c⟩ | _ | ⟨v, _ | _⟩⟩ := f <;> simp [start, finish, src, dst]

theorem spot_eq_mid {f f' : Path I V t} {k : ℕ} {k' : Fin (2*h)} :
    spot S h W f k = .inr (.inl (f', k')) ↔ f = f' ∧ k = k'+1 := by
  constructor
  · intro e
    unfold spot at e
    split at e
    · cases e
    · split at e
      · simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at e
        refine ⟨e.1, ?_⟩
        have := congrArg Fin.val e.2
        dsimp only at this; omega
      · cases e
  · rintro ⟨rfl, rfl⟩; exact spot_mid S f k'

theorem spot_ne_leaf {f : Path I V t} {k : ℕ} {o : I × Fin W} : spot S h W f k ≠ .inr (.inr o) := by
  unfold spot
  split
  · simp
  · split <;> simp

/-- Only the first and last vertex of a path are not interior. -/
theorem spot_base {f : Path I V t} {k : ℕ} {b : Base I V} (e : spot S h W f k = .inl b) :
    (k = 0 ∧ b = start S f) ∨ (2*h+1 ≤ k ∧ b = finish f) := by
  unfold spot at e
  split at e
  · exact .inl ⟨‹_›, (Sum.inl_injective e).symm⟩
  · split at e
    · cases e
    · exact .inr ⟨by omega, (Sum.inl_injective e).symm⟩

theorem graph_simple (hh : 1 ≤ h) : Graph.Simple (graph (h := h) (W := W) (t := t) S) := by
  have mid (f : Path I V t) (k : ℕ) (a : 1 ≤ k) (b : k ≤ 2*h) : spot S h W f k = .inr (.inl (f, ⟨k-1, by omega⟩)) :=
    (spot_eq_mid S).mpr ⟨rfl, by dsimp only; omega⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro (⟨i, o⟩ | ⟨f, k⟩) e
    · simp [graph] at e
    · simp only [graph] at e
      have := k.isLt
      rcases Nat.eq_zero_or_pos k.val with z | pos
      · rw [mid f (k+1) (by omega) (by omega), spot_eq_mid] at e
        dsimp only at e; omega
      · rw [mid f k pos (by omega)] at e
        have := ((spot_eq_mid S).mp e.symm).2
        dsimp only at this; omega
  · rintro (⟨i, o⟩ | ⟨f, k⟩) (⟨j, u⟩ | ⟨f', k'⟩) e <;> simp only [graph, Prod.mk.injEq] at e
    · simpa using e.2
    · exact absurd e.2.symm (spot_ne_leaf S)
    · exact absurd e.2 (spot_ne_leaf S)
    · have := k.isLt
      rcases Nat.eq_zero_or_pos k.val with z | pos
      · rw [mid f (k+1) (by omega) (by omega)] at e
        obtain ⟨rfl, q⟩ := (spot_eq_mid S).mp e.2.symm
        rw [show k = k' from Fin.ext (by dsimp only at q; omega)]
      · rw [mid f k pos (by omega)] at e
        obtain ⟨rfl, q⟩ := (spot_eq_mid S).mp e.1.symm
        rw [show k = k' from Fin.ext (by dsimp only at q; omega)]
  · rintro (⟨i, o⟩ | ⟨f, k⟩) (⟨j, u⟩ | ⟨f', k'⟩) e <;> simp only [graph, Prod.swap_prod_mk, Prod.mk.injEq] at e
    · simp at e
    · exact spot_ne_leaf S e.2.symm
    · exact spot_ne_leaf S e.1
    · have := k.isLt
      have := k'.isLt
      rcases Nat.eq_zero_or_pos k.val with z | pos
      · rw [mid f (k+1) (by omega) (by omega)] at e
        obtain ⟨rfl, q⟩ := (spot_eq_mid S).mp e.2.symm
        have q' := e.1
        rw [mid f' (k'+1) (by omega) (by dsimp only at q; omega), spot_eq_mid] at q'
        dsimp only at q q'; omega
      · rw [mid f k pos (by omega)] at e
        obtain ⟨rfl, q⟩ := (spot_eq_mid S).mp e.1.symm
        have q' := e.2
        rcases Nat.eq_zero_or_pos k'.val with z' | pos'
        · rw [mid f' (k+1) (by omega) (by dsimp only at q; omega)] at q'
          have := ((spot_eq_mid S).mp q'.symm).2
          dsimp only at q this; omega
        · rw [mid f' k' pos' (by omega), spot_eq_mid] at q'
          dsimp only at q q'; omega

/-- Edges at an interior vertex. -/
theorem touches_mid {f : Path I V t} {k : Fin (2*h)} {e : Line I V t h W} :
    touches (.inr (.inl (f, k))) (graph S e) → e = .inr (f, k.castSucc) ∨ e = .inr (f, k.succ) := by
  rcases e with ⟨i, o⟩ | ⟨f', k'⟩
  · simp [touches, graph]
  · simp only [touches, graph, spot_eq_mid]
    rintro (⟨rfl, q⟩ | ⟨rfl, q⟩)
    · right; congr 2; exact Fin.ext (by simpa using q)
    · left; congr 2; exact Fin.ext (by simp; omega)

theorem touches_leaf {o : I × Fin W} {e : Line I V t h W} : touches (.inr (.inr o)) (graph S e) → e = .inl o := by
  rcases e with ⟨i, u⟩ | ⟨f, k⟩
  · simp [touches, graph]
  · rintro (q | q)
    · exact absurd q (spot_ne_leaf S (f := f) (k := k))
    · exact absurd q (spot_ne_leaf S (f := f) (k := k+1))

theorem touches_base {b : Base I V} {f : Path I V t} {k : Fin (2*h+1)}
    (q : touches (.inl b) (graph (h := h) (W := W) S (.inr (f, k)))) : (k.val = 0 ∧ b = start S f) ∨ (k.val = 2*h ∧ b = finish f) := by
  have := k.isLt
  rcases q with q | q
  · rcases spot_base S (f := f) (k := k) q with u | u
    · exact .inl u
    · omega
  · rcases spot_base S (f := f) (k := k+1) q with u | u
    · omega
    · exact .inr ⟨by omega, u.2⟩

/-- Every cycle has at least 2L = 4h+2 edges. -/
theorem graph_girth {k : ℕ} {p : ℕ → Node I V t h W} (c : Loop (joined (graph S)) k p) : 4*h+2 ≤ k := by
  obtain ⟨T, le, ⟨e, he⟩, all⟩ := loop_edges c
  have no (o : I × Fin W) : (.inl o : Line I V t h W) ∉ T := by
    intro m
    obtain ⟨e', -, ne, u⟩ := all _ m (.inr (.inr o)) (.inr rfl)
    exact ne (touches_leaf S u)
  have up (f : Path I V t) (j : Fin (2*h)) : (.inr (f, j.castSucc) : Line I V t h W) ∈ T ↔ .inr (f, j.succ) ∈ T := by
    constructor <;> intro m
    · obtain ⟨e', a, ne, u⟩ := all _ m (.inr (.inl (f, j))) (.inr (spot_mid S f j))
      rcases touches_mid S u with rfl | rfl
      · exact absurd rfl ne
      · exact a
    · obtain ⟨e', a, ne, u⟩ := all _ m (.inr (.inl (f, j))) (.inl (by
        exact (spot_eq_mid S (k := (j.succ : Fin (2*h+1)).val)).mpr ⟨rfl, by simp⟩))
      rcases touches_mid S u with rfl | rfl
      · exact a
      · exact absurd rfl ne
  have zero (f : Path I V t) (j : Fin (2*h+1)) : (.inr (f, j) : Line I V t h W) ∈ T ↔ .inr (f, 0) ∈ T := by
    induction j using Fin.induction with
    | zero => exact Iff.rfl
    | succ j ih => rw [← up, ih]
  have get {e} (m : e ∈ T) : ∃ f, e = .inr f := by
    rcases e with o | f
    · exact absurd m (no o)
    · exact ⟨f, rfl⟩
  obtain ⟨⟨f, j⟩, rfl⟩ := get he
  have f0 := (zero f j).mp he
  obtain ⟨e', a, ne, u⟩ := all _ f0 (.inl (start S f)) (.inl (spot_zero S f))
  obtain ⟨⟨f', j'⟩, rfl⟩ := get a
  have diff : f ≠ f' := by
    rintro rfl
    rcases touches_base S u with q | q
    · exact ne (by congr 2; exact Fin.ext q.1)
    · exact start_ne S f q.2
  have sub : ((({f, f'} : Finset (Path I V t)) ×ˢ (univ : Finset (Fin (2*h+1)))).map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (Line I V t h W)) ⊆ T := by
    intro x hx
    obtain ⟨⟨y, i⟩, hy, rfl⟩ := mem_map.mp hx
    rw [mem_product, mem_insert, mem_singleton] at hy
    rcases hy.1 with rfl | rfl
    · exact (zero _ i).mpr f0
    · exact (zero _ i).mpr ((zero _ j').mp a)
  have c := (card_le_card sub).trans le
  rw [card_map, card_product, card_pair diff, card_univ, Fintype.card_fin] at c
  omega

theorem few {X E : Type} [Fintype E] {G : E → Pair X} {P : X → Prop} {v : X} (F : Finset E) (c : F.card ≤ 2)
    (h : ∀ e, inside P v (G e) → e ∈ F) : ∑ e, tick (inside P v (G e)) ≤ 2 := by
  refine le_trans ?_ c
  rw [card_eq_sum_ones, ← sum_subset (subset_univ F) fun e _ n => Split.no fun q => n (h e q)]
  exact sum_le_sum fun e _ => by unfold tick; split <;> simp

theorem graph_degenerate [Fintype I] [Fintype V] (hh : 1 ≤ h) : degTwo (graph (h := h) (W := W) (t := t) S) := by
  intro P ⟨x, px⟩
  by_cases leaf : ∃ o, P (.inr (.inr o))
  · obtain ⟨o, po⟩ := leaf
    exact ⟨_, po, few {.inl o} (by simp) fun e q => by simp [touches_leaf S q.1]⟩
  by_cases mid : ∃ m, P (.inr (.inl m))
  · obtain ⟨⟨f, k⟩, pm⟩ := mid
    refine ⟨_, pm, few {.inr (f, k.castSucc), .inr (f, k.succ)} (card_le_two) fun e q => ?_⟩
    rcases touches_mid S q.1 with rfl | rfl <;> simp
  · refine ⟨x, px, few ∅ (by simp) fun e q => ?_⟩
    exfalso
    rcases e with o | ⟨f, k⟩
    · exact leaf ⟨o, q.2.2⟩
    · have := k.isLt
      rcases Nat.eq_zero_or_pos k.val with z | pos
      · refine mid ⟨(f, ⟨k, by omega⟩), ?_⟩
        have e := q.2.2
        rwa [show (graph S (.inr (f, k)) : _ × Node I V t h W).2 = _ from spot_mid S f ⟨k, by omega⟩] at e
      · refine mid ⟨(f, ⟨k-1, by omega⟩), ?_⟩
        have e := q.2.1
        rwa [show (graph S (.inr (f, k)) : Node I V t h W × _).1 = _ from
          (spot_eq_mid (k' := ⟨k-1, by omega⟩) S).mpr ⟨rfl, by dsimp only; omega⟩] at e

theorem graph_connected (v : V) (ht : 0 < t) (one : IsEmpty I → Subsingleton V) : linked (graph (h := h) (W := W) (t := t) S) := by
  intro P closed
  have path (f : Path I V t) (k : ℕ) (hk : k ≤ 2*h+1) : P (.inl (start S f)) ↔ P (spot S h W f k) := by
    induction k with
    | zero => exact Iff.rfl
    | succ k ih => exact (ih (by omega)).trans (closed (.inr (f, ⟨k, by omega⟩)))
  have whole (f : Path I V t) : P (.inl (start S f)) ↔ P (.inl (finish f)) := by rw [← spot_last S f]; exact path f _ le_rfl
  have wit (i : I) (u : V) : P (.inl (.inr (i, none))) ↔ P (.inl (.inl u)) := whole (i, .inr (.inr (u, false)))
  have prt (i : I) (s : Bool) : P (.inl (.inr (i, some s))) ↔ P (.inl (.inr (i, none))) := whole (i, .inl (s, ⟨0, ht⟩))
  have base (b : Base I V) : P (.inl b) ↔ P (.inl (.inl v)) := by
    rcases b with u | ⟨i, _ | s⟩
    · by_cases e : Nonempty I
      · obtain ⟨i⟩ := e; exact (wit i u).symm.trans (wit i v)
      · have := one (not_nonempty_iff.mp e)
        rw [Subsingleton.elim u v]
    · exact wit i v
    · exact (prt i s).trans (wit i v)
  have all (x : Node I V t h W) : P x ↔ P (.inl (.inl v)) := by
    rcases x with b | ⟨f, k⟩ | ⟨i, o⟩
    · exact base b
    · rw [← spot_mid S f k, ← path f _ (by omega)]; exact base _
    · exact (closed (.inl (i, o))).symm.trans (base _)
  exact fun x y => (all x).trans (all y).symm
end MRCN.Girth
