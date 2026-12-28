import MRCN.GirthShape

/-! # Two iterations that recognize the class of Theorem 1.2

A graph has a cycle shorter than T exactly when the two ends of some edge are
joined by a walk of at most T-2 steps that avoids this edge. A graph is
2-degenerate exactly when nothing survives repeated deletion of all vertices
of degree at most two. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Girth
open Finset Split Planar
open scoped Classical

variable {X E : Type}

/-! ## Short walks -/

/-- Vertices within t steps of u. -/
def reach (A : X → X → Prop) (u : X) : ℕ → X → Prop
  | 0, x => x = u
  | t+1, x => reach A u t x ∨ ∃ y, reach A u t y ∧ A y x

theorem reach_mono {A : X → X → Prop} {u x : X} {s t : ℕ} (h : reach A u s x) (le : s ≤ t) : reach A u t x := by
  induction t, le using Nat.le_induction with
  | base => exact h
  | succ t _ ih => exact .inl ih

theorem reach_path {A : X → X → Prop} {u : X} {t : ℕ} {x : X} (h : reach A u t x) :
    ∃ s ≤ t, ∃ p : ℕ → X, p 0 = u ∧ p s = x ∧ ∀ i < s, A (p i) (p (i+1)) := by
  induction t generalizing x with
  | zero => exact ⟨0, le_rfl, fun _ => u, rfl, h.symm, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ t ih =>
    rcases h with h | ⟨y, h, a⟩
    · obtain ⟨s, le, p⟩ := ih h
      exact ⟨s, by omega, p⟩
    · obtain ⟨s, le, p, p0, ps, st⟩ := ih h
      refine ⟨s+1, by omega, fun i => if i ≤ s then p i else x, by simp [p0], by simp, fun i hi => ?_⟩
      rcases Nat.lt_or_ge i s with l | l
      · simpa [l.le, Nat.succ_le_of_lt l] using st i l
      · obtain rfl : i = s := by omega
        simpa [ps] using a

theorem path_reach {A : X → X → Prop} {s : ℕ} (p : ℕ → X) (st : ∀ i < s, A (p i) (p (i+1))) : reach A (p 0) s (p s) := by
  induction s with
  | zero => rfl
  | succ s ih => exact .inr ⟨p s, ih fun i hi => st i (by omega), st s (by omega)⟩

/-- A shortest walk has no repeated vertex. -/
theorem short_path {A : X → X → Prop} {u x : X} {t : ℕ} (h : reach A u t x) :
    ∃ s ≤ t, ∃ p : ℕ → X, p 0 = u ∧ p s = x ∧ (∀ i < s, A (p i) (p (i+1))) ∧ ∀ i ≤ s, ∀ j ≤ s, p i = p j → i = j := by
  have ex : ∃ s, ∃ p : ℕ → X, p 0 = u ∧ p s = x ∧ ∀ i < s, A (p i) (p (i+1)) := by
    obtain ⟨s, _, p⟩ := reach_path h; exact ⟨s, p⟩
  obtain ⟨s, le, p'⟩ := reach_path h
  obtain ⟨p, p0, ps, st⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex, (Nat.find_min' ex p' |>.trans le), p, p0, ps, st, ?_⟩
  have key : ∀ i j, i < j → j ≤ Nat.find ex → p i ≠ p j := by
    intro i j ij hj e
    refine Nat.find_min ex (m := Nat.find ex - (j-i)) (by omega) ⟨fun m => if m ≤ i then p m else p (m+(j-i)), by simp [p0], ?_, fun m hm => ?_⟩
    · dsimp only
      split
      · rw [show Nat.find ex - (j-i) = i by omega, e, show j = Nat.find ex by omega, ps]
      · rw [show Nat.find ex - (j-i) + (j-i) = Nat.find ex by omega, ps]
    · dsimp only
      rcases lt_trichotomy m i with l | l | l
      · rw [if_pos l.le, if_pos (by omega)]; exact st m (by omega)
      · subst l
        rw [if_pos le_rfl, if_neg (by omega), e, show m+1+(j-m) = j+1 by omega]; exact st j (by omega)
      · rw [if_neg (by omega), if_neg (by omega), show m+1+(j-i) = m+(j-i)+1 by omega]; exact st _ (by omega)
  intro i hi j hj e
  rcases lt_trichotomy i j with l | l | l
  · exact absurd e (key i j l hj)
  · exact l
  · exact absurd e.symm (key j i l hi)

/-- Adjacent by an edge other than e. -/
def off (G : E → Pair X) (e : E) (x y : X) : Prop := ∃ f, f ≠ e ∧ (G f = (x, y) ∨ G f = (y, x))

theorem off_symm {G : E → Pair X} {e : E} {x y : X} (h : off G e x y) : off G e y x := by
  obtain ⟨f, n, a⟩ := h; exact ⟨f, n, a.symm⟩

theorem loops_iff {G : E → Pair X} (sg : Graph.Simple G) (T : ℕ) :
    (∀ k p, Loop (joined G) k p → T ≤ k) ↔ ∀ e, ¬reach (off G e) (G e).1 (T-2) (G e).2 := by
  constructor
  · intro all e h
    obtain ⟨s, le, p, p0, ps, st, inj⟩ := short_path h
    have s2 : 2 ≤ s := by
      by_contra c
      obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
      · exact sg.1 e (p0.symm.trans ps)
      · obtain ⟨f, ne, a⟩ := st 0 (by omega)
        rw [p0, ps] at a
        rcases a with a | a
        · exact ne (sg.2.1 a)
        · exact sg.2.2 f e a
    have := all (s+1) p ⟨by omega, fun i hi j hj => inj i (by omega) j (by omega), fun i hi => ?_⟩
    · omega
    · rcases Nat.lt_or_ge i s with l | l
      · rw [Nat.mod_eq_of_lt (by omega)]
        obtain ⟨f, -, a⟩ := st i l; exact ⟨f, a⟩
      · obtain rfl : i = s := by omega
        rw [Nat.mod_self, p0, ps]; exact ⟨e, .inr rfl⟩
  · intro none k p ⟨k3, inj, adj⟩
    by_contra lt
    obtain ⟨e, he⟩ := adj (k-1) (by omega)
    rw [show k-1+1 = k by omega, Nat.mod_self] at he
    have st (i) (hi : i < k-1) : off G e (p i) (p (i+1)) := by
      obtain ⟨f, hf⟩ := adj i (by omega)
      rw [Nat.mod_eq_of_lt (by omega)] at hf
      refine ⟨f, ?_, hf⟩
      rintro rfl
      have bad : (p i = p 0 ∧ p (i+1) = p (k-1)) ∨ (p i = p (k-1) ∧ p (i+1) = p 0) := by
        rcases hf with a | a <;> rcases he with b | b <;> have c := a.symm.trans b <;> simp only [Prod.mk.injEq] at c <;> tauto
      rcases bad with ⟨a, b⟩ | ⟨a, b⟩
      · have := inj _ (by omega) _ (by omega) a; have := inj _ (by omega) _ (by omega) b; omega
      · have := inj _ (by omega) _ (by omega) a; omega
    refine none e ?_
    rcases he with he | he
    · have r := path_reach (A := off G e) (s := k-1) (fun i => p (k-1-i)) fun i hi => by
        have := off_symm (st (k-1-(i+1)) (by omega))
        rwa [show k-1-(i+1)+1 = k-1-i by omega] at this
      rw [he]
      simp only [Nat.sub_zero, Nat.sub_self] at r
      exact reach_mono r (by omega)
    · rw [he]; exact reach_mono (path_reach p st) (by omega)

/-! ## Vertices that lie on an edge -/

theorem touched_card [Fintype E] (G : E → Pair X) (S : Finset X) (h : ∀ x ∈ S, ∃ e, touches x (G e)) : S.card ≤ 2*Fintype.card E := by
  have : S ⊆ (univ : Finset (E × Bool)).image fun q => if q.2 then (G q.1).1 else (G q.1).2 := by
    intro x hx
    obtain ⟨e, a | a⟩ := h x hx
    · exact mem_image.mpr ⟨(e, true), mem_univ _, by simp [a]⟩
    · exact mem_image.mpr ⟨(e, false), mem_univ _, by simp [a]⟩
  refine (card_le_card this).trans (card_image_le.trans ?_)
  rw [card_univ, Fintype.card_prod, Fintype.card_bool, Nat.mul_comm]

theorem loop_length [Fintype E] {G : E → Pair X} {k : ℕ} {p : ℕ → X} (c : Loop (joined G) k p) : k ≤ 2*Fintype.card E := by
  have := touched_card G ((range k).image p) fun x hx => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨e, a | a⟩ := c.2.2 i (mem_range.mp hi)
    · exact ⟨e, .inl (by rw [a])⟩
    · exact ⟨e, .inr (by rw [a])⟩
  rwa [card_image_of_injOn, card_range] at this
  intro i hi j hj e
  exact c.2.1 i (by simpa using hi) j (by simpa using hj) e

/-- The cycle lengths that the class forbids are those below a cut. -/
def cut (a b g N L : ℕ) : ℕ := ∑ k ∈ range L, if k < g ∨ k^b < N^a then 1 else 0

theorem cut_le {a b g N L k : ℕ} (hk : k < L) : cut a b g N L ≤ k ↔ g ≤ k ∧ N^a ≤ k^b := by
  have down {i j : ℕ} (le : i ≤ j) (h : j < g ∨ j^b < N^a) : i < g ∨ i^b < N^a :=
    h.imp le.trans_lt (Nat.pow_le_pow_left le b).trans_lt
  have e : cut a b g N L = ((range L).filter fun k => k < g ∨ k^b < N^a).card := by rw [cut, card_filter]
  rw [e]
  constructor
  · intro h
    by_contra c
    have bad : k < g ∨ k^b < N^a := by omega
    have : range (k+1) ⊆ (range L).filter fun k => k < g ∨ k^b < N^a := fun i hi => by
      rw [mem_range] at hi
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), down (by omega) bad⟩
    have := card_le_card this
    rw [card_range] at this; omega
  · intro h
    have : (range L).filter (fun k => k < g ∨ k^b < N^a) ⊆ range k := fun i hi => by
      obtain ⟨-, bad⟩ := mem_filter.mp hi
      rw [mem_range]
      by_contra c
      have := down (Nat.le_of_not_lt c) bad
      omega
    simpa using card_le_card this

/-! ## Peeling -/

/-- What is left after t rounds. Each round deletes the vertices of degree at most two. -/
def alive [Fintype E] (G : E → Pair X) : ℕ → X → Prop
  | 0, _ => True
  | t+1, x => alive G t x ∧ 3 ≤ ∑ i, tick (inside (alive G t) x (G i))

theorem alive_touch [Fintype E] {G : E → Pair X} {t : ℕ} {x : X} (h : alive G (t+1) x) : ∃ e, touches x (G e) := by
  by_contra c
  push_neg at c
  have := h.2
  rw [sum_eq_zero fun i _ => no fun q => c i q.1] at this
  omega

theorem alive_card [Fintype X] [Fintype E] {G : E → Pair X} (d : degTwo G) (t : ℕ) :
    ({x | alive G (t+1) x} : Finset X).card ≤ 2*Fintype.card E - t := by
  induction t with
  | zero => exact touched_card G _ fun x hx => alive_touch (by simpa using hx)
  | succ t ih =>
    rcases Finset.eq_empty_or_nonempty ({x | alive G (t+1) x} : Finset X) with e | ⟨x, hx⟩
    · have : ({x | alive G (t+1+1) x} : Finset X) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem] at e ⊢
        intro x hx
        exact e x (by simpa using (show alive G (t+1+1) x by simpa using hx).1)
      rw [this]; simp
    · obtain ⟨v, av, low⟩ := d (alive G (t+1)) ⟨x, by simpa using hx⟩
      have : ({x | alive G (t+1+1) x} : Finset X) ⊂ ({x | alive G (t+1) x} : Finset X) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun y hy => by simpa using (show alive G (t+1+1) y by simpa using hy).1, fun q => ?_⟩
        have : v ∈ ({x | alive G (t+1+1) x} : Finset X) := by rw [q]; simpa using av
        have := (show alive G (t+1+1) v by simpa using this).2
        omega
      have := card_lt_card this
      omega

theorem degTwo_iff [Fintype X] [Fintype E] (G : E → Pair X) {n : ℕ} (hn : 2*Fintype.card E < n) :
    degTwo G ↔ ∀ x, ¬alive G n x := by
  constructor
  · intro d x h
    obtain ⟨t, rfl⟩ : ∃ t, n = t+1 := ⟨n-1, by omega⟩
    have := alive_card d t
    have pos : 0 < ({x | alive G (t+1) x} : Finset X).card := card_pos.mpr ⟨x, by simpa using h⟩
    omega
  · intro none P ⟨x, px⟩
    by_contra c
    push_neg at c
    have (t : ℕ) : ∀ v, P v → alive G t v := by
      induction t with
      | zero => intro _ _; trivial
      | succ t ih =>
        intro v pv
        refine ⟨ih v pv, (c v pv).trans_le (sum_le_sum fun i _ => ?_)⟩
        by_cases q : inside P v (G i)
        · rw [Split.yes q, Split.yes ⟨q.1, ih _ q.2.1, ih _ q.2.2⟩]
        · rw [Split.no q]; exact Nat.zero_le _
    exact none x (this n x px)

/-- The class as a finite test. -/
theorem highGirth_iff [Fintype X] [Fintype E] {a b g : ℕ} {G : E → Pair X} (sg : Graph.Simple G) :
    HighGirth a b g G ↔ linked G ∧ (∀ x, ¬alive G (2*Fintype.card E + 2) x) ∧
      ∀ e, ¬reach (off G e) (G e).1 (cut a b g (Fintype.card X) (2*Fintype.card E + 2) - 2) (G e).2 := by
  rw [← degTwo_iff G (by omega), ← loops_iff sg]
  have key : (∀ k p, Loop (joined G) k p → cut a b g (Fintype.card X) (2*Fintype.card E + 2) ≤ k) ↔
      ∀ k p, Loop (joined G) k p → g ≤ k ∧ Fintype.card X ^ a ≤ k ^ b :=
    forall₂_congr fun k p => forall_congr' fun c => cut_le (by have := loop_length c; omega)
  rw [key]
  exact ⟨fun h => ⟨h.connected, h.degenerate, h.girth⟩, fun h => ⟨sg, h.1, h.2.1, h.2.2⟩⟩
end MRCN.Girth
