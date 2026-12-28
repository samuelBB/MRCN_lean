import MRCN.PlanarRead

/-! # Mixed and source–source implications for a saturated tuple -/
set_option autoImplicit false
namespace MRCN.Planar.Bundle
open Split

theorem cross_reverse (a b c d : ℕ) : crossRanks a b c d = crossRanks b a c d := by
  unfold crossRanks
  rw [Bool.or_comm]
  simp only [Bool.and_comm,Bool.or_comm]

theorem cross_exchange (a b c d : ℕ) : crossRanks a b c d = crossRanks c d a b :=
  Bool.and_comm _ _

theorem cross_distinct {a b c d : ℕ} (h : crossRanks a b c d = true) :
    a ≠ c ∧ b ≠ c ∧ a ≠ d ∧ b ≠ d := by
  simp only [crossRanks,Bool.and_eq_true,Bool.or_eq_true,ccwRanks,decide_eq_true_eq] at h
  omega

variable {m n : ℕ}

/-- The orientations are taken in the direction terminal to interior. -/
def Reads (v d : Fin m → ℕ) (t : Fin n → ℕ) (c : Bool) (σ : Equiv.Perm (Fin m)) : Prop :=
  (∀ i j k, crossRanks (v i) (d i) (v j) (t k) = true → (σ i).val < (σ j).val) ∧
  ∀ i j k, i ≠ j → ((σ i).val < (σ j).val ↔ ccwRanks (v i) (v j) (t k) = c)

private theorem read_all (v d : Fin m → ℕ) (t : Fin n → ℕ) (z : ℕ) (c : Bool)
    (pair : ∀ i j, i ≠ j → crossRanks (v i) (d i) (v j) (d j) = true)
    (base : ∀ i, (v i ≠ z ∧ d i ≠ z) ∧ ccwRanks (v i) (d i) z = c)
    (other : ∀ i k, (v i ≠ t k ∧ d i ≠ t k) ∧ ccwRanks (v i) (d i) (t k) = c) :
    ∃ σ, Reads v d t c σ := by
  obtain ⟨σ,h⟩ := read_fan v d z c pair (fun i => (base i).1) (fun i => (base i).2)
  have ord (i j k) (ne : i ≠ j) := h i j ne (t k) (other i k).1.1 (other i k).1.2
    (other j k).1.1 (other j k).1.2 (other i k).2 (other j k).2
  refine ⟨σ, ?_,fun i j k ne => (ord i j k ne).2⟩
  intro i j k hit
  have ne : i ≠ j := fun e => (cross_distinct hit).1 (congrArg v e)
  apply (ord i j k ne).1.mpr
  rw [← (other i k).2]
  exact (crossed hit).2.2.1

/-- Only agreeing pairs can cross. In the second fan the display order
is the reverse of the order in Reads. -/
theorem agreement {v d : Fin m → ℕ} {t e : Fin n → ℕ} {c : Bool}
    {π : Equiv.Perm (Fin m)} {τ : Equiv.Perm (Fin n)}
    (A : Reads v d t c π) (B : Reads t e v (!c) τ) (i j : Fin m) (k l : Fin n)
    (hit : crossRanks (v i) (t k) (v j) (t l) = true) :
    (π i).val < (π j).val ↔ (τ l).val < (τ k).val := by
  have ij : i ≠ j := fun h => (cross_distinct hit).1 (congrArg v h)
  have lk : l ≠ k := fun h => (cross_distinct hit).2.2.2 (congrArg t h.symm)
  rw [A.2 i j l ij,B.2 l k j lk]
  suffices aux : ∀ a b x y, crossRanks a b x y = true →
      (ccwRanks a x y = c ↔ ccwRanks y b x = !c) from aux _ _ _ _ hit
  intro a b x y h
  simp only [crossRanks,Bool.and_eq_true,Bool.or_eq_true,ccwRanks,decide_eq_true_eq] at h
  cases c <;> simp [ccwRanks] <;> omega

private theorem all_four {ρ : V → ℕ} {z d v u e w : V} (h : legs ρ z d v u e w = 4) :
    ∀ a ∈ [z,v], ∀ b ∈ [u,w], crossRanks (ρ a) (ρ d) (ρ b) (ρ e) = true := by
  have flip (a b : V) : hit ρ (d,a) (e,b) =
      (crossRanks (ρ a) (ρ d) (ρ b) (ρ e)).toNat := by
    simp only [hit]
    rw [cross_reverse,cross_exchange,cross_reverse,cross_exchange]
  simp only [legs,flip] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro a ha b hb
  have full (x y s t : Bool) (eq : x.toNat + y.toNat + s.toNat + t.toNat = 4) :
      x = true ∧ y = true ∧ s = true ∧ t = true := by
    cases x <;> cases y <;> cases s <;> cases t <;> simp_all
  obtain ⟨h₁,h₂,h₃,h₄⟩ := full _ _ _ _ h
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> assumption

variable {I J : Type} (ρ : V → ℕ) (a : I → ℕ) (b : J → ℕ) (D : I ⊕ J → V)

theorem opposite_signs (o : I) (p : J) (all : ∀ i j, opposite ρ a b D i j = 4) :
    ∃ c : Bool, ∀ i j,
      let v := ρ (.a (a i))
      let d := ρ (D (.inl i))
      let t := ρ (.b (b j))
      let e := ρ (D (.inr j))
      ((v ≠ t ∧ d ≠ t) ∧ ccwRanks v d t = c) ∧
      ((t ≠ v ∧ e ≠ v) ∧ ccwRanks t e v = !c) := by
  let d := fun i => ρ (D (.inl i))
  let e := fun j => ρ (D (.inr j))
  let v := fun i => ρ (.a (a i))
  let t := fun j => ρ (.b (b j))
  have four (i j) := all_four (ρ := ρ) (z := .y) (d := D (.inl i)) (v := .a (a i))
    (u := .x) (e := D (.inr j)) (w := .b (b j)) (all i j)
  have base (i j) : crossRanks (ρ .y) (d i) (ρ .x) (e j) = true :=
    four i j _ (by simp) _ (by simp)
  have fixed (i) : ccwRanks (ρ .y) (d i) (ρ .x) = ccwRanks (ρ .y) (d o) (ρ .x) := by
    have hi := (crossed (base i p)).1
    have ho := (crossed (base o p)).1
    cases h : ccwRanks (ρ .x) (e p) (ρ .y) <;> grind
  refine ⟨ccwRanks (ρ .y) (d o) (ρ .x), fun i j => ?_⟩
  have vx : crossRanks (v i) (d i) (ρ .x) (e j) = true := four i j _ (by simp) _ (by simp)
  have vt : crossRanks (v i) (d i) (t j) (e j) = true := four i j _ (by simp) _ (by simp)
  obtain ⟨h1,h2,h3,_⟩ := cross_distinct vt
  have h := (crossed vt).1
  have hx := (crossed vx).2.2.1
  have ht := (crossed vt).2.2.1
  have eq := (crossed vx).2.1.trans (crossed (base i j)).2.1.symm
  have same : ccwRanks (v i) (d i) (t j) = ccwRanks (ρ .y) (d o) (ρ .x) := by
    rw [← fixed i,← eq]
    cases he : ccwRanks (v i) (d i) (e j) <;> grind
  refine ⟨⟨⟨h1,h2⟩,same⟩,⟨⟨h1.symm,h3.symm⟩,?_⟩⟩
  change ccwRanks (t j) (e j) (v i) = _
  rw [← same]
  cases hc : ccwRanks (v i) (d i) (t j) <;> grind

private theorem terminal_cross [Fintype I] [DecidableEq I] {w : I → ℕ} {o : I}
    (pos : ∀ i, 0 < w i) (heavy : (∑ i, w i) < 2 * w o)
    {z : ℕ} {d v : I → ℕ} (sat : score w z d v = limit w o) (i j : I) (ne : i ≠ j) :
    crossRanks (v i) (d i) (v j) (d j) = true := by
  have h := (fan w o pos heavy z d v).2 sat |>.2 i j ne
  by_cases s : ccwRanks (v i) (d i) z = ccwRanks (v j) (d j) z
  · apply (tight s (by simpa [s] using h)).1
  rw [bne_iff_ne.mpr s] at h
  unfold count at h
  cases h1 : crossRanks (v i) (d i) z (d j) <;>
    cases h2 : crossRanks (v j) (d j) z (d i) <;>
    cases h3 : crossRanks (v i) (d i) (v j) (d j) <;> simp [h1,h2,h3] at h ⊢

/-- Both ordinary orders. No rank injectivity or equality of mixed counts
is needed once the representative fan bounds are attained. -/
theorem read_orders [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {w : I → ℕ} {u : J → ℕ} {o : I} {p : J}
    (pw : ∀ i, 0 < w i) (pu : ∀ j, 0 < u j)
    (hw : (∑ i, w i) < 2 * w o) (hu : (∑ j, u j) < 2 * u p)
    (sat : Saturated ρ a b w u D o p)
    {f : Fin m → I} {g : Fin n → J} (fi : Function.Injective f) (gi : Function.Injective g) :
    ∃ c π τ,
      Reads (fun i => ρ (.a (a (f i)))) (fun i => ρ (D (.inl (f i))))
        (fun j => ρ (.b (b (g j)))) c π ∧
      Reads (fun j => ρ (.b (b (g j)))) (fun j => ρ (D (.inr (g j))))
        (fun i => ρ (.a (a (f i)))) (!c) τ := by
  obtain ⟨ha,hb,hc⟩ := sat
  obtain ⟨c,h⟩ := opposite_signs ρ a b D o p hc
  unfold firstScore at ha
  unfold secondScore at hb
  obtain ⟨π,A⟩ := read_all (fun i => ρ (.a (a (f i)))) (fun i => ρ (D (.inl (f i))))
    (fun j => ρ (.b (b (g j)))) (ρ (.b (b p))) c
    (fun i j ne => terminal_cross pw hw ha _ _ (fi.ne ne))
    (fun i => (h (f i) p).1) (fun i j => (h (f i) (g j)).1)
  obtain ⟨τ,B⟩ := read_all (fun j => ρ (.b (b (g j)))) (fun j => ρ (D (.inr (g j))))
    (fun i => ρ (.a (a (f i)))) (ρ (.a (a o))) (!c)
    (fun i j ne => terminal_cross pu hu hb _ _ (gi.ne ne))
    (fun j => (h o (g j)).2) (fun j i => (h (f i) (g j)).2)
  exact ⟨c,π,τ,A,B⟩

end MRCN.Planar.Bundle
