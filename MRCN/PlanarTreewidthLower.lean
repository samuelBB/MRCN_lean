import MRCN.PlanarTreewidth

/-!
# The planar reduction: treewidth exactly 2 (Theorem 3.9)

`not_tw1_of_square`: a graph containing a 4-cycle has no tree decomposition of
width 1. This is the minimum-degree argument.
- Give each vertex `v` a top node `t v`: a node of least depth whose bag
  contains `v`.
- `inside`: every bag containing `v` lies below `t v`.
- `exit`: a tree path that leaves the subtree below `s` passes through `s`.
- Take the cycle vertex `v` whose top is deepest. Each cycle neighbor `w` of
  `v` then appears in the bag at `t v`, so that bag holds `v` and both of its
  cycle neighbors: three vertices, more than width 1 allows.

`Red.treewidth_two`: for `K > 0` and at least one loopless arc, the output
graph has treewidth exactly 2. Two paths of the dummy bundle give the 4-cycle
`y – D_0 – a_0 – D_1 – y`.
-/

set_option autoImplicit false
noncomputable section
namespace MRCN.Planar
open Finset

section
variable {ι : Type} (T : RTree ι)

/-- `i` lies in the subtree below `s` (or is `s`). -/
def Desc (s i : ι) : Prop := Relation.ReflTransGen (fun p c => T.par c = some p) s i

theorem desc_dep {s i : ι} (h : Desc T s i) :
    T.dep s ≤ T.dep i ∧ (T.dep i ≤ T.dep s → i = s) := by
  induction h with
  | refl => exact ⟨le_rfl, fun _ => rfl⟩
  | tail _ hbc ih =>
    have := T.dep_par _ _ hbc
    exact ⟨by omega, fun h => by omega⟩

theorem desc_par {s p q : ι} (h : Desc T s p) (hp : p ≠ s) (hq : T.par p = some q) :
    Desc T s q := by
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨b, hb, hbp⟩
  · exact absurd rfl hp
  · have e : q = b := Option.some.inj (hq.symm.trans (hbp : T.par p = some b))
    exact e ▸ hb

/-- A path that starts below `s` and ends outside the subtree passes through `s`. -/
theorem exit (P : ι → Prop) (s j : ι) (hj : ¬ Desc T s j) (i : ι)
    (h : Relation.ReflTransGen (fun a b => (T.par a = some b ∨ T.par b = some a) ∧ P a ∧ P b) i j) :
    Desc T s i → P s := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun hs => absurd hs hj
  | @head a c hac _ ih =>
    intro hsa
    obtain ⟨hadj, hPa, _⟩ := hac
    by_cases hsc : Desc T s c
    · exact ih hsc
    · rcases hadj with hpa | hpc
      · by_cases has : a = s
        · exact has ▸ hPa
        · exact absurd (desc_par T hsa has hpa) hsc
      · exact absurd (hsa.tail hpc) hsc

/-- Nodes reached from a least-depth node `t` of `P` inside `P` lie below `t`. -/
theorem inside (P : ι → Prop) (t : ι) (hmin : ∀ i, P i → T.dep t ≤ T.dep i) (i : ι)
    (h : Relation.ReflTransGen (fun a b => (T.par a = some b ∨ T.par b = some a) ∧ P a ∧ P b) t i) :
    Desc T t i := by
  induction h with
  | refl => exact .refl
  | @tail b c _ hbc ih =>
    obtain ⟨hadj, _, hPc⟩ := hbc
    rcases hadj with hpb | hpc
    · by_cases hbt : b = t
      · have h1 := T.dep_par _ _ hpb
        have h2 := hmin c hPc
        rw [hbt] at h1
        omega
      · exact desc_par T ih hbt hpb
    · exact ih.tail hpc

end

/-- **Width 1 is impossible with a 4-cycle.** -/
theorem not_tw1_of_square {W : Type} [DecidableEq W] (A : W → W → Prop) (a b c d : W)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : A a b) (h2 : A b c) (h3 : A c d) (h4 : A d a) : ¬ TreewidthLE A 1 := by
  classical
  rintro ⟨D⟩
  have hex : ∀ v, ∃ n, ∃ i, v ∈ D.bag i ∧ D.T.dep i = n := fun v => by
    obtain ⟨i, hi⟩ := D.cover_v v
    exact ⟨_, i, hi, rfl⟩
  let t : W → D.ι := fun v => (Nat.find_spec (hex v)).choose
  have ht : ∀ v, v ∈ D.bag (t v) := fun v => (Nat.find_spec (hex v)).choose_spec.1
  have hmin : ∀ v i, v ∈ D.bag i → D.T.dep (t v) ≤ D.T.dep i := by
    intro v i hi
    rw [(Nat.find_spec (hex v)).choose_spec.2]
    exact Nat.find_min' (hex v) ⟨i, hi, rfl⟩
  have key : ∀ v w, (A v w ∨ A w v) → D.T.dep (t w) ≤ D.T.dep (t v) → w ∈ D.bag (t v) := by
    intro v w hvw hle
    obtain ⟨i, hvi, hwi⟩ : ∃ i, v ∈ D.bag i ∧ w ∈ D.bag i := by
      rcases hvw with h | h
      · exact D.cover_e v w h
      · obtain ⟨i, g1, g2⟩ := D.cover_e w v h
        exact ⟨i, g2, g1⟩
    have hdi : Desc D.T (t v) i :=
      inside D.T (fun j => v ∈ D.bag j) (t v) (hmin v) i (D.running v (t v) i (ht v) hvi)
    by_cases hd : Desc D.T (t v) (t w)
    · have e := (desc_dep D.T hd).2 hle
      rw [← e]
      exact ht w
    · exact exit D.T (fun j => w ∈ D.bag j) (t v) (t w) hd i (D.running w i (t w) hwi (ht w)) hdi
  have three : ∀ v w1 w2, v ≠ w1 → v ≠ w2 → w1 ≠ w2 →
      w1 ∈ D.bag (t v) → w2 ∈ D.bag (t v) → False := by
    intro v w1 w2 n1 n2 n3 m1 m2
    have sub : ({v, w1, w2} : Finset W) ⊆ D.bag (t v) := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact ht _
      · exact m1
      · exact m2
    have hc := card_le_card sub
    rw [card_eq_three.mpr ⟨v, w1, w2, n1, n2, n3, rfl⟩] at hc
    have := D.width (t v)
    omega
  by_cases ca : D.T.dep (t b) ≤ D.T.dep (t a) ∧ D.T.dep (t d) ≤ D.T.dep (t a)
  · exact three a b d hab had hbd (key a b (Or.inl h1) ca.1) (key a d (Or.inr h4) ca.2)
  by_cases cb : D.T.dep (t a) ≤ D.T.dep (t b) ∧ D.T.dep (t c) ≤ D.T.dep (t b)
  · exact three b a c hab.symm hbc hac (key b a (Or.inr h1) cb.1) (key b c (Or.inl h2) cb.2)
  by_cases cc : D.T.dep (t b) ≤ D.T.dep (t c) ∧ D.T.dep (t d) ≤ D.T.dep (t c)
  · exact three c b d hbc.symm hcd hbd (key c b (Or.inr h2) cc.1) (key c d (Or.inl h3) cc.2)
  have cd : D.T.dep (t c) ≤ D.T.dep (t d) ∧ D.T.dep (t a) ≤ D.T.dep (t d) := by omega
  exact three d c a hcd.symm had.symm hac.symm (key d c (Or.inr h3) cd.1) (key d a (Or.inl h4) cd.2)

namespace Red
variable {r : ℕ} (K : ℕ) (arcs : List (Fin r × Fin r))

theorem Ln_pos (ne : arcs ≠ []) : 0 < Ln arcs := by
  obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil ne
  rw [Ln, List.length_cons]
  exact Nat.mul_pos (by omega) a.1.pos

theorem S_ge (ne : arcs ≠ []) : Ln arcs ≤ S arcs := by
  have h0 : 0 ∈ range (Ln arcs) := mem_range.mpr (Ln_pos arcs ne)
  have := single_le_sum (f := fun j => Ln arcs - j) (fun _ _ => Nat.zero_le _) h0
  simpa [S] using this

/-- **Treewidth exactly 2.** -/
theorem treewidth_two (hK : 0 < K) (loop : ∀ a ∈ arcs, a.1 ≠ a.2) (ne : arcs ≠ []) :
    TreewidthLE (Adj K arcs) 2 ∧ ¬ TreewidthLE (Adj K arcs) 1 := by
  refine ⟨treewidth_le K arcs loop, ?_⟩
  have hS := S_ge arcs ne
  have hL := Ln_pos arcs ne
  have two : 1 < K * (S arcs + 1) := by nlinarith
  have hna : K * (S arcs + 1) ≤ na K arcs := Nat.le_add_right _ _
  let m0 : Fin (na K arcs) := ⟨0, by omega⟩
  let m1 : Fin (na K arcs) := ⟨1, by omega⟩
  have hb0 : bA K arcs m0 = 0 := (bA_zero K arcs m0).mpr (by simp [m0]; omega)
  have hb1 : bA K arcs m1 = 0 := (bA_zero K arcs m1).mpr (by simp [m1]; omega)
  let Y : Vx K arcs := ⟨V.y, trivial⟩
  let D0 : Vx K arcs := ⟨V.D 0, m0.isLt⟩
  let A0 : Vx K arcs := ⟨V.a 0, Nat.zero_le _⟩
  let D1 : Vx K arcs := ⟨V.D 1, m1.isLt⟩
  exact not_tw1_of_square (Adj K arcs) Y D0 A0 D1
    (Subtype.coe_ne_coe.mp (by simp [Y, D0])) (Subtype.coe_ne_coe.mp (by simp [Y, A0]))
    (Subtype.coe_ne_coe.mp (by simp [Y, D1])) (Subtype.coe_ne_coe.mp (by simp [D0, A0]))
    (Subtype.coe_ne_coe.mp (by simp [D0, D1])) (Subtype.coe_ne_coe.mp (by simp [A0, D1]))
    (adj_mk K arcs (.inl m0) D0 Y rfl).2
    (adj_mk K arcs (.inr (.inl m0)) D0 A0 (by simp [eds, ends, hb0, D0, A0, m0])).1
    (adj_mk K arcs (.inr (.inl m1)) D1 A0 (by simp [eds, ends, hb1, D1, A0, m1])).2
    (adj_mk K arcs (.inl m1) D1 Y rfl).1

end Red
end MRCN.Planar
