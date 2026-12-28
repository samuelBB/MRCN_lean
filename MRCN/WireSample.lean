import MRCN.WireColumns

/-! # Sampling continuous configurations with bounded integer ranks -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace MRCN.Split.Pseudolinear.Wire
open Finset
variable {n : ℕ} {M : XCross (Fin n)}

namespace Grid
variable (D : Grid M)

def height (e : Row n) (i : ℕ) :=
  (univ.filter fun f => M.fn f (D.x i) < M.fn e (D.x i)).card

def table : Table n := Sum.elim D.index fun p => D.height p.1 p.2.val

theorem bound (a : Slot n) : D.table a ≤ (n+1)^2 := by
  rcases a with a|⟨e,i⟩
  · exact (D.inside a).2.trans (by nlinarith)
  · have h := card_filter_le univ (fun f => M.fn f (D.x i) < M.fn e (D.x i))
    rw [card_univ,Fintype.card_prod,Fintype.card_fin] at h
    exact h.trans (by nlinarith)

theorem ht_eq (e : Row n) {i : ℕ} (hi : i < n+2) :
    ht D.table e i = D.height e i := by
  change D.height e (min i (n+1)) = _
  rw [min_eq_left (by omega)]

theorem less (e f : Row n) {i : ℕ} (hi : i < n+2) :
    ht D.table e i < ht D.table f i ↔ M.fn e (D.x i) < M.fn f (D.x i) := by
  rw [D.ht_eq e hi,D.ht_eq f hi]
  have mono (a b : Row n) (h : M.fn a (D.x i) ≤ M.fn b (D.x i)) :
      (univ.filter fun u => M.fn u (D.x i) < M.fn a (D.x i)) ⊆
      (univ.filter fun u => M.fn u (D.x i) < M.fn b (D.x i)) :=
    fun _ hu => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2.trans_le h⟩
  refine ⟨fun h => lt_of_not_ge fun w => h.not_ge (card_le_card (mono f e w)),fun h => ?_⟩
  apply card_lt_card
  refine ⟨mono e f h.le,fun bad => ?_⟩
  exact lt_irrefl _ (mem_filter.mp (bad (mem_filter.mpr ⟨mem_univ e,h⟩))).2

theorem equal (e f : Row n) {i : ℕ} (hi : i < n+2) :
    ht D.table e i = ht D.table f i ↔ M.fn e (D.x i) = M.fn f (D.x i) := by
  rw [eq_iff_le_not_lt,← not_lt, D.less _ _ hi,D.less _ _ hi,not_lt,← eq_iff_le_not_lt]

theorem vertex (e f : Row n) (a : Fin n) :
    atVertex D.table e a < atVertex D.table f a ↔ M.fn e (M.pt a).1 < M.fn f (M.pt a).1 := by
  have := D.inside a
  rw [← D.locate a]
  exact D.less e f (by omega : D.index a < n+2)

theorem table_matches : Matches D.table M := by
  intro e a
  have h : M.fn (a,a) (M.pt a).1 = (M.pt a).2 := M.through (a,a)
  simp [y,D.vertex,h]

private theorem drop {e f : Row n} {z s : ℝ} (lo : D.x 0 < z) (hi : z < D.x (n+1))
    (eq : M.fn e z = M.fn f z) (neg : s < 0)
    (p : ∀ t, t ≠ z → 0 < s * (t-z) * (M.fn f t - M.fn e t)) :
    falls (n+1) (ht D.table e) (ht D.table f) := by
  have witness : ∃ i, z ≤ D.x i := ⟨n+1,hi.le⟩
  let k := Nat.find witness
  have kg : z ≤ D.x k := Nat.find_spec witness
  have le : k ≤ n+1 := Nat.find_min' witness hi.le
  have kp : 0 < k := Nat.pos_of_ne_zero (fun h => lo.not_ge (h ▸ kg))
  have after (i : ℕ) (w : z < D.x i) (t : i < n+2) : ht D.table f i < ht D.table e i := by
    rw [D.less _ _ t]
    exact sub_neg.mp (neg_of_mul_pos_right (p _ w.ne') (mul_neg_of_neg_of_pos neg (sub_pos.mpr w)).le)
  refine ⟨k,by omega,kp,?_,fun i t => ⟨fun ik => ?_,fun ki => after i (kg.trans_lt (D.inc k i ki t)) t⟩⟩
  · rcases lt_or_eq_of_le kg with l|l
    · exact Or.inl (after _ l (by omega))
    right
    refine ⟨(D.equal f e (by omega : k < n+2)).mpr (by rw [← l,eq]),lt_of_le_of_ne le ?_⟩
    intro h
    rw [h] at l
    exact hi.ne l
  · have w : D.x i < z := lt_of_not_ge (Nat.find_min witness ik)
    rw [D.less _ _ t]
    exact sub_pos.mp (pos_of_mul_pos_right (p _ w.ne) (mul_pos_of_neg_of_neg neg (sub_neg.mpr w)).le)

theorem pattern (e f : Row n) : profile (n+1) (ht D.table e) (ht D.table f) := by
  by_cases same : M.fn e = M.fn f
  · exact Or.inl fun i hi => (D.equal e f hi).mpr (by rw [same])
  obtain ⟨z,s,lo,hi,eq,p⟩ := D.span e f same
  right
  rcases lt_trichotomy s 0 with h|h|h
  · exact Or.inl (D.drop lo hi eq h p)
  · have := p _ lo.ne
    simp [h] at this
  · exact Or.inr (D.drop lo hi eq.symm (neg_neg_of_pos h) (fun t ne => by
      rw [neg_mul,neg_mul,← mul_neg,neg_sub]
      exact p t ne))

theorem valid (u : M.chart.Uniform) : Valid D.table := by
  refine ⟨D.inside,fun a b eq => ?_,fun e i hi => ?_,fun e => ?_,fun a b c nd => ?_,D.pattern⟩
  · apply M.x_inj
    change D.index a = D.index b at eq
    exact (D.locate a).symm.trans ((congrArg D.x eq).trans (D.locate b))
  · exact (D.equal _ _ hi).mpr (by rw [M.swap])
  · have := D.inside e.1
    apply (D.equal e (e.1,e.1) (by omega : D.index e.1 < n+2)).mpr
    rw [D.locate,M.through e]
    exact (M.through (e.1,e.1)).symm
  · intro eq
    have := D.inside c
    have q := (D.equal (a,b) (c,c) (by omega : D.index c < n+2)).mp eq
    rw [D.locate] at q
    apply u a b c nd
    rw [XCross.side_raw,q]
    exact sub_eq_zero.mpr (M.through (c,c)).symm

end Grid

theorem discretize (M : XCross (Fin n)) (u : M.chart.Uniform) :
    ∃ T : Table n, (∀ a, T a ≤ (n+1)^2) ∧ Valid T ∧ Matches T M := by
  obtain ⟨D⟩ := grid_exists M
  exact ⟨D.table,D.bound,D.valid u,D.table_matches⟩

end MRCN.Split.Pseudolinear.Wire
