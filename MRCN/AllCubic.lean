import MRCN.CutCopies
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace MRCN.Split.Chain
open Finset Band
open scoped Classical
variable {V I : Type} (G : I → Pair V)

variable [Fintype I] [Fintype V]
theorem scale_size (i : I) (k : ℕ) : 40*k ≤ Fintype.card (Fin (40*k) × I) := by
  rw [Fintype.card_prod,Fintype.card_fin]
  have h : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  simpa using Nat.mul_le_mul_left (40*k) (show 1 ≤ Fintype.card I from h)

theorem round_gap {k m : ℕ} {u v : ℝ} (hv : 0 ≤ v)
    (gap : (k:ℝ)*v + m ≤ k*u) :
    k*⌊v⌋₊ + m ≤ k*⌈u⌉₊ := by
  have t : (k:ℝ)*(⌊v⌋₊:ℝ) + m ≤ k*(⌈u⌉₊:ℝ) := by
    have a := mul_le_mul_of_nonneg_left (Nat.floor_le hv) (Nat.cast_nonneg (α:=ℝ) k)
    have b := mul_le_mul_of_nonneg_left (Nat.le_ceil u) (Nat.cast_nonneg (α:=ℝ) k)
    linarith only [a,gap,b]
  exact_mod_cast t

def first (i : I) {k : ℕ} (hk : 1 ≤ k) : Fin (40*k) × I := (⟨0,by omega⟩,i)

/-- Uniform finite promise transfer. Real source thresholds may be rounded
inward. Replication removes all lower bounds on source size except nonemptiness. -/
theorem all_sizes (i : I) (g : Graph.Simple G) (cub : ∀ v, degree G v = 3)
    {k : ℕ} (hk : 1 ≤ k) {u v : ℝ} (hv : 0 ≤ v)
    (gap : (k:ℝ)*v + Fintype.card I ≤ k*u) :
    let A := build (copies G (40*k)) (first i hk)
    let m := Fintype.card (Fin (40*k) × I)
    let B := threshold k m A.size (40*k*⌊v⌋₊)
    let J := A.target hk (scale_size i k)
    (Graph.Simple (J 1) ∧ linked (J 1) ∧ ∀ x, degree (J 1) x = 3) ∧
    (Graph.Simple (J 0) ∧ linked (J 0) ∧ degTwo (J 0) ∧ ∀ x, degree (J 0) x ≤ 3) ∧
    Fintype.card (A.vertices k m) ≤ 1920*k*k*Fintype.card I ∧
    ∀ d, d ≤ 1 → Fintype.card (A.labels k m d) ≤ 960*k*k*Fintype.card I ∧
      ∀ M : Model (A.vertices k m),
      let x := opt M (J d)
      (u ≤ mc G → B + 6*m*m ≤ x) ∧ ((mc G:ℝ) ≤ v → x ≤ B) ∧
      ∀ z : ℝ, ratio k * x ≤ z → z ≤ x →
       (u ≤ mc G → (B:ℝ) < z) ∧ ((mc G:ℝ) ≤ v → z ≤ B) := by
  have w := padded_gap (I:=I) (40*k) (round_gap hv gap)
  have h := reduction (copies G (40*k)) (first i hk) (copies_simple G _ g)
    (fun a => (copies_degree G _ a).trans (cub a.2)) hk (scale_size i k) w
  let A := build (copies G (40*k)) (first i hk)
  let m := Fintype.card (Fin (40*k) × I)
  have size : 24*k*m = 960*k*k*Fintype.card I := by
    unfold m
    rw [Fintype.card_prod,Fintype.card_fin];ring
  have e (d : ℕ) (hd : d ≤ 1) : Fintype.card (A.labels k m d) ≤ 960*k*k*Fintype.card I :=
    (h.2.2 d hd).1.trans_eq size
  refine ⟨h.1,h.2.1,?_,fun d hd => ⟨e d hd,?_⟩⟩
  · have s := nodes_bound (A.target hk (scale_size i k) 1) (fun x => by
      rw [h.1.2.2 x];decide)
    have t := s.trans (Nat.mul_le_mul_left 2 (e 1 le_rfl))
    exact t.trans_eq (by ring)
  · intro M
    obtain ⟨a,b,r⟩ := (h.2.2 d hd).2 M
    have y (z : u ≤ mc G) : 40*k*⌈u⌉₊ ≤ mc (copies G (40*k)) := by
      rw [copies_mc]; exact Nat.mul_le_mul_left _ (Nat.ceil_le.mpr z)
    have n (z : (mc G:ℝ) ≤ v) : mc (copies G (40*k)) ≤ 40*k*⌊v⌋₊ := by
      rw [copies_mc]; exact Nat.mul_le_mul_left _ (Nat.le_floor z)
    exact ⟨fun z => a (y z), fun z => b (n z),fun z lo hi =>
      ⟨fun t => (r z lo hi).1 (y t),fun t => (r z lo hi).2 (n t)⟩⟩
end MRCN.Split.Chain
