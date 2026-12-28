import MRCN.GridScores
set_option autoImplicit false
noncomputable section
namespace MRCN.Lattice
open Finset
variable {X : Type} [Fintype X]

/-- The sign of `t²a + tb + c` is the sign of the first nonzero coefficient. -/
theorem first_sign {t a b c : ℤ} (hc : c ≠ 0) (ht : |b| + |c| < t) :
    (0 < a → 0 < t^2*a + t*b + c) ∧ (a < 0 → t^2*a + t*b + c < 0) ∧
      t^2*a + t*b + c ≠ 0 := by
  have b1 := neg_abs_le b
  have b2 := le_abs_self b
  have c1 := neg_abs_le c
  have c2 := le_abs_self c
  have b0 := abs_nonneg b
  have c0 := abs_nonneg c
  have t1 : 1 ≤ t := by omega
  have up (x : ℤ) (hx : 1 ≤ x) : 0 < t*x + c := by nlinarith
  have down (x : ℤ) (hx : x ≤ -1) : t*x + c < 0 := by nlinarith
  have e : t^2*a + t*b + c = t*(t*a+b) + c := by ring
  have pos (ha : 0 < a) : 0 < t^2*a + t*b + c := by
    rw [e]; exact up _ (by nlinarith)
  have neg (ha : a < 0) : t^2*a + t*b + c < 0 := by
    rw [e]; exact down _ (by nlinarith)
  refine ⟨pos,neg,?_⟩
  rcases lt_trichotomy a 0 with ha | ha | ha
  · exact (neg ha).ne
  · rw [e,ha,mul_zero,zero_add]
    rcases lt_trichotomy b 0 with hb | hb | hb
    · exact (down b (by omega)).ne
    · simpa [hb] using hc
    · exact (up b (by omega)).ne'
  · exact (pos ha).ne'

theorem abs_mul_bound {x y a b : ℤ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- Lemma B.1. Vertex `i` moves from `d i` to `t • d i + (i, i²)` with
`t = 4hN³`. Even coincident preliminary points are allowed. Every strict
orientation survives. -/
theorem short_grid (d : X → Pt) (h : ℕ) (hn : 1 ≤ h) (pos : 3 ≤ Fintype.card X)
    (ints : ∀ i, Integral (d i)) (box : ∀ i, Box h (d i)) :
    ∃ y : X → Pt, Function.Injective y ∧
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → det (y i) (y j) (y k) ≠ 0) ∧
      (∀ i, Integral (y i) ∧ Box (5*(h:ℝ)^2*(Fintype.card X:ℝ)^3) (y i)) ∧
      Preserves d y := by
  choose a b e using ints
  let N : ℤ := Fintype.card X
  let H : ℤ := h
  let s (i : X) : ℤ := (Fintype.equivFin X i : ℕ)
  let t : ℤ := 4*H*N^3
  have hN : 3 ≤ N := by simp only [N]; exact_mod_cast pos
  have hH : 1 ≤ H := by simp only [H]; exact_mod_cast hn
  have s0 (i) : 0 ≤ s i := by simp [s]
  have sN (i) : s i < N := by simp only [s,N]; exact_mod_cast (Fintype.equivFin X i).isLt
  have sinj {i j : X} (q : i ≠ j) : s i ≠ s j := fun r => q (by
    simp only [s, Nat.cast_inj] at r
    exact (Fintype.equivFin X).injective (Fin.ext r))
  have ba (i) : |a i| ≤ H := by
    have u := (box i).1; rw [e i] at u; dsimp only at u; simp only [H]; exact_mod_cast u
  have bb (i) : |b i| ≤ H := by
    have u := (box i).2; rw [e i] at u; dsimp only at u; simp only [H]; exact_mod_cast u
  let y (i : X) : Pt := (((t*a i + s i : ℤ):ℝ),((t*b i + (s i)^2 : ℤ):ℝ))
  let D0 (i j k : X) : ℤ := (a j-a i)*(b k-b i) - (b j-b i)*(a k-a i)
  let D1 (i j k : X) : ℤ := (a j-a i)*((s k)^2-(s i)^2) + (s j-s i)*(b k-b i)
    - (b j-b i)*(s k-s i) - ((s j)^2-(s i)^2)*(a k-a i)
  let D2 (i j k : X) : ℤ := (s j-s i)*(s k-s i)*(s k-s j)
  have old (i j k) : det (d i) (d j) (d k) = ((D0 i j k : ℤ):ℝ) := by
    rw [e i,e j,e k]; simp only [det,join,Form.val,D0]; push_cast; ring
  have new (i j k) : det (y i) (y j) (y k) = ((t^2*D0 i j k + t*D1 i j k + D2 i j k : ℤ):ℝ) := by
    simp only [det,join,Form.val,y,D0,D1,D2]; push_cast; ring
  have da (i j) : |a j-a i| ≤ 2*H := by
    have u := abs_le.mp (ba i); have v := abs_le.mp (ba j); rw [abs_le]; constructor <;> linarith [u.1,u.2,v.1,v.2]
  have db (i j) : |b j-b i| ≤ 2*H := by
    have u := abs_le.mp (bb i); have v := abs_le.mp (bb j); rw [abs_le]; constructor <;> linarith [u.1,u.2,v.1,v.2]
  have ds (i j) : |s j-s i| ≤ N := by
    rw [abs_le]; constructor <;> linarith [s0 i,s0 j,sN i,sN j]
  have sq (i) : 0 ≤ (s i)^2 ∧ (s i)^2 ≤ N^2 := ⟨sq_nonneg _, by nlinarith [s0 i,sN i]⟩
  have dq (i j) : |(s j)^2-(s i)^2| ≤ N^2 := by
    rw [abs_le]; constructor <;> linarith [(sq i).1,(sq i).2,(sq j).1,(sq j).2]
  have ds' (i j) : |s j-s i| ≤ N^2 := (ds i j).trans (by nlinarith)
  have b1 (i j k) : |D1 i j k| ≤ 8*H*N^2 := by
    have p1 := abs_le.mp (abs_mul_bound (da i j) (dq i k))
    have p2 := abs_le.mp (abs_mul_bound (ds' i j) (db i k))
    have p3 := abs_le.mp (abs_mul_bound (db i j) (ds' i k))
    have p4 := abs_le.mp (abs_mul_bound (dq i j) (da i k))
    simp only [D1]; rw [abs_le]
    constructor <;> linarith [p1.1,p1.2,p2.1,p2.2,p3.1,p3.2,p4.1,p4.2]
  have b2 (i j k) : |D2 i j k| ≤ N^3 := by
    have p := abs_mul_bound (abs_mul_bound (ds i j) (ds i k)) (ds j k)
    calc |D2 i j k| ≤ N*N*N := p
      _ = N^3 := by ring
  have room : 8*H*N^2 + N^3 < t := by
    have q : 0 < N^2 := by positivity
    have r : 8*H + N < 4*H*N := by nlinarith
    calc 8*H*N^2 + N^3 = N^2*(8*H+N) := by ring
      _ < N^2*(4*H*N) := by gcongr
      _ = t := by simp only [t]; ring
  have big (i j k) : |D1 i j k| + |D2 i j k| < t :=
    (add_le_add (b1 i j k) (b2 i j k)).trans_lt room
  have ne2 {i j k : X} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) : D2 i j k ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (sinj ij.symm)) (sub_ne_zero.mpr (sinj ik.symm)))
      (sub_ne_zero.mpr (sinj jk.symm))
  have gp (i j k) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) : det (y i) (y j) (y k) ≠ 0 := by
    rw [new]; exact_mod_cast (first_sign (a := D0 i j k) (ne2 ij jk ik) (big i j k)).2.2
  refine ⟨y,?_,gp,?_,?_⟩
  · classical
    intro i j q
    by_contra ij
    obtain ⟨k,hk⟩ : ∃ k, k ∉ ({i,j} : Finset X) := by
      by_contra all
      push_neg at all
      have u := card_le_card (fun x _ => all x : (univ : Finset X) ⊆ {i,j})
      have v := card_le_two (a := i) (b := j)
      rw [card_univ] at u; omega
    simp only [mem_insert,mem_singleton,not_or] at hk
    refine gp i j k ij (Ne.symm hk.2) (Ne.symm hk.1) ?_
    rw [q]; simp only [det,join,Form.val]; ring
  · intro i
    refine ⟨⟨_,_,rfl⟩,?_⟩
    have lim : t*H + N^2 ≤ 5*H^2*N^3 := by
      have q : N^2 ≤ H^2*N^3 := by
        have q1 : N^2 ≤ N^3 := pow_le_pow_right₀ (by omega) (by omega)
        have q2 : (1:ℤ) ≤ H^2 := one_le_pow₀ hH
        nlinarith [show 0 ≤ N^3 by positivity]
      simp only [t]; nlinarith
    have t0 : 0 ≤ t := by simp only [t]; positivity
    have side (x r : ℤ) (hx : |x| ≤ H) (hr : |r| ≤ N^2) : |t*x+r| ≤ 5*H^2*N^3 := by
      have u := abs_mul_bound (le_of_eq (abs_of_nonneg t0)) hx
      exact (abs_add_le _ _).trans ((add_le_add u hr).trans lim)
    have r1 : |s i| ≤ N^2 := by rw [abs_of_nonneg (s0 i)]; nlinarith [s0 i,sN i]
    have r2 : |(s i)^2| ≤ N^2 := by rw [abs_of_nonneg (sq i).1]; exact (sq i).2
    have x := side _ _ (ba i) r1
    have z := side _ _ (bb i) r2
    simp only [H,N] at x z
    exact ⟨by simp only [y]; exact_mod_cast x,by simp only [y]; exact_mod_cast z⟩
  intro i j k
  rw [old,new]
  by_cases ij : i = j
  · subst ij; simp [Graph.Same,D0]
  by_cases ik : i = k
  · subst ik; simp [Graph.Same,D0]
  by_cases jk : j = k
  · subst jk
    have z : D0 i j j = 0 := by simp only [D0]; ring
    simp [Graph.Same,z]
  have q := first_sign (a := D0 i j k) (ne2 ij jk ik) (big i j k)
  exact ⟨fun u => by exact_mod_cast q.1 (by exact_mod_cast u),
    fun u => by exact_mod_cast q.2.1 (by exact_mod_cast u)⟩

/-- Lemma B.1 for drawings. One placement works for all edge lists and
weights at once. No crossing is lost. -/
theorem short_grid_scores (d : X → Pt) (h : ℕ) (hn : 1 ≤ h) (pos : 3 ≤ Fintype.card X)
    (ints : ∀ i, Integral (d i)) (box : ∀ i, Box h (d i)) :
    ∃ y : X → Pt, Function.Injective y ∧
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → det (y i) (y j) (y k) ≠ 0) ∧
      (∀ i, Integral (y i) ∧ Box (5*(h:ℝ)^2*(Fintype.card X:ℝ)^3) (y i)) ∧
      (∀ i j k l, Graph.Proper (d i) (d j) (d k) (d l) → Graph.Proper (y i) (y j) (y k) (y l)) ∧
      ∀ (A : Type) [Fintype A] (G : A → X × X) (w : A → ℕ),
        Precision.crossings G d ≤ Precision.crossings G y ∧
        Weighted.score G w d ≤ Weighted.score G w y := by
  obtain ⟨y,inj,gp,m,s⟩ := short_grid d h hn pos ints box
  exact ⟨y,inj,gp,m,s.proper,fun _ _ G w => s.scores G w⟩
end MRCN.Lattice
