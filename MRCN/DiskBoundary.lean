import MRCN.DiskTails
import Mathlib.Topology.Order.Compact

/-! # A common round disk for the extended supports
R is the squared radius. Each graph is clipped to [-d,d], where d can
depend on the support. The clipping points lie on opposite semicircles.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk
open Finset

structure Chord (R : ℝ) where
  fn : C(ℝ, ℝ)
  d : ℝ
  pos : 0 < d
  boundary : d^2 + (fn d)^2 = R
  antipodal : fn (-d) = -fn d
  inside : ∀ x, |x| < d → x^2 + (fn x)^2 < R
  outside : ∀ x, d < |x| → R < x^2 + (fn x)^2

variable {I : Type} {R : ℝ}

theorem Chord.on_circle (c : Chord R) (x : ℝ) :
    x^2 + (c.fn x)^2 = R ↔ x = -c.d ∨ x = c.d := by
  constructor
  · intro e
    rcases lt_trichotomy |x| c.d with l|a|u
    · exact ((c.inside x l).ne e).elim
    · rcases le_total 0 x with h|h
      · exact .inr ((abs_of_nonneg h).symm.trans a)
      · rw [abs_of_nonpos h] at a
        exact .inl (by linarith)
    · exact ((c.outside x u).ne' e).elim
  · rintro (rfl|rfl)
    · rw [c.antipodal,neg_sq,neg_sq,c.boundary]
    · exact c.boundary

theorem bound [Fintype I] (f : I → ℝ) : ∃ b : ℝ, 0 < b ∧ ∀ i, |f i| < b := by
  refine ⟨(∑ i, |f i|) + 1,by positivity,fun i => ?_⟩
  exact lt_add_of_le_of_pos (single_le_sum (f:=fun j => |f j|) (fun _ _ => abs_nonneg _)
    (mem_univ i)) zero_lt_one

private theorem radius [Fintype I] (g : I → C(ℝ, ℝ)) {L : ℝ} (l : 0 < L) :
    ∃ R : ℝ, 0 < R ∧ ∀ i x, |x| ≤ L → x^2 + (g i x)^2 < R := by
  have mx (i : I) : ∃ y : ℝ, ∀ x : ℝ, |x| ≤ L → x^2 + (g i x)^2 ≤ y := by
    have cont : Continuous (fun x : ℝ => x^2 + (g i x)^2) := by fun_prop
    obtain ⟨a,_,h⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr (show -L ≤ L by linarith)) cont.continuousOn
    exact ⟨a^2 + (g i a)^2,fun _ hx => h (abs_le.mp hx)⟩
  choose y hy using mx
  obtain ⟨R,p,h⟩ := bound y
  exact ⟨R,p,fun i x hx => (hy i x hx).trans_lt ((le_abs_self _).trans_lt (h i))⟩

private theorem clip (g : C(ℝ, ℝ)) {L y : ℝ} (l : 0 < L)
    (small : ∀ x, |x| ≤ L → x^2 + (g x)^2 < R)
    (ends : ∀ x, L ≤ x → g x = y ∧ g (-x) = -y) :
    ∃ c : Chord R, c.fn = g ∧ L < c.d := by
  have a := small L (abs_of_pos l).le
  rw [(ends L le_rfl).1] at a
  let d := Real.sqrt (R - y^2)
  have eq : d^2 = R - y^2 := Real.sq_sqrt (by nlinarith [sq_nonneg L])
  have nn : 0 ≤ d := Real.sqrt_nonneg _
  have ld : L < d := by nlinarith
  have flat (x : ℝ) (h : L ≤ |x|) : (g x)^2 = y^2 := by
    rcases le_total 0 x with p|p
    · rw [abs_of_nonneg p] at h
      rw [(ends x h).1]
    · rw [abs_of_nonpos p] at h
      have e := (ends (-x) h).2
      rw [neg_neg] at e
      rw [e,neg_sq]
  refine ⟨⟨g,d,l.trans ld,?_,?_,?_,?_⟩,rfl,ld⟩
  · rw [(ends d ld.le).1,eq]
    ring
  · rw [(ends d ld.le).1,(ends d ld.le).2]
  · intro x hx
    rcases le_total |x| L with h|h
    · exact small x h
    rw [flat x h]
    have lt := pow_lt_pow_left₀ hx (abs_nonneg x) (by decide : (2:ℕ) ≠ 0)
    rw [sq_abs] at lt
    linarith
  · intro x hx
    rw [flat x (ld.trans hx).le]
    have lt := pow_lt_pow_left₀ hx nn (by decide : (2:ℕ) ≠ 0)
    rw [sq_abs] at lt
    linarith

theorem common_disk [Fintype I] (f : I → C(ℝ, ℝ)) {B : ℝ} (b : 0 < B) :
    ∃ R : ℝ, 0 < R ∧ ∃ c : I → Chord R, ∀ i, (c i).fn = extend B (f i) ∧ B+1 < (c i).d := by
  have l : 0 < B+1 := by linarith
  obtain ⟨R,p,h⟩ := radius (fun i => extend B (f i)) l
  choose c hc using fun i => clip _ l (h i) (fun _ hx => tails (f i) b hx)
  exact ⟨R,p,c,hc⟩

end MRCN.Split.Pseudolinear.Disk
