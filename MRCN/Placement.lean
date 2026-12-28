import MRCN.Scale
import MRCN.Affine
set_option autoImplicit false
noncomputable section
namespace MRCN.Strip
variable {I V : Type} [Fintype I] [Fintype V] (W : I → Row V) (p m : V)
open Obstruction
omit [Fintype I] [Fintype V] in
theorem alignRows [Nonempty I] (valid : ∀ i, Valid (W i) p m)
    {z : V → Pt} (fit : Realizes W z) :
    ∃ (w : V → Pt) (a b : I → ℝ), ∀ i v, v ∈ (W i).R →
      if (W i).pos v then a i*(w v).1+b i < (w v).2 else (w v).2 < a i*(w v).1+b i := by
  obtain ⟨F,h⟩ := fit
  have hp (i) : 0 < (F i).val (z p) := by
    simpa [(valid i).2.2.1] using h i p (valid i).1
  have hn (i) : (F i).val (z m) < 0 := by
    simpa [(valid i).2.2.2] using h i m (valid i).2.1
  have he : z p ≠ z m := by
    obtain ⟨i⟩ := ‹Nonempty I›
    intro e
    have s := hp i
    rw [e] at s
    exact (hn i).not_gt s
  obtain ⟨X,Y,ha⟩ := verticalize he
  choose a b hform using fun i => ha (F i) (hn i) (hp i)
  refine ⟨fun v => (X (z v),Y (z v)),a,b,?_⟩
  intro i v hv
  have s := h i v hv
  have c := sub_pos.mpr ((hn i).trans (hp i))
  split
  · exact fromPos c (hform i (z v)) (by rwa [if_pos ‹_›] at s)
  · exact fromNeg c (hform i (z v)) (by rwa [if_neg ‹_›] at s)

theorem chooseSmall (w : V → Pt) (a b : I → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ i v, (w v).2 < a i*(w v).1+b i →
      ε < a i*(w v).1+b i-(w v).2 := by
  have h : Large (fun t => ∀ i v, 1/(a i*(w v).1+b i-(w v).2) < t) :=
    allLarge fun i => allLarge fun v => ⟨_,fun _ ht => ht⟩
  obtain ⟨e,he,he',h⟩ := pick (both (P:=fun t => 1 < t) ⟨1,fun _ ht => ht⟩ h)
  refine ⟨1/e,by positivity,(div_lt_one he).mpr he',?_⟩
  intro i v hv
  exact (one_div_lt he (sub_pos.mpr hv)).mpr (h i v)

theorem jitter (b : I → ℝ) : ∃ J : I → ℝ, ∀ i j, i ≠ j → |b j-b i|+1 < |J j-J i| := by
  have h : Large (fun t => ∀ i j, |b j-b i|+1 < t) :=
    allLarge fun i => allLarge fun j => ⟨_,fun _ ht => ht⟩
  obtain ⟨N,hN,h⟩ := pick h
  let f := Fintype.equivFin I
  refine ⟨fun i => N*(f i).val,?_⟩
  intro i j hij
  have ne : (f i).val ≠ (f j).val := fun e => hij (f.injective (Fin.ext e))
  apply lt_of_lt_of_le (h i j)
  rcases lt_or_gt_of_ne ne with lt|lt
  · have r : ((f i).val:ℝ)+1 ≤ (f j).val := by exact_mod_cast Nat.succ_le_of_lt lt
    exact le_trans (by linarith [mul_le_mul_of_nonneg_left r hN.le]) (le_abs_self _)
  · have r : ((f j).val:ℝ)+1 ≤ (f i).val := by exact_mod_cast Nat.succ_le_of_lt lt
    exact le_trans (by linarith [mul_le_mul_of_nonneg_left r hN.le]) (neg_le_abs _)

def place (U : Row V) (a b J ε T : ℝ) : Row V :=
  {U with A := fun i => (-T,-T*a+b-J-offset ε i), B := fun i => (T,T*a+b+J-offset ε i)}

theorem outer {k : ℕ} {ε : ℝ} (he : 0 < ε) (x : ℝ) (b : Bool)
    (i : Ix k) (h : i ≠ .inl b) :
    if b then x-offset ε (Sum.inl (α:=Bool) (β:=Fin k) b) < x-offset ε i
         else x-offset ε i < x-offset ε (Sum.inl (α:=Bool) (β:=Fin k) b) := by
  have ne : rank i ≠ rank (.inl (β:=Fin k) b) := fun e => h (rank_inj e)
  have r := rank_bounds i
  cases b
  · change rank i ≠ 1 at ne
    exact sub_lt_sub_left (off_lt he (by change 1 < rank i; omega)) x
  · change rank i ≠ k+2 at ne
    exact sub_lt_sub_left (off_lt he (by change rank i < k+2; omega)) x

theorem spread (a b : I → ℝ) : ∃ J : I → ℝ, Large fun T => ∀ i j, i ≠ j →
    |b j-b i|+1 < |T*(a j-a i)+(J j-J i)| := by
  obtain ⟨J,hj⟩ := jitter b
  refine ⟨J,allLarge fun i => allLarge fun j => ?_⟩
  by_cases e : i = j
  · exact ⟨0, fun _ _ ne => (ne e).elim⟩
  obtain ⟨K,hK⟩ := eventually_far (a j-a i) (J j-J i) (|b j-b i|+1) (Or.inr (hj i j e))
  exact ⟨K,fun t h _ => hK t h⟩

abbrev relabel (A B : ∀ i, Ix (W i).k → Pt) (i : I) := {W i with A := A i, B := B i}

theorem construct [Nonempty I] (valid : ∀ i, Valid (W i) p m) {z : V → Pt}
    (fit : Realizes W z) :
    ∃ (A B : ∀ i, Ix (W i).k → Pt) (w : V → Pt),
      target W ≤ score (relabel W A B) w p m := by
  obtain ⟨w,a,b,hs⟩ := alignRows W p m valid fit
  obtain ⟨ε,he,he',hgap⟩ := chooseSmall w a b
  obtain ⟨J,hfar⟩ := spread a b
  let U := fun T i => place (W i) (a i) (b i) (J i) ε T
  have hd : Large (fun T => ∀ i (u v : Ix (W i).k) t,
      let d := det ((U T i).A u) ((U T i).B v) (w t)
      if (w t).2 < a i*(w t).1+b i then d < 0 else 0 < d) := by
    refine allLarge fun i => allLarge fun u => allLarge fun v => allLarge fun t => ?_
    exact keepSide (a i) (b i) (J i) (w t) (off_range he u).1 (off_range he u).2
      (off_range he v).1 (off_range he v).2 (hgap i t)
  have hi : Large (fun T => ∀ v, inside T (w v)) :=
    allLarge fun v => ⟨|(w v).1|,fun _ h => abs_lt.mp h⟩
  obtain ⟨T,ht,hf,hz,hd⟩ := pick (both hfar (both hi hd))
  refine ⟨fun i => (U T i).A,fun i => (U T i).B,w,?_⟩
  apply attainment w (U T) ht _ _ _ p m valid
  · intro i
    refine ⟨fun _ _ => ⟨rfl,rfl⟩,?_,?_,fun v _ => hz v,?_,?_,?_⟩
    · intro u v ne e
      exact off_inj he ne (sub_right_inj.mp e)
    · intro u v ne e
      exact off_inj he ne (sub_right_inj.mp e)
    · intro u v t hv
      have d := hd i u v t
      have s := hs i t hv
      change (if (W i).pos t then _ else _)
      dsimp only at d
      split
      · rw [if_pos ‹_›] at s
        rwa [if_neg s.not_gt] at d
      · rw [if_neg ‹_›] at s
        rwa [if_pos s] at d
    · exact fun t _ u ne => outer he (-T*a i+b i-J i) ((W i).pos t) u ne
    · exact fun t _ u ne => outer he (T*a i+b i+J i) ((W i).pos t) u ne
  · intro i u v t
    have d := hd i u v t
    dsimp only at d
    split at d
    · exact d.ne
    · exact d.ne'
  · have rng {k : ℕ} (u : Ix k) : 0 < offset ε u ∧ offset ε u < 1 :=
      ⟨(off_range he u).1, (off_range he u).2.trans he'⟩
    exact fun i j ne u v x y => farCross ht (rng u) (rng v) (rng x) (rng y) (hf i j ne)

theorem dense_iff [Nonempty I] (valid : ∀ i, Valid (W i) p m)
    (hq : ∀ i, ((W i).k:ℝ) = 2*readers W + 1) :
    (∃ z, Realizes W z) ↔ ∃ (A B : ∀ i, Ix (W i).k → Pt) (w : V → Pt),
      target W ≤ score (relabel W A B) w p m := by
  constructor
  · rintro ⟨z,h⟩
    exact construct W p m valid h
  · rintro ⟨A,B,w,h⟩
    exact ⟨w,dense_sound (relabel W A B) w p m valid hq h⟩
end MRCN.Strip
