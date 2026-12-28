import MRCN.IncidenceTests

set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace MRCN.Incidence
open Record

private theorem opposed_coefficient {u v : ℝ} (cross : u*v < 0) {b c : Bool}
    (ne : b ≠ c) : ∃ t : ℝ, Strict b (t*u) ∧ Strict c (t*v) := by
  have hu := mul_self_pos.mpr (nonzero_end cross)
  cases b <;> cases c
  · contradiction
  · exact ⟨-u, by simpa [Strict,neg_mul] using neg_neg_of_pos hu,
      by simpa [Strict,neg_mul] using neg_pos.mpr cross⟩
  · exact ⟨u, hu, cross⟩
  · contradiction

private theorem strict_ne_zero {b : Bool} {x : ℝ} (h : Strict b x) : x ≠ 0 := by
  cases b
  · exact ne_of_lt h
  · exact ne_of_gt h

private theorem strict_add {b : Bool} {x t : ℝ} (h : Strict b x) (small : |t| < |x|) :
    Strict b (x+t) := by
  have ht := abs_lt.mp small
  cases b
  · have hx : x < 0 := h
    rw [abs_of_neg hx] at ht
    change x+t < 0
    linarith only [ht.2]
  · have hx : 0 < x := h
    rw [abs_of_pos hx] at ht
    change 0 < x+t
    linarith only [ht.1]

private theorem small_bias {x y : ℝ} {b c : Bool} (p : Strict b x) (q : Strict c y)
    (sgn : Bool) : ∃ t : ℝ, Strict sgn t ∧ Strict b (x+t) ∧ Strict c (y+t) := by
  let δ := min |x| |y| / 2
  have hd : 0 < δ := div_pos (lt_min (abs_pos.mpr (strict_ne_zero p))
    (abs_pos.mpr (strict_ne_zero q))) (by norm_num)
  let t := if sgn then δ else -δ
  have st : Strict sgn t := by cases sgn <;> simp [Strict,t,hd]
  have habs : |t| = δ := by cases sgn <;> simp [t,abs_of_pos hd]
  have half : δ < min |x| |y| := by dsimp [δ] at hd ⊢; linarith
  exact ⟨t,st,strict_add p (by rw [habs]; exact half.trans_le (min_le_left _ _)),
    strict_add q (by rw [habs]; exact half.trans_le (min_le_right _ _))⟩

private theorem separator_values {u v w x : ℝ} (hu : u*v < 0) (hw : w*x < 0)
    (s : Fin 4 → Bool) (hs : ¬ Excl s) :
    ∃ a b c : ℝ, Strict (s 0) (a*u+c) ∧ Strict (s 1) (a*v+c) ∧
      Strict (s 2) (b*w+c) ∧ Strict (s 3) (b*x+c) := by
  by_cases p : s 0 = s 1
  · have q : s 2 ≠ s 3 := fun eq => hs ⟨p,eq⟩
    obtain ⟨b,h₂,h₃⟩ := opposed_coefficient hw q
    obtain ⟨c,hc,h₂',h₃'⟩ := small_bias h₂ h₃ (s 0)
    exact ⟨0,b,c,by simpa using hc,by simpa [← p] using hc,h₂',h₃'⟩
  · obtain ⟨a,h₀,h₁⟩ := opposed_coefficient hu p
    by_cases q : s 2 = s 3
    · obtain ⟨c,hc,h₀',h₁'⟩ := small_bias h₀ h₁ (s 2)
      exact ⟨a,0,c,h₀',h₁',by simpa using hc,by simpa [← q] using hc⟩
    · obtain ⟨b,h₂,h₃⟩ := opposed_coefficient hw q
      exact ⟨a,b,0,by simpa using h₀,by simpa using h₁,by simpa using h₂,by simpa using h₃⟩

private def affineCombination (a b c : ℝ) (f g : Form) : Form :=
  ⟨a*f.a+b*g.a, a*f.b+b*g.b, a*f.c+b*g.c+c⟩

private theorem affineCombination_val (a b c : ℝ) (f g : Form) (x : Pt) :
    (affineCombination a b c f g).val x = a*f.val x + b*g.val x + c := by
  simp only [affineCombination,Form.val]
  ring

theorem crosses_separates {p : Fin 4 → Pt} (cross : Cross (p 0) (p 1) (p 2) (p 3))
    (s : Fin 4 → Bool) (hs : ¬ Excl s) :
    ∃ f : Form, Source.Genuine f ∧ ∀ k, Strict (s k) (f.val (p k)) := by
  obtain ⟨a,b,c,h₀,h₁,h₂,h₃⟩ := separator_values cross.2 cross.1 s hs
  let f := affineCombination a b c (join (p 2) (p 3)) (join (p 0) (p 1))
  have h (k : Fin 4) : Strict (s k) (f.val (p k)) := by
    rw [show f.val (p k) = a*det (p 2) (p 3) (p k) + b*det (p 0) (p 1) (p k) + c
      from affineCombination_val _ _ _ _ _ _]
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk with rfl | rfl | rfl | rfl
    · simpa only [det_self,mul_zero,add_zero] using h₀
    · simpa only [det_self',mul_zero,add_zero] using h₁
    · simpa only [det_self,mul_zero,zero_add] using h₂
    · simpa only [det_self',mul_zero,zero_add] using h₃
  refine ⟨f,?_ ,h⟩
  by_contra! flat
  have equal (i j : Fin 4) : f.val (p i) = f.val (p j) := by
    unfold Source.Genuine at flat
    push_neg at flat
    simp [Form.val,flat.1,flat.2]
  have equal_sign (i j : Fin 4) : s i = s j := by
    have u := h i
    have v := h j
    rw [equal i j] at u
    cases hi : s i <;> cases hj : s j <;> simp [hi,hj,Strict] at u v ⊢ <;> linarith
  exact hs ⟨equal_sign 0 1,equal_sign 2 3⟩

end MRCN.Incidence
