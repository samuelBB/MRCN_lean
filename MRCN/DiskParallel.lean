import MRCN.DiskBoundary

/-! # Completing parallel classes outside a protected strip
One simultaneous interpolation reverses the left order on the far right.
The only new meetings are between formerly disjoint graphs.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk

variable {f g : C(ℝ, ℝ)} {B z s : ℝ}

def Compatible (f g : C(ℝ, ℝ)) : Prop :=
  (∃ z s, Exchange f g z s) ∨ (∀ x, f x < g x) ∨ (∀ x, g x < f x)

private def blend (B x : ℝ) := min 1 (max 0 (x-B))

def reverseTail (B : ℝ) (f : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  ⟨fun x => (1 - blend B x) * f (min B (max (-B) x)) - blend B x * f (-B),
    by unfold blend; fun_prop⟩

private theorem before (f : C(ℝ, ℝ)) {x : ℝ} (b : 0 < B) (u : x ≤ B) :
    reverseTail B f x = f (max (-B) x) := by
  have h : max (-B) x ≤ B := max_le (by linarith) u
  simp [reverseTail,blend,min_eq_right h,max_eq_left (sub_nonpos.mpr u)]

theorem reverseTail_fixed (f : C(ℝ, ℝ)) {x : ℝ} (b : 0 < B) (h : |x| ≤ B) :
    reverseTail B f x = f x := by
  rw [before f b (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]

private theorem after (f : C(ℝ, ℝ)) {x : ℝ} (u : B ≤ x) :
    reverseTail B f x = (1 - blend B x) * f B - blend B x * f (-B) := by
  simp only [reverseTail,ContinuousMap.coe_mk,min_eq_left (u.trans (le_max_right (-B) x))]

theorem Exchange.reverseTail_strip (h : Exchange f g z s) (hz : |z| < B) :
    Exchange (reverseTail B f) (reverseTail B g) z s := by
  have b := (abs_nonneg z).trans_lt hz
  obtain ⟨l,u⟩ := abs_lt.mp hz
  constructor
  · rw [reverseTail_fixed f b hz.le,reverseTail_fixed g b hz.le,h.meet]
  · intro x hx
    rw [before f b (hx.trans u).le,before g b (hx.trans u).le]
    exact h.left _ (max_lt l hx)
  · intro x hx
    rcases le_or_gt x B with a|a
    · have w := abs_le.mpr ⟨(l.trans hx).le,a⟩
      rw [reverseTail_fixed f b w,reverseTail_fixed g b w]
      exact h.right _ hx
    rw [after f a.le,after g a.le]
    have p : 0 < blend B x := lt_min zero_lt_one (lt_max_of_lt_right (sub_pos.mpr a))
    have q : 0 ≤ 1 - blend B x := sub_nonneg.mpr (min_le_left _ _)
    linear_combination (mul_nonneg q (h.right _ u).le) +
      (mul_neg_of_pos_of_neg p (h.left _ l))

private theorem root {U V : ℝ} (u : U < 0) (v : 0 < V) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (1-t)*U + t*V = 0 := by
  have p := sub_pos.mpr (u.trans v)
  refine ⟨-U/(V-U),div_pos (neg_pos.mpr u) p,(div_lt_one p).mpr (by linarith),?_⟩
  field_simp
  ring

theorem reverseTail_ordered (b : 0 < B) (h : ∀ x, s * (g x - f x) < 0) :
    ∃ z, B < z ∧ z < B+1 ∧ Exchange (reverseTail B f) (reverseTail B g) z s := by
  let U := s * (g B - f B)
  let V := -(s * (g (-B) - f (-B)))
  have u : U < 0 := h B
  have v : 0 < V := neg_pos.mpr (h _)
  obtain ⟨t,p,q,e⟩ := root u v
  have r := sub_pos.mpr (u.trans v)
  have eq (x : ℝ) (a : B ≤ x) :
      s * (reverseTail B g x - reverseTail B f x) = (blend B x-t)*(V-U) := by
    rw [after f a,after g a]
    dsimp [U,V] at e ⊢
    linear_combination e
  refine ⟨B+t,by linarith,by linarith,?_,?_,?_⟩
  · have m := eq (B+t) (by linarith)
    have a : blend B (B+t) = t := by simp [blend,max_eq_right p.le,min_eq_right q.le]
    rw [a,sub_self,zero_mul] at m
    exact (sub_eq_zero.mp ((mul_eq_zero.mp m).resolve_left
      (left_ne_zero_of_mul (h B).ne))).symm
  · intro x hx
    rcases le_total x B with a|a
    · rw [before f b a,before g b a]
      exact h _
    rw [eq x a]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr
      (lt_of_le_of_lt (min_le_right _ _) (max_lt p (by linarith)))) r
  · intro x hx
    rw [eq x (by linarith)]
    exact mul_pos (sub_pos.mpr (lt_min q (lt_max_of_lt_right (by linarith)))) r

/-- Regression for the constant pair. The symmetric extension alone
identifies both far tails. -/
theorem constant_pair (b : 0 < B) :
    let f := ContinuousMap.const ℝ (0 : ℝ)
    let g := ContinuousMap.const ℝ (1 : ℝ)
    (∃ z, B < z ∧ z < B+1 ∧ Exchange (reverseTail B f) (reverseTail B g) z (-1)) ∧
    ∀ x, B+1 ≤ x → extend B f x = extend B g x ∧ extend B f (-x) = extend B g (-x) := by
  intro f g
  refine ⟨reverseTail_ordered b (by intro x; simp [f,g]),fun x hx => ?_⟩
  rw [(tails f b hx).1,(tails g b hx).1,(tails f b hx).2,(tails g b hx).2]
  simp [f,g]

private theorem complete_pair (b : 0 < B) (h : Compatible f g)
    (boundMeet : ∀ x, f x = g x → |x| < B) :
    ∃ z s, |z| < B+1 ∧ Exchange (reverseTail B f) (reverseTail B g) z s := by
  have step (s : ℝ) (a : ∀ x, s * (g x - f x) < 0) :
      ∃ z, |z| < B+1 ∧ Exchange (reverseTail B f) (reverseTail B g) z s := by
    obtain ⟨z,l,u,e⟩ := reverseTail_ordered b a
    exact ⟨z,by rwa [abs_of_pos (b.trans l)],e⟩
  rcases h with ⟨z,s,e⟩|lt|gt
  · have a := boundMeet z e.meet
    exact ⟨z,s,a.trans (lt_add_one _),e.reverseTail_strip a⟩
  · obtain ⟨z,a,e⟩ := step (-1) (fun x => by simpa using lt x)
    exact ⟨z,-1,a,e⟩
  · obtain ⟨z,a,e⟩ := step 1 (fun x => by simpa using gt x)
    exact ⟨z,1,a,e⟩

theorem simultaneous {I X : Type} [Fintype I] [Fintype X] (F : I → C(ℝ, ℝ))
    (v : X → ℝ) (h : ∀ i j, i ≠ j → Compatible (F i) (F j)) :
    ∃ B : ℝ, 0 < B ∧ (∀ a, |v a| < B) ∧
      (∀ i j, i ≠ j → ∀ x, F i x = F j x → |x| < B) ∧
      ∀ i j, i ≠ j → ∃ z s, |z| < B+1 ∧ Exchange (reverseTail B (F i))
        (reverseTail B (F j)) z s := by
  have single (i j : I) : ∃ z : ℝ, i ≠ j → ∀ x, F i x = F j x → x = z := by
    by_cases ne : i = j
    · exact ⟨0,fun bad => (bad ne).elim⟩
    rcases h i j ne with ⟨z,s,e⟩|lt|gt
    · exact ⟨z,fun _ _ => e.unique⟩
    · exact ⟨0,fun _ x eq => ((lt x).ne eq).elim⟩
    · exact ⟨0,fun _ x eq => ((gt x).ne' eq).elim⟩
  choose z hz using single
  obtain ⟨B,b,w⟩ := bound (Sum.elim v (fun p : I × I => z p.1 p.2))
  have m (i j : I) (ne : i ≠ j) (x : ℝ) (eq : F i x = F j x) : |x| < B := by
    rw [hz i j ne x eq]
    exact w (.inr (i,j))
  exact ⟨B,b,fun a => w (.inl a),m,fun i j ne => complete_pair b (h i j ne) (m i j ne)⟩

end MRCN.Split.Pseudolinear.Disk
