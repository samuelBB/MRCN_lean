import MRCN.Strip
set_option autoImplicit false
noncomputable section
namespace MRCN.Strip
def Large (P : ℝ → Prop) := ∃ B, ∀ t : ℝ, B < t → P t

theorem allLarge {ι : Type} [Fintype ι] {P : ι → ℝ → Prop}
    (h : ∀ i, Large (P i)) : Large (fun t => ∀ i, P i t) := by
  choose b hb using h
  let s := ∑ i, |b i|
  refine ⟨s,fun t ht i => hb i t (lt_of_le_of_lt ?_ ht)⟩
  exact (le_abs_self _).trans (summand (fun j => |b j|) (fun _ => abs_nonneg _)
    (Finset.mem_univ i))

theorem both {P Q : ℝ → Prop} (h : Large P) (k : Large Q) :
    Large (fun t => P t ∧ Q t) := by
  obtain ⟨a,h⟩ := h; obtain ⟨b,k⟩ := k
  exact ⟨max a b,fun t ht => ⟨h t ((le_max_left _ _).trans_lt ht),
                                   k t ((le_max_right _ _).trans_lt ht)⟩⟩

theorem pick {P : ℝ → Prop} (h : Large P) : ∃ t, 0 < t ∧ P t := by
  obtain ⟨a,ha⟩ := h
  exact ⟨max a 0 + 1,by linarith [le_max_right a 0],ha _ (by linarith [le_max_left a 0])⟩

theorem dominate {u : ℝ} (hu : 0 < u) (b : ℝ) :
    Large (fun t => b < t*u) := ⟨b/u, fun _ h => (div_lt_iff₀ hu).mp h⟩

def rank {k : ℕ} : Ix k → ℕ
  | .inl true => k+2
  | .inl false => 1
  | .inr i => i.val+2

theorem rank_bounds {k : ℕ} (i : Ix k) : 1 ≤ rank i ∧ rank i ≤ k+2 := by
  rcases i with (_|_)|i <;> simp [rank]

theorem rank_inj {k : ℕ} : Function.Injective (@rank k) := by
  rintro ((_ | _) | x) ((_ | _) | y) e <;> simp [rank] at * <;> try omega

def offset {k : ℕ} (ε : ℝ) (i : Ix k) := ε * ((rank i:ℝ)/(k+3))

variable {k : ℕ} {ε : ℝ}
theorem off_range (hε : 0 < ε) (i : Ix k) : 0 < offset ε i ∧ offset ε i < ε := by
  have hk : (0:ℝ) < k+3 := by positivity
  have hi : (0:ℝ) < rank i := by exact_mod_cast (rank_bounds i).1
  have hj : (rank i:ℝ) ≤ k+2 := by exact_mod_cast (rank_bounds i).2
  exact ⟨mul_pos hε (div_pos hi hk),mul_lt_of_lt_one_right hε
    ((div_lt_one hk).mpr (by linarith))⟩

theorem off_lt (hε : 0 < ε) {i j : Ix k} (h : rank i < rank j) : offset ε i < offset ε j :=
  mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (Nat.cast_lt.mpr h) (by positivity)) hε

theorem off_inj (hε : 0 < ε) {i j : Ix k} (h : i ≠ j) : offset ε i ≠ offset ε j := by
  rcases lt_or_gt_of_ne (show rank i ≠ rank j from fun e => h (rank_inj e)) with e|e
  · exact (off_lt hε e).ne
  · exact (off_lt hε e).ne'

/-- Every witness is kept off every join, even when its original residual
was zero at an unspecified position. -/
theorem keepSide (a b J : ℝ) (p : Pt) {x y ε : ℝ}
    (hx : 0 < x) (he : x < ε) (hy : 0 < y) (hf : y < ε)
    (g : p.2 < a*p.1+b → ε < a*p.1+b-p.2) :
    Large (fun T =>
      let d := det (-T,-T*a+b-J-x) (T,T*a+b+J-y) p
      if p.2 < a*p.1+b then d < 0 else 0 < d) := by
  have eq (T : ℝ) : det (-T,-T*a+b-J-x) (T,T*a+b+J-y) p =
      T*(2*(p.2-a*p.1-b)+x+y) + (y-x-2*J)*p.1 := by
    simp [det,join,Form.val];ring
  by_cases hc : p.2 < a*p.1 + b
  · have hg : 0 < -(2*(p.2-a*p.1-b)+x+y) := by linarith [g hc]
    obtain ⟨K,hK⟩ := dominate hg ((y-x-2*J)*p.1)
    refine ⟨K,fun T h => ?_⟩
    simp only [eq,if_pos hc]; linarith [hK T h]
  · have hg : 0 < 2*(p.2-a*p.1-b)+x+y := by linarith
    obtain ⟨K,hK⟩ := dominate hg (-((y-x-2*J)*p.1))
    refine ⟨K,fun T h => ?_⟩
    simp only [eq,if_neg hc]; linarith [hK T h]

theorem eventually_far (a b c : ℝ) (alt : a ≠ 0 ∨ c < |b|) :
    Large (fun t => c < |t*a+b|) := by
  rcases lt_trichotomy a 0 with ha|ha|ha
  · obtain ⟨K,hK⟩ := dominate (neg_pos.mpr ha) (c+b)
    exact ⟨K,fun t h => lt_of_lt_of_le (by linarith [hK t h]) (neg_le_abs _)⟩
  · exact ⟨0,fun t _ => by simpa [ha] using alt.resolve_left (not_not.mpr ha)⟩
  · obtain ⟨K,hK⟩ := dominate ha (c-b)
    exact ⟨K,fun t h => lt_of_lt_of_le (by linarith [hK t h]) (le_abs_self _)⟩

theorem farCross {a b J a' b' J' x y x' y' T : ℝ} (ht : 0 < T)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1)
    (hx' : 0 < x' ∧ x' < 1) (hy' : 0 < y' ∧ y' < 1)
    (far : |b'-b|+1 < |T*(a'-a)+(J'-J)|) :
    Cross (-T,-T*a+b-J-x) (T,T*a+b+J-y) (-T,-T*a'+b'-J'-x') (T,T*a'+b'+J'-y') := by
  apply (cross_iff ht (by constructor <;> rfl) (by constructor <;> rfl)).mpr
  dsimp only
  have lo := le_abs_self (b'-b)
  have hi := neg_le_abs (b'-b)
  rcases lt_or_ge (T*(a'-a)+(J'-J)) 0 with e|e
  · rw [abs_of_neg e] at far
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  · rw [abs_of_nonneg e] at far
    exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
end MRCN.Strip
