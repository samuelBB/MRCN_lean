import MRCN.PowerBox
set_option autoImplicit false
noncomputable section
namespace MRCN.Sample
open Finset
variable {U E : Type} [Fintype U] [DecidableEq U] {z : U → ℝ}
  {C D a b : ℝ} {k l : ℕ}

/-- An integral polynomial at z, after multiplication by any monomial
that fits within the degree cutoff. Bounds each grouped coefficient. -/
def Rep (z : U → ℝ) (k : ℕ) (C a : ℝ) :=
  ∀ m : U → ℕ, deg m + k ≤ cutoff U →
    ∃ c : Basis U → ℤ, (∀ j, |(c j:ℝ)| ≤ C) ∧ (∀ j, deg j.val > deg m + k → c j = 0) ∧
      ∑ j, (c j:ℝ)*mon z j.val = mon z m*a

theorem Rep.one : Rep z k 1 1 := by
  intro m h
  let u : Basis U := ⟨m,(mem_powers _).mpr (by omega)⟩
  refine ⟨fun j => if j = u then 1 else 0,?_,?_,?_⟩
  · intro j;dsimp;split <;> norm_num
  · intro j e
    exact if_neg (by intro f;subst j;change deg m > deg m + k at e;omega)
  · simp [u]

theorem Rep.zero (p : 0 ≤ C) : Rep z k C 0 := by
  intro m h
  exact ⟨fun _ => 0,by simpa using fun _ : Basis U => p,fun _ _ => rfl,by simp⟩

theorem Rep.add (a' : Rep z k C a) (b' : Rep z k D b) : Rep z k (C+D) (a+b) := by
  intro m h
  obtain ⟨f,u,v,w⟩ := a' m h
  obtain ⟨g,r,s,t⟩ := b' m h
  refine ⟨fun i => f i+g i,fun i => ?_,fun i e => by simp [v i e,s i e],?_⟩
  · rw [Int.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (u i) (r i))
  · simp only [Int.cast_add,add_mul,sum_add_distrib,w,t,mul_add]

theorem Rep.neg (a' : Rep z k C a) : Rep z k C (-a) := by
  intro m h
  obtain ⟨f,u,v,w⟩ := a' m h
  exact ⟨fun i => -f i,by simpa using u,fun i e => by simp [v i e],by simp only [Int.cast_neg,neg_mul,sum_neg_distrib,w,mul_neg]⟩

theorem Rep.sub (a' : Rep z k C a) (b' : Rep z k D b) : Rep z k (C+D) (a-b) := by
  rw [sub_eq_add_neg];exact a'.add b'.neg

theorem Rep.coord (i : U) (a' : Rep z k C a) : Rep z (k+1) C (a*z i) := by
  intro m h
  obtain ⟨f,u,v,w⟩ := a' (m+spike i 1) (by rw [plus,one_deg];omega)
  refine ⟨f,u,?_,?_⟩
  · intro j e
    exact v j (by rw [plus,one_deg];omega)
  · rw [w,times,one_mon,pow_one,mul_right_comm,mul_assoc]

theorem Rep.weaken (e : k ≤ l) (a' : Rep z k C a) : Rep z l C a := by
  intro m h
  obtain ⟨f,u,v,w⟩ := a' m (by omega)
  exact ⟨f,u,fun i t => v i (by omega),w⟩

theorem Rep.sum [Fintype E] {f : E → ℝ} (h : ∀ i, Rep z k C (f i)) :
    Rep z k (Fintype.card E*C) (∑ i, f i) := by
  intro m e
  choose g u v w using fun i => h i m e
  refine ⟨fun j => ∑ i, g i j,?_,?_,?_⟩
  · intro j
    rw [Int.cast_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    simpa using (sum_le_sum (s:=univ) fun i _ => u i j)
  · exact fun j a => sum_eq_zero (fun i _ => v i j a)
  · simp only [Int.cast_sum,sum_mul]
    rw [sum_comm,mul_sum]
    exact sum_congr rfl fun i _ => w i
end MRCN.Sample
