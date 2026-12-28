import MRCN.CutDirection

set_option autoImplicit false
noncomputable section
namespace MRCN.Split.Ascent
open Finset

structure Rows (X : Type) where
  dim : ℕ
  row : X → Fin dim → ℚ
  unit : ∀ i, ∑ k, (row i k)^2 = 1

variable {X I : Type} [Fintype I] (G : I → Pair X)

def gram (v : Rows X) (e : Pair X) := ∑ k, v.row e.1 k * v.row e.2 k

theorem gram_bound (v : Rows X) (e : Pair X) : |gram v e| ≤ 1 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (v.row e.1) (v.row e.2)
  rw [v.unit,v.unit] at h
  unfold gram
  rw [abs_le]
  constructor <;> nlinarith

def scoreV (v : Rows X) := ∑ i, (1 - gram v (G i))/2

def rot (t : ℚ) := (1-t^2)/(1+t^2)
def extra (t : ℚ) := 2*t/(1+t^2)

def grow (v : Rows X) (h : ℚ) (x : X → ℚ) : Rows X where
  dim := v.dim+1
  row i := Fin.cons (extra (h*x i)) (fun k => rot (h*x i) * v.row i k)
  unit i := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,mul_pow,← mul_sum,v.unit]
    unfold rot extra
    field_simp
    <;> ring

def term (g x y : ℚ) := (x^2+y^2)*g-2*x*y

theorem edge_gain (v : Rows X) (h : ℚ) (x : X → ℚ) (e : Pair X) :
    (1 - gram (grow v h x) e)/2 - (1 - gram v e)/2 =
    h^2 * term (gram v e) (x e.1) (x e.2) /
      ((1+(h*x e.1)^2)*(1+(h*x e.2)^2)) := by
  have eq : gram (grow v h x) e = extra (h*x e.1) * extra (h*x e.2) +
      (rot (h*x e.1)*rot (h*x e.2))*gram v e := by
    unfold gram
    simp only [grow,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  rw [eq]
  unfold term rot extra
  field_simp
  <;> ring

theorem loss (h g a b : ℚ) (hs : h ≤ 1) (hp : 0 < h)
    (bg : |g| ≤ 1) (ba : |a| ≤ 1) (bb : |b| ≤ 1) :
    h^2 * term g a b - 12*h^4 ≤
      h^2 * term g a b / ((1+(h*a)^2)*(1+(h*b)^2)) := by
  have ax : a^2 ≤ 1 := by nlinarith [sq_abs a,abs_nonneg a]
  have bx : b^2 ≤ 1 := by nlinarith [sq_abs b,abs_nonneg b]
  have te : term g a b ≤ 4 := by
    unfold term
    nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp bg).2
      (show 0 ≤ a^2+b^2 by positivity),sq_nonneg (a+b)]
  let D := (1+(h*a)^2)*(1+(h*b)^2)
  have d : 1 ≤ D := one_le_mul_of_one_le_of_one_le (by nlinarith) (by nlinarith)
  have du : D-1 ≤ 3*h^2 := by
    have upper : D ≤ (1+h^2)*(1+h^2) := by
      unfold D
      simp only [mul_pow]
      gcongr <;> nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (show h^2 ≤ 1 by nlinarith) (sq_nonneg h)]
  rw [le_div_iff₀ (show 0 < D by linarith)]
  have bound := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right te
    (show 0 ≤ D-1 by linarith)) (sq_nonneg h)
  change (_ : ℚ) * D ≤ _
  nlinarith only [bound,mul_le_mul_of_nonneg_left du (sq_nonneg h),
    mul_le_mul_of_nonneg_left d (show 0 ≤ h^4 by positivity)]

variable [Fintype X]
def entry (i j : X) : Form X :=
  (LinearMap.proj i : (X → ℚ) →ₗ[ℚ] ℚ).smulRight (LinearMap.proj j)

def test (v : Rows X) (h : ℚ) : Form X :=
  (∑ i, let e := G i
        gram v e • (entry e.1 e.1 + entry e.2 e.2) - entry e.1 e.2 - entry e.2 e.1) -
  (4*(Fintype.card I : ℚ)*h) • ∑ j : X, entry j j

theorem eval_test (v : Rows X) (h : ℚ) (x y : X → ℚ) :
    test G v h x y = (∑ i, let e := G i
      gram v e * (x e.1*y e.1+x e.2*y e.2) - x e.1*y e.2 - x e.2*y e.1) -
        4*(Fintype.card I : ℚ)*h * ∑ j, x j*y j := by
  simp [test,entry,LinearMap.sum_apply,mul_add]

theorem self_test (v : Rows X) (h : ℚ) (x : X → ℚ) :
    test G v h x x = (∑ i, term (gram v (G i)) (x (G i).1) (x (G i).2)) -
        4*(Fintype.card I : ℚ)*h * ∑ j, (x j)^2 := by
  rw [eval_test]
  simp only [sq]
  congr 1
  exact sum_congr rfl fun i _ => by dsimp [term]; ring


variable [DecidableEq X]
def basis (i j : X) : ℚ := if i = j then 1 else 0

def direction (v : Rows X) (h : ℚ) :=
  pivot (test G v h) (univ : Finset X).toList basis

def sign (c : X → Bool) (i : X) : ℚ := if c i then 1 else -1

theorem stopped (v : Rows X) (h : ℚ) (stop : direction G v h = none) (c : X → Bool) :
    (cut G c : ℚ) ≤ scoreV G v + (Fintype.card I : ℚ)*h*Fintype.card X := by
  have sym : ∀ x y, test G v h x y = test G v h y x := by
    intro x y
    rw [eval_test,eval_test]
    congr 1
    · exact sum_congr rfl fun i _ => by dsimp; ring
    · congr 1
      exact sum_congr rfl fun i _ => mul_comm _ _
  have p := pivot_none (test G v h) sym univ.toList basis (nodup_toList _) (sign c) stop
  have e : (∑ i ∈ (univ : Finset X).toList.toFinset, sign c i • basis i) = sign c := by
    ext j
    simp [sum_apply,basis]
  dsimp only at p
  rw [e,self_test] at p
  have sg : ∀ j, (sign c j)^2 = 1 := by intro j; simp [sign]
  have eq : (∑ i, term (gram v (G i)) (sign c (G i).1) (sign c (G i).2)) =
      4*((cut G c : ℚ)-scoreV G v) := by
    unfold cut scoreV
    rw [Nat.cast_sum,← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro i _
    cases a : c (G i).1 <;> cases b : c (G i).2 <;> simp [term,tick,sign,a,b] <;> ring
  rw [eq] at p
  simp only [sg,sum_const,card_univ,nsmul_eq_mul,mul_one] at p
  linarith

theorem progress (v : Rows X) (h : ℚ) (hp : 0 < h) (hs : h ≤ 1/12)
    (x : X → ℚ) (box : ∀ j, |x j| ≤ 1) (len : 1 ≤ ∑ j, (x j)^2)
    (dir : 0 ≤ test G v h x x) :
    scoreV G v + (Fintype.card I : ℚ)*h^3 ≤ scoreV G (grow v h x) := by
  rw [self_test] at dir
  have main := (mul_le_mul_of_nonneg_left len
    (show 0 ≤ 4*(Fintype.card I : ℚ)*h by positivity)).trans (sub_nonneg.mp dir)
  have per := sum_le_sum (s := (univ : Finset I)) fun i _ =>
    (loss h (gram v (G i)) _ _ (by linarith) hp (gram_bound _ _)
      (box (G i).1) (box (G i).2)).trans_eq (edge_gain v h x (G i)).symm
  rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,sum_sub_distrib] at per
  unfold scoreV
  linarith only [per,mul_le_mul_of_nonneg_left main (sq_nonneg h),
    mul_le_mul_of_nonneg_left hs (show 0 ≤ (Fintype.card I : ℚ)*h^3 by positivity),
    show 0 ≤ (Fintype.card I : ℚ)*h^3 by positivity]

def scale (z : X → ℚ) := (insert 1 (univ.image fun i => |z i|)).max' (insert_nonempty _ _)

def normalize (z : X → ℚ) := (scale z)⁻¹ • z

theorem advance (v : Rows X) (h : ℚ) (hp : 0 < h) (hs : h ≤ 1/12)
    (z : X → ℚ) (pick : direction G v h = some z) :
    scoreV G v + (Fintype.card I : ℚ)*h^3 ≤ scoreV G (grow v h (normalize z)) := by
  obtain ⟨q,j,hj⟩ := pivot_some (test G v h) univ.toList basis (nodup_toList _)
    (fun _ _ _ _ => rfl) pick
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun k => |z k|) ⟨j,mem_univ _⟩
  have hz : 0 < |z i| := lt_of_lt_of_le (by simp [hj]) (hi j (mem_univ _))
  let x := |z i|⁻¹ • z
  have sc : scale z = |z i| := by
    unfold scale
    apply le_antisymm
    · apply max'_le
      intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · simpa [hj] using hi j (mem_univ _)
      · obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
        exact hi k hk
    · exact Finset.le_max' (insert 1 (univ.image fun k => |z k|)) |z i|
        (mem_insert_of_mem (mem_image_of_mem (fun k => |z k|) (mem_univ i)))
  rw [normalize,sc]
  refine progress G v h hp hs x ?_ ?_ ?_
  · intro k
    simp only [x,Pi.smul_apply,smul_eq_mul,abs_mul,abs_inv,abs_abs]
    rw [inv_mul_le_iff₀ hz,mul_one]
    exact hi k (mem_univ _)
  · have he : |x i| = 1 := by simp [x,abs_mul,hz.ne']
    exact (show 1 ≤ (x i)^2 by rw [← sq_abs,he]; norm_num).trans
      (single_le_sum (f := fun k => (x k)^2) (fun _ _ => sq_nonneg _) (mem_univ i))
  · unfold x
    rw [LinearMap.map_smul₂, map_smul]
    simp only [smul_eq_mul]
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) q)

def iterate (h : ℚ) : ℕ → Rows X → Rows X
  | 0, v => v
  | k+1, v => match direction G v h with
    | none => v
    | some z => iterate h k (grow v h (normalize z))

theorem iterate_bound (h : ℚ) (hp : 0 < h) (hs : h ≤ 1/12) (c : X → Bool)
    (k : ℕ) (v : Rows X) :
    (cut G c : ℚ) ≤ scoreV G (iterate G h k v) + (Fintype.card I : ℚ)*h*Fintype.card X ∨
    scoreV G v + k*(Fintype.card I : ℚ)*h^3 ≤ scoreV G (iterate G h k v) := by
  induction k generalizing v with
  | zero => right; simp [iterate]
  | succ k ih =>
    rw [iterate]
    split
    · rename_i stop
      exact Or.inl (stopped G v h stop c)
    · rename_i z pick
      apply (ih (grow v h (normalize z))).imp_right
      intro p
      push_cast
      linarith only [p,advance G v h hp hs z pick]

def initial (X : Type) : Rows X := ⟨1, fun _ _ => 1, by simp⟩

def solve (G : I → Pair X) [Fintype I] [Fintype X] [DecidableEq X] : Rows X :=
  let b := 10000 * (Fintype.card X + 1)
  iterate G (1 / (b : ℚ)) (b^3) (initial X)

theorem solve_bound (c : X → Bool) :
    (cut G c : ℚ) ≤ scoreV G (solve G) + (Fintype.card I : ℚ)/10000 := by
  let b := 10000 * (Fintype.card X + 1)
  have bp : 0 < (b : ℚ) := by unfold b; positivity
  have he : (b : ℚ) = 10000*((Fintype.card X : ℚ)+1) := by simp [b]
  have hs : 1/(b : ℚ) ≤ 1/12 := by rw [div_le_div_iff₀ bp (by norm_num)]; linarith
  change _ ≤ scoreV G (iterate G (1/(b : ℚ)) (b^3) (initial X)) + _
  rcases iterate_bound G _ (by positivity) hs c (b^3) (initial X) with h|h
  · have scale : 1/(b : ℚ)*Fintype.card X ≤ 1/10000 := by
      rw [div_mul_eq_mul_div,div_le_div_iff₀ bp (by norm_num)]
      linarith
    linarith only [h,mul_le_mul_of_nonneg_left scale (Nat.cast_nonneg (α := ℚ) (Fintype.card I))]
  · have zero : scoreV G (initial X) = 0 := by simp [scoreV,gram,initial]
    have cancel : ((b^3 : ℕ) : ℚ)*Fintype.card I*(1/(b : ℚ))^3 = Fintype.card I := by
      push_cast
      field_simp
    rw [zero,cancel,zero_add] at h
    exact (show (cut G c : ℚ) ≤ Fintype.card I by exact_mod_cast cut_le G c).trans
      (h.trans (le_add_of_nonneg_right (by positivity)))

end MRCN.Split.Ascent
