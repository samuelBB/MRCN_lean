import MRCN.OneCutLayout
import MRCN.BlockCuts
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace MRCN.Split.OneCut
open Finset Fold Block Mass Graph
open scoped Classical

/-! # Counting the edges around a set of hubs
The edges of a simple graph are spokes with one end in the hub set, light edges
that avoid it, and edges inside it. A vertex outside the hub set is busy when
it meets a light edge. The bounds here feed one inequality between real
numbers in the next module. -/

variable {X I : Type} [Fintype I] (G : I → Pair X)

section
variable (w : I → ℝ)

/-- The degree of a vertex when edge i has weight w i. -/
def load (v : X) : ℝ := ∑ i, w i * Mass.hit v (G i)

theorem load_nonneg (hw : ∀ i, 0 ≤ w i) (v : X) : 0 ≤ load G w v :=
  sum_nonneg fun i _ => mul_nonneg (hw i) (add_nonneg (mark_nn _) (mark_nn _))

theorem load_le (hw : ∀ i, w i ≤ 1) (v : X) : load G w v ≤ deg G v :=
  sum_le_sum fun i _ => (mul_le_mul_of_nonneg_right (hw i)
    (add_nonneg (mark_nn _) (mark_nn _))).trans_eq (one_mul _)

theorem load_sum [Fintype X] (f : X → ℝ) :
    ∑ v, f v * load G w v = ∑ i, w i * (f (G i).1 + f (G i).2) := by
  simp only [load,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp [Mass.hit,mark,mul_add,sum_add_distrib,mul_comm]

/-- Pairs that share an endpoint are paid for by the squares of the degrees. -/
theorem budget [Fintype X] (hw : ∀ i, 0 ≤ w i) : (∑ i, w i)^2 ≤
    (∑ i, ∑ j, w i*w j*mark (separate (G i) (G j))) + ∑ v, load G w v * load G w v := by
  rw [load_sum G w (load G w),pow_two,sum_mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [load,load,← sum_add_distrib,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have h := mul_le_mul_of_nonneg_left (Mass.one_pair (G i) (G j)) (mul_nonneg (hw i) (hw j))
  linarith only [h]

/-- A vertex has at most one edge to each member of a set. -/
theorem fan (g : Graph.Simple G) (h1 : ∀ i, w i ≤ 1) (v : X) (S : Finset X)
    (a : ∀ i, w i ≠ 0 → (G i).1 = v → (G i).2 ∈ S)
    (b : ∀ i, w i ≠ 0 → (G i).2 = v → (G i).1 ∈ S) : load G w v ≤ S.card := by
  let F := univ.filter fun i => w i ≠ 0 ∧ touches v (G i)
  have le : load G w v ≤ F.card := by
    rw [card_filter]
    push_cast
    refine sum_le_sum fun i _ => ?_
    have loop := g.1 i
    by_cases z : w i = 0
    · simp [z]
    by_cases p : (G i).1 = v
    · have q : (G i).2 ≠ v := fun e => loop (p.trans e.symm)
      simpa [Mass.hit,mark,touches,p,q,z] using h1 i
    · by_cases q : (G i).2 = v
      · simpa [Mass.hit,mark,touches,p,q,z] using h1 i
      · simp [Mass.hit,mark,touches,p,q]
  refine le.trans (Nat.cast_le.mpr (card_le_card_of_injOn
    (fun i => if (G i).1 = v then (G i).2 else (G i).1) ?_ ?_))
  · intro i hi
    obtain ⟨z,t⟩ := (mem_filter.mp hi).2
    by_cases p : (G i).1 = v
    · simpa [p] using a i z p
    · simpa [p] using b i z (t.resolve_left p)
  · intro i hi j hj e
    have t := (mem_filter.mp hi).2.2
    have u := (mem_filter.mp hj).2.2
    dsimp only at e
    by_cases p : (G i).1 = v <;> by_cases q : (G j).1 = v
    · rw [if_pos p,if_pos q] at e
      exact g.2.1 (Prod.ext (p.trans q.symm) e)
    · rw [if_pos p,if_neg q] at e
      exact (g.2.2 i j (Prod.ext (p.trans (u.resolve_left q).symm) e)).elim
    · rw [if_neg p,if_pos q] at e
      exact (g.2.2 i j (Prod.ext e ((t.resolve_left p).trans q.symm))).elim
    · rw [if_neg p,if_neg q] at e
      exact g.2.1 (Prod.ext e ((t.resolve_left p).trans (u.resolve_left q).symm))

end

variable (H : Finset X)

/-- A light edge avoids the hub set. -/
def lights (i : I) : ℝ := mark ((G i).1 ∉ H ∧ (G i).2 ∉ H)
def busy (v : X) : Prop := v ∉ H ∧ ∃ i, touches v (G i) ∧ (G i).1 ∉ H ∧ (G i).2 ∉ H
def spokes (i : I) : ℝ := mark ((G i).1 ∈ H ∧ (G i).2 ∉ H ∨ (G i).1 ∉ H ∧ (G i).2 ∈ H)
/-- A spoke whose light end is busy. -/
def inners (i : I) : ℝ :=
  mark ((G i).1 ∈ H ∧ busy G H (G i).2 ∨ busy G H (G i).1 ∧ (G i).2 ∈ H)
def cores (i : I) : ℝ := mark ((G i).1 ∈ H ∧ (G i).2 ∈ H)
def cuts (s : X → Bool) (i : I) : ℝ := lights G H i * mark (s (G i).1 ≠ s (G i).2)

def lightSum : ℝ := ∑ i, lights G H i
def spokeSum : ℝ := ∑ i, spokes G H i
def innerSum : ℝ := ∑ i, inners G H i
def coreSum : ℝ := ∑ i, cores G H i
def cutSum (s : X → Bool) : ℝ := ∑ i, cuts G H s i
def spokePairs : ℝ := ∑ i, ∑ j, spokes G H i*spokes G H j*mark (separate (G i) (G j))
def lightPairs : ℝ := ∑ i, ∑ j, lights G H i*lights G H j*mark (separate (G i) (G j))

omit [Fintype I] in
theorem inners_le (i : I) : inners G H i ≤ spokes G H i := by
  unfold inners spokes
  by_cases h : (G i).1 ∈ H ∧ busy G H (G i).2 ∨ busy G H (G i).1 ∧ (G i).2 ∈ H
  · have k : (G i).1 ∈ H ∧ (G i).2 ∉ H ∨ (G i).1 ∉ H ∧ (G i).2 ∈ H :=
      h.imp (fun t => ⟨t.1,t.2.1⟩) (fun t => ⟨t.1.1,t.2⟩)
    simp only [mark,if_pos h,if_pos k,le_refl]
  · simp only [mark,if_neg h]; split_ifs <;> norm_num

omit [Fintype I] in
theorem parts (i : I) : spokes G H i + lights G H i + cores G H i = 1 := by
  by_cases a : (G i).1 ∈ H <;> by_cases b : (G i).2 ∈ H <;> simp [spokes,lights,cores,mark,a,b]

theorem size_eq : (Fintype.card I:ℝ) = spokeSum G H + lightSum G H + coreSum G H := by
  simp only [spokeSum,lightSum,coreSum,← sum_add_distrib,parts]
  simp

theorem cutSum_eq (s : X → Bool) : cutSum G H s = Block.outsideCut G (fun v => v ∈ H) s := by
  unfold cutSum Block.outsideCut Block.outsideEdges
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : (G i).1 ∉ H ∧ (G i).2 ∉ H <;> simp [cuts,lights,mark,h]

theorem cutSum_le (s : X → Bool) : cutSum G H s ≤ lightSum G H :=
  sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left (mark_le _) (mark_nn _)).trans_eq (mul_one _)

theorem cutSum_nonneg (s : X → Bool) : 0 ≤ cutSum G H s :=
  sum_nonneg fun _ _ => mul_nonneg (mark_nn _) (mark_nn _)

variable [Fintype X]

def busySet : Finset X := univ.filter (busy G H)

theorem busy_card : ((busySet G H).card:ℝ) ≤ 2*lightSum G H := by
  have total := load_sum G (lights G H) (fun _ => 1)
  simp only [one_mul,one_add_one_eq_two,← sum_mul] at total
  have one : ∀ v ∈ busySet G H, 1 ≤ load G (lights G H) v := by
    intro v hv
    obtain ⟨_,i,t,l⟩ := (mem_filter.mp hv).2
    have term := single_le_sum (f:=fun i => lights G H i*Mass.hit v (G i))
      (fun _ _ => mul_nonneg (mark_nn _) (add_nonneg (mark_nn _) (mark_nn _))) (mem_univ i)
    refine le_trans ?_ term
    have h : (1:ℝ) ≤ Mass.hit v (G i) := by
      unfold Mass.hit
      rcases t with t|t
      · rw [show mark ((G i).1 = v) = 1 from if_pos t]; linarith [mark_nn ((G i).2 = v)]
      · rw [show mark ((G i).2 = v) = 1 from if_pos t]; linarith [mark_nn ((G i).1 = v)]
    simpa [lights,mark,l] using h
  calc
    _ = ∑ v ∈ busySet G H, (1:ℝ) := by simp
    _ ≤ ∑ v ∈ busySet G H, load G (lights G H) v := sum_le_sum one
    _ ≤ ∑ v, load G (lights G H) v := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun v _ _ => load_nonneg G _ (fun _ => mark_nn _) v
    _ = _ := by rw [total,lightSum]; ring

theorem inner_hub (g : Graph.Simple G) (v : X) (hv : v ∈ H) :
    load G (inners G H) v ≤ 2*lightSum G H := by
  refine (fan G _ g (fun _ => mark_le _) v (busySet G H) ?_ ?_).trans
    (busy_card G H)
  · intro i h e
    have t : (G i).1 ∈ H ∧ busy G H (G i).2 ∨ busy G H (G i).1 ∧ (G i).2 ∈ H := by
      by_contra n; exact h (if_neg n)
    rcases t with t|t
    · exact mem_filter.mpr ⟨mem_univ _,t.2⟩
    · exact (t.1.1 (e ▸ hv)).elim
  · intro i h e
    have t : (G i).1 ∈ H ∧ busy G H (G i).2 ∨ busy G H (G i).1 ∧ (G i).2 ∈ H := by
      by_contra n; exact h (if_neg n)
    rcases t with t|t
    · exact (t.2.1 (e ▸ hv)).elim
    · exact mem_filter.mpr ⟨mem_univ _,t.1⟩

omit [Fintype X] in
theorem inner_light (g : Graph.Simple G) (v : X) (hv : v ∉ H) :
    load G (inners G H) v ≤ H.card := by
  refine fan G _ g (fun _ => mark_le _) v H ?_ ?_
  · intro i h e
    have t : (G i).1 ∈ H ∧ busy G H (G i).2 ∨ busy G H (G i).1 ∧ (G i).2 ∈ H := by
      by_contra n; exact h (if_neg n)
    rcases t with t|t
    · exact (hv (e ▸ t.1)).elim
    · exact t.2
  · intro i h e
    have t : (G i).1 ∈ H ∧ busy G H (G i).2 ∨ busy G H (G i).1 ∧ (G i).2 ∈ H := by
      by_contra n; exact h (if_neg n)
    rcases t with t|t
    · exact t.1
    · exact (hv (e ▸ t.2)).elim

/-- Each busy spoke has one end among the hubs and one outside. -/
theorem inner_split (f : X → ℝ) (a b : ℝ) (ha : ∀ v ∈ H, f v = a) (hb : ∀ v ∉ H, f v = b) :
    ∑ v, f v * load G (inners G H) v = (a+b)*innerSum G H := by
  rw [load_sum,innerSum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold inners
  by_cases t : (G i).1 ∈ H ∧ busy G H (G i).2 ∨ busy G H (G i).1 ∧ (G i).2 ∈ H
  · rw [show mark _ = 1 from if_pos t]
    rcases t with t|t
    · rw [ha _ t.1,hb _ t.2.1]; ring
    · rw [hb _ t.1.1,ha _ t.2]; ring
  · rw [show mark _ = 0 from if_neg t]; ring

theorem spokePairs_lower (g : Graph.Simple G) :
    (innerSum G H)^2 - (2*lightSum G H + H.card)*innerSum G H ≤ spokePairs G H := by
  have h := budget G (inners G H) (fun _ => mark_nn _)
  have a : (∑ i, ∑ j, inners G H i*inners G H j*mark (separate (G i) (G j))) ≤ spokePairs G H :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (mul_le_mul (inners_le G H i) (inners_le G H j) (mark_nn _) (mark_nn _)) (mark_nn _)
  let f : X → ℝ := fun v => if v ∈ H then 2*lightSum G H else H.card
  have b : ∑ v, load G (inners G H) v*load G (inners G H) v ≤
      (2*lightSum G H + H.card)*innerSum G H := by
    rw [← inner_split G H f (2*lightSum G H) H.card (fun v h => if_pos h) (fun v h => if_neg h)]
    refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_right ?_ (load_nonneg G _ (fun _ => mark_nn _) v)
    by_cases hv : v ∈ H
    · simpa only [f,if_pos hv] using inner_hub G H g v hv
    · simpa only [f,if_neg hv] using inner_light G H g v hv
  change (innerSum G H)^2 ≤ _ at h
  linarith only [h,a,b]

theorem inner_total (g : Graph.Simple G) :
    innerSum G H ≤ H.card*(2*lightSum G H) := by
  have h := inner_split G H (fun v => mark (v ∈ H)) 1 0 (fun v h => if_pos h) (fun v h => if_neg h)
  rw [add_zero,one_mul] at h
  rw [← h]
  calc
    _ = ∑ v ∈ H, load G (inners G H) v := by simp [mark,ite_mul]
    _ ≤ ∑ _v ∈ H, 2*lightSum G H := sum_le_sum fun v hv => inner_hub G H g v hv
    _ = _ := by simp

theorem lightPairs_lower (δ : ℝ) (cap : ∀ v ∉ H, deg G v ≤ δ) :
    (lightSum G H)^2 - 2*δ*lightSum G H ≤ lightPairs G H := by
  have h := budget G (lights G H) (fun _ => mark_nn _)
  have total := load_sum G (lights G H) (fun _ => 1)
  simp only [one_mul,one_add_one_eq_two,← sum_mul] at total
  have b : ∑ v, load G (lights G H) v*load G (lights G H) v ≤ δ*(lightSum G H*2) := by
    rw [lightSum,← total,mul_sum]
    refine sum_le_sum fun v _ => ?_
    by_cases hv : v ∈ H
    · have z : load G (lights G H) v = 0 := by
        refine sum_eq_zero fun i _ => ?_
        by_cases p : (G i).1 = v
        · simp [lights,mark,p,hv]
        · by_cases q : (G i).2 = v
          · simp [lights,mark,q,hv]
          · simp [Mass.hit,mark,p,q]
      rw [z]; simp
    · exact mul_le_mul_of_nonneg_right ((load_le G _ (fun _ => mark_le _) v).trans (cap v hv))
        (load_nonneg G _ (fun _ => mark_nn _) v)
  change (lightSum G H)^2 ≤ lightPairs G H + _ at h
  linarith only [h,b]

theorem core_total (g : Graph.Simple G) : 2*coreSum G H ≤ (H.card:ℝ)^2 := by
  have h := load_sum G (cores G H) (fun v => mark (v ∈ H))
  have e : ∑ i, cores G H i*(mark ((G i).1 ∈ H) + mark ((G i).2 ∈ H)) = 2*coreSum G H := by
    rw [coreSum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases a : (G i).1 ∈ H <;> by_cases b : (G i).2 ∈ H <;> norm_num [cores,mark,a,b]
  rw [← e,← h]
  calc
    _ = ∑ v ∈ H, load G (cores G H) v := by simp [mark,ite_mul]
    _ ≤ ∑ _v ∈ H, (H.card:ℝ) := by
      refine sum_le_sum fun v _ => fan G _ g (fun _ => mark_le _) v H ?_ ?_
      · intro i n _
        by_contra t; exact n (if_neg fun k => t k.2)
      · intro i n _
        by_contra t; exact n (if_neg fun k => t k.1)
    _ = _ := by simp [pow_two]

/-- The hub degrees count each spoke once and each edge inside the hub set twice. -/
theorem hub_degrees : ∑ v ∈ H, deg G v = spokeSum G H + 2*coreSum G H := by
  have t := integrate G (fun v => mark (v ∈ H))
  have e : (∑ v, mark (v ∈ H)*deg G v) = ∑ v ∈ H, deg G v := by simp [mark,ite_mul]
  rw [← e,t,spokeSum,coreSum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases a : (G i).1 ∈ H <;> by_cases b : (G i).2 ∈ H <;>
    norm_num [spokes,cores,mark,a,b]

omit [Fintype X] in
/-- Few busy spokes share an end with a given cut edge. -/
theorem inner_cut (g : Graph.Simple G) (s : X → Bool) :
    (innerSum G H - 2*H.card)*cutSum G H s ≤
      ∑ i, ∑ j, inners G H i*cuts G H s j*mark (separate (G i) (G j)) := by
  rw [sum_comm,cutSum,mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases l : (G j).1 ∉ H ∧ (G j).2 ∉ H
  · have h : innerSum G H ≤ (∑ i, inners G H i*mark (separate (G i) (G j))) + 2*H.card := by
      have a := inner_light G H g (G j).1 l.1
      have b := inner_light G H g (G j).2 l.2
      have k : innerSum G H ≤ (∑ i, inners G H i*mark (separate (G i) (G j))) +
          (load G (inners G H) (G j).1 + load G (inners G H) (G j).2) := by
        rw [innerSum,load,load,← sum_add_distrib,← sum_add_distrib]
        refine sum_le_sum fun i _ => ?_
        have h := mul_le_mul_of_nonneg_left (Mass.one_pair (G j) (G i))
          (show 0 ≤ inners G H i from mark_nn _)
        rw [separate_comm] at h
        linarith only [h]
      linarith only [k,a,b]
    have c : 0 ≤ cuts G H s j := mul_nonneg (mark_nn _) (mark_nn _)
    calc
      _ ≤ (∑ i, inners G H i*mark (separate (G i) (G j)))*cuts G H s j :=
        mul_le_mul_of_nonneg_right (by linarith only [h]) c
      _ = _ := by rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
  · have z : cuts G H s j = 0 := by simp [cuts,lights,mark,l]
    simp [z]

omit [Fintype X] in
/-- The upper bound from supporting lines. Every edge has all its light crossing
partners in one cut of the light edges. -/
theorem crossing_upper (T : Test X) (a : Law T) (K : ℝ) (hK : ∀ s, cutSum G H s ≤ K) :
    2*(score G T:ℝ) ≤ spokePairs G H + 2*spokeSum G H*K + lightSum G H*K +
      2*coreSum G H*Fintype.card I := by
  have r := Fold.total_unit G T a
  simp only [Fold.total,one_mul] at r
  have row (i : I) : ∑ j, lights G H j*mark (T (G i) (G j)) ≤ K := by
    obtain ⟨s,h⟩ := a.slice (G i)
    refine le_trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (mark_nn _)) (hK s)
    by_cases t : T (G i) (G j)
    · simp [mark,t,h _ t]
    · rw [show mark (T (G i) (G j)) = 0 from if_neg t]; exact mark_nn _
  have point (i j : I) : mark (T (G i) (G j)) ≤
      spokes G H i*spokes G H j*mark (separate (G i) (G j)) +
      spokes G H i*(lights G H j*mark (T (G i) (G j))) +
      spokes G H j*(lights G H i*mark (T (G j) (G i))) +
      lights G H i*(lights G H j*mark (T (G i) (G j))) +
      cores G H i + cores G H j := by
    have m := mark_nn (T (G i) (G j))
    have n := mark_le (T (G i) (G j))
    have sep : mark (T (G i) (G j)) ≤ mark (separate (G i) (G j)) := by
      by_cases t : T (G i) (G j)
      · simp [mark,t,a.disjoint _ _ t]
      · rw [show mark (T (G i) (G j)) = 0 from if_neg t]; exact mark_nn _
    have q := mark_nn (separate (G i) (G j))
    rw [show mark (T (G j) (G i)) = mark (T (G i) (G j)) from congrArg mark (propext (a.symm _ _))]
    by_cases a1 : (G i).1 ∈ H <;> by_cases b1 : (G i).2 ∈ H <;>
      by_cases a2 : (G j).1 ∈ H <;> by_cases b2 : (G j).2 ∈ H <;>
      simp only [spokes,lights,cores,mark,a1,b1,a2,b2,not_true_eq_false,not_false_eq_true,and_self,
        and_true,and_false,or_false,false_or,or_self,if_true,if_false] at m n sep q ⊢ <;>
      linarith
  have total := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => point i j
  simp only [sum_add_distrib] at total
  have t1 : ∑ i, ∑ j, spokes G H i*(lights G H j*mark (T (G i) (G j))) ≤ spokeSum G H*K := by
    rw [spokeSum,sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (row i) (mark_nn _)
  have t2 : ∑ i, ∑ j, spokes G H j*(lights G H i*mark (T (G j) (G i))) ≤ spokeSum G H*K := by
    rw [sum_comm]; exact t1
  have t3 : ∑ i, ∑ j, lights G H i*(lights G H j*mark (T (G i) (G j))) ≤ lightSum G H*K := by
    rw [lightSum,sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (row i) (mark_nn _)
  have t4 : ∑ i : I, ∑ _j : I, cores G H i = coreSum G H*Fintype.card I := by
    simp [coreSum,mul_comm,mul_sum]
  have t5 : ∑ _i : I, ∑ j : I, cores G H j = coreSum G H*Fintype.card I := by
    simp [coreSum,mul_comm]
  rw [t4,t5] at total
  unfold spokePairs
  linarith only [r,total,t1,t2,t3]

/-- Color the hubs 0, the busy vertices 1 or 3 by their side, and the rest 2. -/
def tint (s : X → Bool) (v : X) : Tint :=
  if v ∈ H then 0 else if busy G H v then (if s v then 1 else 3) else 2

/-- The expected number of crossings of the four block order of a cut. -/
theorem layout_cut (g : Graph.Simple G) (s : X → Bool) :
    spokePairs G H/4 + lightPairs G H/4 + (innerSum G H - 2*H.card)*cutSum G H s/2 +
      (spokeSum G H - innerSum G H)*cutSum G H s -
      lightSum G H*(lightSum G H - cutSum G H s)/6 ≤ mean (tint G H s) G := by
  let c := tint G H s
  have hub (v : X) : c v = 0 ↔ v ∈ H := by
    simp only [c,tint]
    by_cases a : v ∈ H <;> by_cases b : busy G H v <;> cases q : s v <;> simp [a,b]
  have two (v : X) : c v = 2 ↔ v ∉ H ∧ ¬busy G H v := by
    simp only [c,tint]
    by_cases a : v ∈ H <;> by_cases b : busy G H v <;> cases q : s v <;> simp [a,b]
  have ends (i : I) (a : (G i).1 ∉ H) (b : (G i).2 ∉ H) :
      busy G H (G i).1 ∧ busy G H (G i).2 :=
    ⟨⟨a,i,Or.inl rfl,a,b⟩,⟨b,i,Or.inr rfl,a,b⟩⟩
  have ok (i : I) : legal (c (G i).1) (c (G i).2) := by
    intro a b
    have h := ends i (fun h => a ((hub _).mpr h)) (fun h => b ((hub _).mpr h))
    exact ⟨fun e => ((two _).mp e).2 h.1,fun e => ((two _).mp e).2 h.2⟩
  have es (i : I) : on c G spoke i = spokes G H i := by
    simp only [on,spoke,ne_eq,hub,spokes,mark]; split_ifs <;> simp
  have el (i : I) : on c G light i = lights G H i := by
    simp only [on,light,ne_eq,hub,lights,mark]; split_ifs <;> simp
  have eo (i : I) : on c G outer i = spokes G H i - inners G H i := by
    simp only [on,outer,hub,two,spokes,inners,mark]
    by_cases a : (G i).1 ∈ H <;> by_cases b : (G i).2 ∈ H <;>
      by_cases p : busy G H (G i).1 <;> by_cases q : busy G H (G i).2 <;>
      first
      | exact absurd a p.1
      | exact absurd b q.1
      | simp [a,b,p,q]
  have ei (i : I) : on c G inner i = inners G H i := by
    have h : on c G inner i = on c G spoke i - on c G outer i := by simp [on,inner]
    rw [h,es,eo]; ring
  have ea (i : I) : on c G across i = cuts G H s i := by
    by_cases a : (G i).1 ∈ H
    · have h := (hub _).mpr a
      simp [on,across,light,h,cuts,lights,mark,a]
    by_cases b : (G i).2 ∈ H
    · have h := (hub _).mpr b
      simp [on,across,light,h,cuts,lights,mark,b]
    obtain ⟨p,q⟩ := ends i a b
    have u : c (G i).1 = if s (G i).1 then 1 else 3 := by simp only [c,tint,if_neg a,if_pos p]
    have v : c (G i).2 = if s (G i).2 then 1 else 3 := by simp only [c,tint,if_neg b,if_pos q]
    simp only [on,u,v,cuts,lights,mark]
    cases s (G i).1 <;> cases s (G i).2 <;> simp [across,light,a,b]
  have ef (i : I) : on c G flat i = lights G H i - cuts G H s i := by
    have h : on c G flat i = on c G light i - on c G across i := by
      simp only [on,flat,across]; split_ifs <;> simp_all
    rw [h,el,ea]
  have k := OneCut.layout c G g ok
  have n := inner_cut G H g s
  simp only [apart,amount,es,el,eo,ei,ea,ef,sum_sub_distrib] at k
  change spokePairs G H/4 + lightPairs G H/4 + _/2 + (spokeSum G H - innerSum G H)*cutSum G H s -
    lightSum G H*(lightSum G H - cutSum G H s)/6 ≤ _ at k
  linarith only [k,n]

end MRCN.Split.OneCut
