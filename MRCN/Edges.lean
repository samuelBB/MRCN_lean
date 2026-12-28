import MRCN.Placement
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace MRCN.Graph
variable {I V : Type} [Fintype I] (W : I → Row V) (z : V → Pt) (p m : V)

abbrev Core := Σ i : I, Ix (W i).k × Ix (W i).k
abbrev Label := Core W ⊕ Residual W
abbrev Vertex := V ⊕ Σ i : I, Bool × Ix (W i).k

def ends : Label W → Vertex W × Vertex W
 | .inl ⟨i,u,v⟩ => (.inr ⟨i,true,u⟩,.inr ⟨i,false,v⟩)
 | .inr none => (.inl p,.inl m)
 | .inr (some ⟨i,v,a⟩) => (.inl v.val,.inr ⟨i,a,port (W i) v.val⟩)

def co : Core W → Edge
 | ⟨i,u,v⟩ => ((W i).A u,(W i).B v)

def total {E : Type} [Fintype E] (d : E → Edge) := (∑ e, ∑ f, hit (d e) (d f))/2
def draw {X E : Type} (ends' : E → X × X) (d : X → Pt) (e : E) : Edge :=
  (d (ends' e).1,d (ends' e).2)
def count (d : Vertex W → Pt) := total (draw (ends W p m) d)

def place : Vertex W → Pt
 | .inl v => z v
 | .inr ⟨i,a,u⟩ => if a then (W i).A u else (W i).B u

theorem partition {A B : Type} [Fintype A] [Fintype B] (s : A → Edge) (t : B → Edge) :
    total (Sum.elim s t) = total s + (∑ e, ∑ f, hit (s e) (t f)) + total t := by
  have h : (∑ f, ∑ e, hit (t f) (s e)) = ∑ e, ∑ f, hit (s e) (t f) := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => cr_swap _ _ _ _
  simp only [total,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_add_distrib,h]
  ring

def off (f : I → I → ℝ) := ∑ i, ∑ j, if i = j then 0 else f i j

theorem diag (f : I → I → ℝ) :
    (∑ i, ∑ j, f i j) = (∑ i, f i i) + off f := by
  unfold off
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have eq : (∑ j, if i = j then f i j else 0) = f i i := by simp
  conv => rhs; lhs; rw [← eq]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by split <;> simp

theorem self (T : Row V) : cc T T = 2*within T := by
  unfold cc core within
  rw [Fintype.sum_prod_type]
  have h (i : Ix T.k) :
      (∑ j, ∑ u, ∑ v, cr (T.A i) (T.B j) (T.A u) (T.B v)) =
       ∑ u, ∑ j, ∑ v, cr (T.A i) (T.B j) (T.A u) (T.B v) := sum_comm
  simp only [h]; ring

theorem cores : total (co W) =
    (∑ i, within (W i)) + off (fun i j => cc (W j) (W i))/2 := by
  have h (i) :
      (∑ e : Ix (W i).k × Ix (W i).k, ∑ f, hit (co W ⟨i,e⟩) (co W f)) =
      ∑ j, cc (W j) (W i) := by
    simp only [Fintype.sum_sigma]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun e _ => ?_
    rw [Fintype.sum_prod_type]
    rfl
  unfold total
  rw [Fintype.sum_sigma]
  simp only [h]
  rw [diag (fun i j => cc (W j) (W i))]
  simp only [self,← mul_sum]
  ring

theorem legs_sum (T : Row V) (a b : Pt) :
    (∑ v : ↥T.R, ∑ u : Bool, cr a b (z v.val)
      (if u then T.A (port T v.val) else T.B (port T v.val))) =
      ∑ v ∈ T.R, legs T z a b v := by
  simp only [Fintype.sum_bool,if_true,Bool.false_eq_true,if_false]
  exact sum_attach T.R (legs T z a b)

def pm (T : Row V) := ∑ e : Ix T.k × Ix T.k, cr (T.A e.1) (T.B e.2) (z p) (z m)
theorem pm_own (T : Row V) : pm z p m T + rc T T z = own T z p m := by
  unfold pm rc own
  rw [← sum_add_distrib,Fintype.sum_prod_type]

theorem mixed :
    (∑ e, ∑ f, hit (co W e) (edge W z p m f)) =
      (∑ i, own (W i) z p m) + off (fun i j => rc (W j) (W i) z) := by
  have h (i) :
      (∑ e : Ix (W i).k × Ix (W i).k, ∑ f, hit (co W ⟨i,e⟩) (edge W z p m f)) =
      pm z p m (W i) + ∑ j, rc (W j) (W i) z := by
    have u (a b : Pt) : (∑ f, hit (a,b) (edge W z p m f)) = cr a b (z p) (z m) +
        ∑ j, ∑ v ∈ (W j).R, legs (W j) z a b v := by
      rw [Fintype.sum_option,Fintype.sum_sigma]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_prod_type]
      exact legs_sum z (W j) a b
    simp only [co,u,sum_add_distrib,rc,pm]
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun (e : Ix (W i).k × Ix (W i).k) j =>
      ∑ v ∈ (W j).R, legs (W j) z ((W i).A e.1) ((W i).B e.2) v)]
  rw [Fintype.sum_sigma]
  simp only [h,sum_add_distrib]
  rw [diag (fun i j => rc (W j) (W i) z),← add_assoc,← sum_add_distrib]
  simp only [pm_own]

theorem combine :
    off (fun i j => between (W i) (W j) z) =
      off (fun i j => cc (W j) (W i)) + 2*off (fun i j => rc (W j) (W i) z) := by
  have sf (f : I → I → ℝ) : off f = off (fun i j => f j i) := by
    unfold off
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by by_cases e : i = j <;> simp [e,eq_comm]
  rw [two_mul, ← sf (fun i j => rc (W i) (W j) z)]
  conv => rhs; rhs; rhs; rw [sf]
  simp only [off,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold between
  rw [interchange]
  split <;> ring

theorem ungroup :
    count W p m (place W z) = score W z p m := by
  have e : draw (ends W p m) (place W z) = Sum.elim (co W) (edge W z p m) := by
    funext x
    rcases x with ⟨i,a,b⟩|(_|⟨i,v,b⟩) <;> rfl
  unfold count
  rw [e,partition,cores,mixed]
  unfold score controlled
  rw [sum_add_distrib]
  change _ = (_ + _ + off (fun i j => between (W i) (W j) z)/2) + total (edge W z p m)
  rw [combine]
  ring
end MRCN.Graph
