import MRCN.Ranks
set_option autoImplicit false
noncomputable section
namespace MRCN.Lattice

/-- A vertical search: more heights than forbidden values. -/
theorem unused {A : Type} [Fintype A] (f : A → ℝ) (base : ℝ) :
    ∃ n : ℕ, n ≤ Fintype.card A ∧ ∀ a, base+n ≠ f a := by
  by_contra! bad
  have fail (n : Fin (Fintype.card A+1)) : ∃ a, base+(n.val:ℝ) = f a :=
    bad _ (Nat.le_of_lt_succ n.isLt)
  choose g eq using fail
  have h : Function.Injective g := by
    intro i j e
    have y := eq i
    rw [e,← eq j] at y
    exact Fin.ext (Nat.cast_injective (R:=ℝ) (add_left_cancel y))
  have c := Fintype.card_le_of_injective g h
  rw [Fintype.card_fin] at c
  omega

def slope (p q : Pt) := (q.2-p.2)/(q.1-p.1)
def level (p q : Pt) (x : ℝ) := p.2+slope p q*(x-p.1)
def hitX (p q u v : Pt) := (level u v 0 - level p q 0)/(slope p q - slope u v)
def hit (p q u v : Pt) : Pt := (hitX p q u v,level p q (hitX p q u v))

variable {X : Type} [Fintype X]
def tag (i : X) := (Fintype.equivFin X i).val
theorem tags {i j : X} (e : tag i = tag j) : i = j :=
  (Fintype.equivFin X).injective (Fin.ext e)

def width (n : ℕ) := n^3+n^5
abbrev Tests (X : Type) := (X × X × X) ⊕ (X × X × X × X × X)

def free (d : X → Pt) (i : X) :=
  (∀ j k l, tag j < tag i → tag k < tag i → tag l < tag i →
    (d i).2 ≠ (d j).2 + slope (d k) (d l) * ((d i).1-(d j).1)) ∧
  (∀ j k l m n, tag j < tag i → tag k < tag i → tag l < tag i →
    tag m < tag i → tag n < tag i →
    (d i).2 ≠ level (d j) (hit (d k) (d l) (d m) (d n)) (d i).1)

def draw (d : X → Pt) (z : X → ℕ) (i : X) : Pt := ((d i).1,(d i).2+z i)

/-- Process vertices in tag order. Avoid the direction of every old pair
and the intersection of every two old supports, viewed from any old vertex. -/
theorem search (d : X → Pt) (b : ℕ) :
    ∃ z : X → ℕ, (∀ i, z i ≤ width (Fintype.card X)) ∧
      ∀ i, tag i < b → free (draw d z) i := by
  classical
  induction b with
  | zero => exact ⟨fun _ => 0,fun _ => Nat.zero_le _,by simp⟩
  | succ b ih =>
    obtain ⟨z,small,old⟩ := ih
    let p := draw d z
    let f (i : X) : Tests X → ℝ
      | .inl (j,k,l) => (p j).2 + slope (p k) (p l) * ((d i).1-(p j).1)
      | .inr (j,k,l,m,n) => level (p j) (hit (p k) (p l) (p m) (p n)) (d i).1
    choose a size safe using fun i => unused (f i) (d i).2
    let w (i : X) := if tag i = b then a i else z i
    have eq (i : X) (u : tag i < b) : draw d w i = p i := by
      simp [p,draw,w,u.ne]
    refine ⟨w,?_,?_⟩
    · intro i
      unfold w
      split
      · have h := size i
        rw [show Fintype.card (Tests X) = width (Fintype.card X) by
          simp only [Tests,Fintype.card_sum,Fintype.card_prod,width];ring] at h
        exact h
      exact small i
    intro i e
    by_cases u : tag i = b
    · have now : draw d w i = ((d i).1,(d i).2+a i) := by simp [draw,w,u]
      constructor
      · intro j k l jh kh lh
        rw [now,eq j (by omega),eq k (by omega),eq l (by omega)]
        exact safe i (.inl (j,k,l))
      · intro j k l m n jh kh lh mh nh
        rw [now,eq j (by omega),eq k (by omega),eq l (by omega),eq m (by omega),eq n (by omega)]
        exact safe i (.inr (j,k,l,m,n))
    have v : tag i < b := by omega
    constructor
    · intro j k l jh kh lh
      rw [eq i v,eq j (by omega),eq k (by omega),eq l (by omega)]
      exact (old i v).1 j k l jh kh lh
    · intro j k l m n jh kh lh mh nh
      rw [eq i v,eq j (by omega),eq k (by omega),eq l (by omega),eq m (by omega),eq n (by omega)]
      exact (old i v).2 j k l m n jh kh lh mh nh
end MRCN.Lattice
