import MRCN.StraightCuts
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace MRCN.Split.Fold
open Finset Graph Lattice
open scoped Classical
variable {X I : Type}

/-- Strictly separated endpoint intervals are forbidden in both directions. -/
def before (r : X → ℕ) (e f : Pair X) :=
  r e.1 < r f.1 ∧ r e.1 < r f.2 ∧ r e.2 < r f.1 ∧ r e.2 < r f.2

def Sweeps (r : X → ℕ) (T : Test X) :=
  Function.Injective r ∧ ∀ e f, T e f → separate e f ∧ e.1 ≠ e.2 ∧ f.1 ≠ f.2 ∧
    ¬before r e f ∧ ¬before r f e

theorem no_gap {a b c d : Pt} (p : Cross a b c d)
    (ac : a.1 ≤ c.1) (ad : a.1 ≤ d.1) (bc : b.1 ≤ c.1) (bd : b.1 ≤ d.1) : False := by
  obtain ⟨t,s,ht,it,hs,is,h,n⟩ := (proper_iff _ _ _ _).mpr p
  have u := congrArg Prod.fst h
  simp only [Gate.mix] at u
  let z := max a.1 b.1
  have e : z ≤ c.1 := max_le ac bc
  have f : z ≤ d.1 := max_le ad bd
  have g : (1-s)*c.1+s*d.1 ≥ z := by
    nlinarith only [mul_le_mul_of_nonneg_left e (sub_nonneg.mpr is.le),
      mul_le_mul_of_nonneg_left f hs.le]
  have v : a.1 ≤ z := le_max_left _ _
  have w : b.1 ≤ z := le_max_right _ _
  have az : a.1 = z := by
    by_contra! q
    nlinarith only [u,g,mul_lt_mul_of_pos_left (lt_of_le_of_ne v q) (sub_pos.mpr it),
      mul_le_mul_of_nonneg_left w ht.le]
  have bz : b.1 = z := by
    by_contra! q
    nlinarith only [u,g,mul_lt_mul_of_pos_left (lt_of_le_of_ne w q) ht,
      mul_le_mul_of_nonneg_left v (sub_nonneg.mpr it.le)]
  rw [az,bz] at u
  have cz : c.1 = z := by
    by_contra! q
    nlinarith only [u,mul_lt_mul_of_pos_left (lt_of_le_of_ne e q.symm) (sub_pos.mpr is),
      mul_le_mul_of_nonneg_left f hs.le]
  have dz : d.1 = z := by
    rw [cz] at u
    exact (mul_left_cancel₀ hs.ne' (show s*d.1 = s*z by linarith only [u]))
  apply n
  rw [az,bz,cz,dz];ring

variable [Fintype X]
def earlier (d : X → Pt) (a b : X) :=
  (d a).1 < (d b).1 ∨ ((d a).1 = (d b).1 ∧ rank a < rank b)
def index (d : X → Pt) (b : X) := (univ.filter (fun a => earlier d a b)).card

theorem earlier_lt (d : X → Pt) (a b : X) (h : earlier d a b) :
    index d a < index d b := by
  apply card_lt_card
  constructor
  · intro x hx
    simp only [mem_filter,mem_univ,true_and,earlier] at hx ⊢
    unfold earlier at h
    rcases hx with u|⟨u,v⟩ <;> rcases h with y|⟨y,z⟩
    · exact .inl (u.trans y)
    · exact .inl (by rwa [← y])
    · exact .inl (by rwa [u])
    · exact .inr ⟨u.trans y,v.trans z⟩
  · intro t
    have := t (mem_filter.mpr ⟨mem_univ a,h⟩)
    simp [earlier] at this

theorem straight_sweep (d : X → Pt) : Sweeps (index d) (geom d) := by
  have weak (x y : X) (h : index d x ≤ index d y) : (d x).1 ≤ (d y).1 :=
    le_of_not_gt (fun u => h.not_gt (earlier_lt d y x (.inl u)))
  have stop (e f : Pair X) (h : geom d e f) (z : before (index d) e f) : False :=
    no_gap h (weak _ _ z.1.le) (weak _ _ z.2.1.le) (weak _ _ z.2.2.1.le) (weak _ _ z.2.2.2.le)
  constructor
  · intro x y h
    have a := le_antisymm (weak x y h.le) (weak y x h.ge)
    apply rank_inj
    exact le_antisymm (le_of_not_gt fun u => h.le.not_gt (earlier_lt d y x (.inr ⟨a.symm,u⟩)))
      (le_of_not_gt fun u => h.ge.not_gt (earlier_lt d x y (.inr ⟨a,u⟩)))
  · intro e f h
    refine ⟨(geom_law d).disjoint _ _ h,?_,?_,stop e f h,stop f e (and_comm.mp h)⟩
    · intro z
      have a := h.2
      rw [z] at a
      nlinarith
    · intro z
      have a := h.1
      rw [z] at a
      nlinarith
end MRCN.Split.Fold
