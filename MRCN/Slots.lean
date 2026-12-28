import MRCN.Tally
set_option autoImplicit false
noncomputable section
namespace MRCN.Slots
open Source Record Bypass Size Finset
open scoped Classical

abbrev Id (h : ℕ) := Fin (last h+1)
abbrev Side := Bool × Bool
abbrev Grid9 := Option Bool × Option Bool
abbrev Shared := (Fin 8 × Grid9) ⊕ (Bool × Bool)
abbrev Local := (Fin 4 × Grid9) ⊕ Bool
abbrev Lab (h : ℕ) := (Shared ⊕ Id h × Local) ⊕ Bool
abbrev Reg := (Fin 4 × Side) ⊕ Unit
abbrev Line (h : ℕ) := (Fin 8 × Side) ⊕ Fin 5 ⊕ Id h × Reg
variable {h : ℕ}

def own : Line h → Option ℕ
  | .inr (.inr j) => some j.1.val
  | _ => none

theorem loads (h : ℕ) : Loads (@own h) h := by
  constructor
  · rintro (i|i|⟨j,k⟩) v e <;> simp [own] at e
    exact e ▸ Nat.le_of_lt_succ j.isLt
  · let f : ((Fin 8 × Side) ⊕ Fin 5) → Line h := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
    have a : (univ.filter fun i : Line h => own i = none) ⊆ univ.image f := by
      intro i hi
      rcases i with i|i|i
      · exact mem_image.mpr ⟨.inl i,mem_univ _,rfl⟩
      · exact mem_image.mpr ⟨.inr i,mem_univ _,rfl⟩
      · simp [own] at hi
    exact (card_le_card a).trans (card_image_le.trans (by simp [Side]))
  · intro v
    let j : Id h := ⟨min v (last h),Nat.lt_succ_of_le (min_le_right _ _)⟩
    let f : Reg → Line h := fun k => .inr (.inr (j,k))
    have a : (univ.filter fun i : Line h => own i = some v) ⊆ univ.image f := by
      rintro (i|i|⟨w,k⟩) e <;> simp [own] at e
      have eq : j = w := Fin.ext (by simp [j,← e,min_eq_left (Nat.le_of_lt_succ w.isLt)])
      exact mem_image.mpr ⟨k,mem_univ _,by simp [f,eq]⟩
    exact (card_le_card a).trans (card_image_le.trans (by simp [Reg,Side]))

def commons (h : ℕ) : Finset (Lab h) :=
  univ.image (fun a : Shared => Sum.inl (Sum.inl a))
def group (j : Id h) : Finset (Lab h) :=
  univ.image (fun a : Local => Sum.inl (Sum.inr (j,a)))
def everyone (h : ℕ) : Finset (Lab h) :=
  univ.image (fun a : Shared ⊕ Id h × Local => Sum.inl a)

def idx (h n : ℕ) : Id h := ⟨min n (last h), Nat.lt_succ_of_le (min_le_right _ _)⟩
def other (j : Id h) := (predecessors (h:=h) (j:=j.val)).choose

def framePt (h : ℕ) (a : Fin 8) (w : Grid9) : Lab h :=
  .inl (.inl (.inl (a,w)))
def localPt (j : Id h) (a : Fin 4) (w : Grid9) : Lab h :=
  .inl (.inr (j,.inl (a,w)))

/-- Comparators see two anchors, their own input, and only actual incoming outputs. -/
def reads (j : Id h) (v : Lab h) : Prop :=
  (∃ w, framePt h 0 w = v) ∨ (∃ w, framePt h 1 w = v) ∨
  (∃ w, localPt j 0 w = v) ∨
  ∃ i : Id h, Arc h i.val j.val ∧ ∃ w, localPt i 3 w = v

def mask : Line h → Finset (Lab h)
  | .inl _ => commons h
  | .inr (.inl _) => everyone h
  | .inr (.inr (j,.inl _)) => commons h ∪ group j
  | .inr (.inr (j,.inr _)) => univ.filter (reads j)

theorem read_iff {j : Id h} {v : Lab h} :
    v ∈ mask (.inr (.inr (j,.inr ()))) ↔ reads j v := by simp [mask]

theorem tail {i j : Id h} (a : Arc h i.val j.val) :
    idx h (j.val-1) = i ∨ idx h (other j) = i := by
  rcases (predecessors (h:=h) (j:=j.val)).choose_spec _ a with e|e
  · left; exact Fin.ext (by simp [idx,← e,min_eq_left (Nat.le_of_lt_succ i.isLt)])
  · change i.val = other j at e
    right; exact Fin.ext (by simp [idx,← e,min_eq_left (Nat.le_of_lt_succ i.isLt)])

theorem narrow (j : Id h) : (mask (.inr (.inr (j,.inr ())))).card ≤ 45 := by
  let nine (f : Grid9 → Lab h) := univ.image f
  have size (f : Grid9 → Lab h) : (nine f).card ≤ 9 :=
    card_image_le.trans (by simp [Grid9])
  have sub : mask (.inr (.inr (j,.inr ()))) ⊆
      (nine (framePt h 0) ∪ nine (framePt h 1)) ∪ nine (localPt j 0) ∪
      (nine (localPt (idx h (j.val-1)) 3) ∪ nine (localPt (idx h (other j)) 3)) := by
    intro v e
    simp only [nine,mem_union,mem_image,mem_univ,true_and]
    rcases read_iff.mp e with t|t|t|⟨i,a,t⟩
    · exact .inl (.inl (.inl t))
    · exact .inl (.inl (.inr t))
    · exact .inl (.inr t)
    · right
      rcases tail (i:=i) (j:=j) a with u|u
      · left;rw [u];exact t
      · right;rw [u];exact t
  have two (f g : Grid9 → Lab h) : (nine f ∪ nine g).card ≤ 18 :=
    (card_union_le _ _).trans (Nat.add_le_add (size f) (size g))
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add (two _ _) (size _))) (two _ _)))

theorem no_pole (k : Line h) (b : Bool) : Sum.inr b ∉ mask k := by
  rcases k with k|k|⟨j,k|k⟩ <;> simp [mask,commons,group,everyone,reads,localPt,framePt]

def ceiling : Line h → ℕ
  | .inl _ => 76
  | .inr (.inl _) => 76+(last h+1)*38
  | .inr (.inr (_,.inl _)) => 114
  | .inr (.inr (_,.inr _)) => 45

theorem limited (k : Line h) : (mask k).card ≤ ceiling k := by
  have s : (commons h).card ≤ 76 := card_image_le.trans (by simp [Shared,Grid9])
  have l (j : Id h) : (group j).card ≤ 38 := card_image_le.trans (by simp [Local,Grid9])
  rcases k with k|k|⟨j,k|k⟩
  · exact s
  · exact card_image_le.trans (by simp [Shared,Local,Grid9,Id,ceiling])
  · exact (card_union_le _ _).trans (Nat.add_le_add s (l j))
  · cases k;exact narrow j

theorem linear {D : Raw (Line h) (Lab h)} (e : D.owner = own)
    (ss : ∀ i, D.used i ⊆ mask i) : LinearSize D h := by
  have sz : Fintype.card (Line h) = 37+(last h+1)*17 := by simp [Line,Id,Reg,Side,← Nat.add_assoc]
  have vz : Fintype.card (Lab h) = 76+(last h+1)*38+2 := by simp [Lab,Id,Shared,Local,Grid9]
  have cap : (∑ i : Line h, ceiling i) = 2812+2059*(last h+1) := by
    simp [Line,Fintype.sum_sum_type,Fintype.sum_prod_type,Reg,Side,Id,ceiling]
    ring
  have inc := sum_le_sum (s:=univ) fun i _ => (card_le_card (ss i)).trans (limited i)
  rw [cap] at inc
  have a := vertex_count h
  have p : 0 < (2:ℕ)^h := Nat.pow_pos (by decide)
  refine ⟨by rw [e];exact loads h,?_,?_,?_,?_⟩
  · exact_mod_cast (show 2^h ≤ Fintype.card (Line h) by omega)
  · exact_mod_cast (show Fintype.card (Line h) ≤ 10000*2^h by omega)
  · exact_mod_cast (show Fintype.card (Lab h) ≤ 10000*2^h by omega)
  · simp only [total,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
    exact_mod_cast (show (∑ i, (D.used i).card) + Fintype.card (Line h)*2 ≤ 10000*2^h by omega)
end MRCN.Slots
