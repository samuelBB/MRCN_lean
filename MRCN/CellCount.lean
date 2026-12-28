import MRCN.Gate
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Pi

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace MRCN.Arrangement
open Gate Finset
open scoped Classical

variable {I : Type} [Fintype I]

def Strict (b : Bool) (x : ℝ) : Prop := if b then 0 < x else x < 0

theorem Strict.mix {b : Bool} {L : Form} {x y : Pt} {t : ℝ}
    (u : 0 < t) (v : t < 1) (hx : Strict b (L.val x)) (hy : Strict b (L.val y)) :
    Strict b (L.val (Gate.mix x y t)) := by
  rw [affine]
  have h := sub_pos.mpr v
  cases b
  · exact add_neg (mul_neg_of_pos_of_neg h hx) (mul_neg_of_pos_of_neg u hy)
  · exact add_pos (mul_pos h hx) (mul_pos u hy)

def Conv (D : Pt → Prop) := ∀ x y, D x → D y → ∀ t : ℝ, 0 < t → t < 1 → D (mix x y t)
def plane (_ : Pt) := True
def line (l : Form) (x : Pt) := l.val x = 0

theorem convex_line (l : Form) : Conv (line l) := by
  intro x y a b t _ _
  unfold line at *
  rw [affine,a,b,mul_zero,mul_zero,add_zero]

variable (F : I → Form)

/-- Pad unused rows with false to count only distinct strict sign vectors. -/
def cells (S : Finset I) (D : Pt → Prop) : Finset (I → Bool) :=
  univ.filter fun v => (∀ j, j ∉ S → v j = false) ∧
    ∃ x, D x ∧ ∀ j ∈ S, Strict (v j) ((F j).val x)

theorem mem {S : Finset I} {D : Pt → Prop} {v : I → Bool} :
    v ∈ cells F S D ↔ (∀ j, j ∉ S → v j = false) ∧
    ∃ x, D x ∧ ∀ j ∈ S, Strict (v j) ((F j).val x) := by simp only [cells,mem_filter,mem_univ,true_and]

theorem empty (D : Pt → Prop) : (cells F ∅ D).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  funext j
  exact ((mem F |>.mp ha).1 j (by simp)).trans ((mem F |>.mp hb).1 j (by simp)).symm

def cut (S : Finset I) (D : Pt → Prop) (i : I) (b : Bool) :=
  cells F S (fun x => D x ∧ Strict b ((F i).val x))

/-- Only patterns cut on both sides can increase the count. -/
theorem step {D : Pt → Prop} {S : Finset I} {i : I} (hi : i ∉ S) :
    (cells F (insert i S) D).card ≤ (cells F S D).card +
      (cut F S D i true ∩ cut F S D i false).card := by
  let addBit (b : Bool) (v : I → Bool) := Function.update v i b
  have sub : cells F (insert i S) D ⊆
      (cut F S D i true).image (addBit true) ∪ (cut F S D i false).image (addBit false) := by
    intro v hv
    obtain ⟨pad,x,dx,ok⟩ := (mem F).mp hv
    have hit : v ∈ (cut F S D i (v i)).image (addBit (v i)) := by
      refine mem_image.mpr ⟨Function.update v i false, (mem F).mpr ⟨?_,x,⟨dx,ok i (by simp)⟩,?_⟩,?_⟩
      · intro j hj
        by_cases e : j = i
        · subst j
          exact Function.update_self _ _ _
        · simpa [e] using pad j (by simp [e,hj])
      · intro j hj
        have e : j ≠ i := by rintro rfl; contradiction
        simpa [e] using ok j (mem_insert_of_mem hj)
      · funext j
        by_cases e : j = i <;> simp [addBit,e]
    cases e : v i <;> rw [e] at hit
    · exact mem_union_right _ hit
    · exact mem_union_left _ hit
  have one (b) : cut F S D i b ⊆ cells F S D := by
    intro v hv
    obtain ⟨pad,x,h,ok⟩ := (mem F).mp hv
    exact (mem F).mpr ⟨pad,x,h.1,ok⟩
  have old := card_le_card (union_subset (one true) (one false))
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  refine (Nat.add_le_add card_image_le card_image_le).trans ?_
  rw [← card_union_add_card_inter]
  exact Nat.add_le_add_right old _

theorem split_cell {D : Pt → Prop} (cv : Conv D) {S : Finset I} {i : I} {v : I → Bool}
    (hv : v ∈ cut F S D i true ∩ cut F S D i false) :
    (∃ a b, D a ∧ D b ∧ (F i).val a * (F i).val b < 0) ∧
    v ∈ cells F S (fun x => D x ∧ (F i).val x = 0) := by
  obtain ⟨l,r⟩ := mem_inter.mp hv
  obtain ⟨pad,a,⟨da,pa⟩,ha⟩ := (mem F).mp l
  obtain ⟨_,b,⟨db,nb⟩,hb⟩ := (mem F).mp r
  have diff : (F i).val a * (F i).val b < 0 := mul_neg_of_pos_of_neg pa nb
  obtain ⟨t,u,w,e⟩ := zeroMix diff
  exact ⟨⟨a,b,da,db,diff⟩,(mem F).mpr ⟨pad,_,⟨cv _ _ da db t u w,e⟩,
    fun j hj => Strict.mix u w (ha j hj) (hb j hj)⟩⟩

theorem Strict.ne {b : Bool} {t : ℝ} (h : Strict b t) : t ≠ 0 := by
  cases b
  · exact ne_of_lt h
  · exact ne_of_gt h

theorem same_sign {D : Pt → Prop} {S : Finset I} {v w : I → Bool}
    (hv : v ∈ cells F S D) (hw : w ∈ cells F S D)
    (one : ∀ x y, D x → D y → x = y) : v = w := by
  obtain ⟨pv,x,dx,hx⟩ := (mem F).mp hv
  obtain ⟨pw,y,dy,hy⟩ := (mem F).mp hw
  obtain rfl := one x y dx dy
  funext j
  by_cases e : j ∈ S
  · specialize hx j e
    specialize hy j e
    cases a : v j <;> cases b : w j <;> simp [Strict,a,b] at * <;> linarith
  · exact (pv j e).trans (pw j e).symm

theorem line_step {l : Form} {z : Pt} (hz : l.val z ≠ 0) (S : Finset I) (i : I) :
    (cut F S (line l) i true ∩ cut F S (line l) i false).card ≤ 1 := by
  apply card_le_one.mpr
  intro v hv w hw
  obtain ⟨⟨a,b,ha,hb,ab⟩,u⟩ := split_cell F (convex_line l) hv
  exact same_sign F u (split_cell F (convex_line l) hw).2
    (fun _ _ x y => Gate.unique hz ha hb ab x.1 y.1 x.2 y.2)

theorem line_bound {l : Form} {z : Pt} (hz : l.val z ≠ 0) (S : Finset I) :
    (cells F S (line l)).card ≤ S.card + 1 := by
  induction S using Finset.induction_on with
  | empty => exact empty F _
  | @insert i S ne ih =>
    rw [card_insert_of_notMem ne]
    exact (step F ne).trans (Nat.add_le_add ih (line_step F hz S i))

def count (n : ℕ) := 1 + n + n.choose 2

theorem next_count (n : ℕ) : count (n+1) = count n + (n+1) := by
  unfold count
  rw [Nat.choose_succ_succ, Nat.choose_one_right, show Nat.succ 1 = 2 from rfl]
  omega

theorem plane_cut (S : Finset I) (i : I) :
    (cut F S plane i true ∩ cut F S plane i false).card ≤ S.card + 1 := by
  let C := cut F S plane i true ∩ cut F S plane i false
  by_cases h : C.Nonempty
  · obtain ⟨v,hv⟩ := h
    have cv : Conv plane := fun _ _ _ _ _ _ _ => trivial
    obtain ⟨a,b,_,_,d⟩ := (split_cell F cv hv).1
    have sub : C ⊆ cells F S (line (F i)) := by
      intro w hw
      obtain ⟨p,x,u,s⟩ := (mem F).mp (split_cell F cv hw).2
      exact (mem F).mpr ⟨p,x,u.2,s⟩
    exact (card_le_card sub).trans (line_bound F (nonzero_end d) S)
  · change C.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    omega

theorem plane_bound (S : Finset I) :
    (cells F S plane).card ≤ count S.card := by
  induction S using Finset.induction_on with
  | empty => simpa [count] using empty F plane
  | @insert i S ne ih =>
    rw [card_insert_of_notMem ne,next_count]
    exact (step F ne).trans (Nat.add_le_add ih (plane_cut F S i))

/-- Deleting any one row of an extremal family leaves all possible
intervals on that row. It must genuinely separate two points. -/
theorem full_line (maximal : count (Fintype.card I) ≤ (cells F univ plane).card) (i : I) :
    (∃ a b, (F i).val a * (F i).val b < 0) ∧
      (univ.erase i).card + 1 ≤ (cells F (univ.erase i) (line (F i))).card := by
  let S := univ.erase i
  have e : insert i S = univ := insert_erase (mem_univ i)
  have ne : i ∉ S := notMem_erase _ _
  have n : Fintype.card I = S.card + 1 := by rw [← card_univ,← e,card_insert_of_notMem ne]
  rw [n,next_count,← e] at maximal
  have big := maximal.trans (step F ne)
  have h : S.card + 1 ≤ (cut F S plane i true ∩ cut F S plane i false).card := by
    have := plane_bound F S
    omega
  have cv : Conv plane := fun _ _ _ _ _ _ _ => trivial
  obtain ⟨v,hv⟩ := card_pos.mp (lt_of_lt_of_le (Nat.succ_pos _) h)
  obtain ⟨a,b,_,_,d⟩ := (split_cell F cv hv).1
  refine ⟨⟨a,b,d⟩,h.trans (card_le_card ?_)⟩
  intro w hw
  obtain ⟨p,x,u,s⟩ := (mem F).mp (split_cell F cv hw).2
  exact (mem F).mpr ⟨p,x,u.2,s⟩

/-- Every pair meets once, and its intersection is strictly off every other row. -/
theorem simple (maximal : count (Fintype.card I) ≤ (cells F univ plane).card)
    (i j : I) (ne : j ≠ i) :
    ∃ x, (F i).val x = 0 ∧ (F j).val x = 0 ∧
      (∀ y, (F i).val y = 0 → (F j).val y = 0 → y = x) ∧
      ∀ k, k ≠ i → k ≠ j → (F k).val x ≠ 0 := by
  obtain ⟨⟨a,b,d⟩,full⟩ := full_line F maximal i
  let S := (univ.erase i).erase j
  have e : insert j S = univ.erase i := insert_erase (mem_erase.mpr ⟨ne,mem_univ j⟩)
  have hj : j ∉ S := notMem_erase _ _
  rw [← e,card_insert_of_notMem hj] at full
  have big := full.trans (step F hj)
  have old := line_bound F (nonzero_end d) S
  have pos : 0 < (cut F S (line (F i)) j true ∩ cut F S (line (F i)) j false).card := by omega
  obtain ⟨v,hv⟩ := card_pos.mp pos
  obtain ⟨⟨p,q,hp,hq,pq⟩,hw⟩ := split_cell F (convex_line (F i)) hv
  obtain ⟨_,x,⟨u,w⟩,signs⟩ := (mem F).mp hw
  exact ⟨x,u,w,fun y r s => Gate.unique (nonzero_end d) hp hq pq r u s w,
    fun k ki kj => (signs k (by simp [S,ki,kj])).ne⟩

end MRCN.Arrangement
