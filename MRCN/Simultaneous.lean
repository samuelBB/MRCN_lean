import MRCN.Fence
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace MRCN.Model
open Cells Bypass Tilt Finset
open scoped Classical

def assign {h : ℕ} (o i a q p j t d : Block) (b l r u : Slots.Id h → Block) :
    Slots.Face h → Block
  | .inl n => match n.val with
    | 0 => o
    | 1 => i
    | 2 => a
    | 3 => q
    | 4 => p
    | 5 => j
    | 6 => t
    | _ => d
  | .inr (w,n) => match n.val with
    | 0 => b w
    | 1 => l w
    | 2 => r w
    | _ => u w

/-- Three reverse layers and a free layer. At each step the finite set
of protected signs includes the sides of ALL previously chosen consumers. -/
theorem chain (h : ℕ) : ∃ A : Slots.Atlas h, ∀ i j : Slots.Id h,
    i < j → OnNine (A.B (.inr (i,3))) (A.C j) := by
  obtain ⟨d,gd,ed⟩ := gate twoGate (fence h)
  choose u gu eu using fun n : Slots.Id h => gate (result (large n)) (fence h)
  let F := fence h ∪ (sides d ∪ family u)
  have baseF : fence h ⊆ F := subset_union_left
  have sd : sides d ⊆ F := Subset.trans subset_union_left subset_union_right
  have su (n) : sides (u n) ⊆ F := (member u n).trans
    (Subset.trans subset_union_right subset_union_right)
  obtain ⟨t,gt,et⟩ := gate tGate F
  choose l gl el using fun n : Slots.Id h => gate (lift (large n)) F
  choose r gr er using fun n : Slots.Id h => gate (direction (large n)) F
  let H := F ∪ (sides t ∪ (family l ∪ family r))
  have fh : F ⊆ H := subset_union_left
  have st : sides t ⊆ H := Subset.trans subset_union_left subset_union_right
  have lr : family l ∪ family r ⊆ H := Subset.trans subset_union_right subset_union_right
  have sl (n) : sides (l n) ⊆ H := (member l n).trans (Subset.trans subset_union_left lr)
  have sr (n) : sides (r n) ⊆ H := (member r n).trans (Subset.trans subset_union_right lr)
  obtain ⟨p,gp,ep⟩ := gate pGate H
  obtain ⟨j,gj,ej⟩ := gate jGate H
  let K := H ∪ (sides p ∪ sides j)
  have hk : H ⊆ K := subset_union_left
  have sp : sides p ⊆ K := Subset.trans subset_union_left subset_union_right
  have sj : sides j ⊆ K := Subset.trans subset_union_right subset_union_right
  have fk := fh.trans hk
  have incl := baseF.trans fk
  obtain ⟨o,go⟩ := free O K
  obtain ⟨i,gi⟩ := free I K
  obtain ⟨a,ga⟩ := free A K
  obtain ⟨q,gq⟩ := free Q K
  choose b gb using fun n : Slots.Id h => free (v n) K
  have gO := go.narrow incl
  have gI := gi.narrow incl
  have gP := gp.narrow (baseF.trans fh)
  have gV (n) := (gb n).narrow incl
  refine ⟨{
    B := assign o i a q p j t d b l r u
    T := line h
    C := sep
    pierces := ?_
    cuts := cuts gO gI
    links := links gO gI
    pGate := ep.build (ga.sees sp) (gq.sees sp) (go.sees sp) (gi.sees sp)
    jGate := ej.build (go.sees sj) (ga.sees sj) (gi.sees sj) (gq.sees sj)
    tGate := et.build (gp.sees st) (gj.sees st) (ga.sees (st.trans hk)) (gi.sees (st.trans hk))
    dGate := ed.build (gt.sees sd) (gq.sees (sd.trans fk)) (go.sees (sd.trans fk)) (gi.sees (sd.trans fk))
    p01 := gP.pos (has h 1) (by change 0 < (cut (1/2)).val P;norm_num [cut,Form.val,P])
    p12 := gP.neg (has h 2) (by change (cut (3/2)).val P < 0;norm_num [cut,Form.val,P])
    d12 := gd.pos (has h 2) (by change 0 < (cut (3/2)).val D;norm_num [cut,Form.val,D])
    dlo := gd.neg (has h 3) (by change (cut 3).val D < 0;norm_num [cut,Form.val,D])
    lift := fun n => (el n).build (go.sees ((sl n).trans hk)) (ga.sees ((sl n).trans hk))
      ((gb n).sees ((sl n).trans hk)) (gq.sees ((sl n).trans hk))
    direction := fun n => (er n).build ((gb n).sees ((sr n).trans hk)) (ga.sees ((sr n).trans hk))
      (gi.sees ((sr n).trans hk)) (gq.sees ((sr n).trans hk))
    result := fun n => (eu n).build ((gl n).sees (su n)) ((gr n).sees (su n))
      (go.sees ((su n).trans fk)) (gi.sees ((su n).trans fk))
    low := fun n => bottom (gV n)
    high := fun n => top (gV n)
    sqHigh := fun n => sqTop (j:=n) (gu n)
    before := fun n m e => before (i:=n) (j:=m) (gu n) e
    after := fun n => after (gV n)
  }, fun n m e => (gu n).neg (hasSep m)
    (high (sq_pos_of_pos (positive n)) (separated (show n.val < m.val from e)))⟩
  rintro ((_ | _) | n)
  · exact go.pierced rfl
  · exact gi.pierced rfl
  · exact (gb n).pierced rfl

theorem atlas (h : ℕ) : Nonempty (Slots.Atlas h) :=
  ⟨(chain h).choose⟩
end MRCN.Model

