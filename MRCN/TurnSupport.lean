import MRCN.TurnSector

/-! # Supporting edges of finite acyclic order types
Insert z across the supporting edge ab. The rays at z preceding b
form a linear sector. Every one of them also precedes each ray after b.
Thus the first ray in the sector gives a new supporting edge.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 750000
namespace MRCN.Split.Turns
open Finset
variable {X : Type} (t : Turns X)

private theorem across {z a b x y : X} (ac : t.Acyclic) (n : [z,a,b,x].Nodup)
    (out : t.side z a b = false) (ax : t.side a b x = true)
    (bx : t.side z b x = false) (ny : [z,b,x,y].Nodup)
    (ay : y ≠ a → t.side a b y = true) (by' : t.side z b y = true) :
    t.side z x y = true := by
  have v := ac z a b x n
  simp at n ny
  by_cases e : y = a
  · subst y
    rw [t.last_rev z a x (by simp; grind)]
    grind
  have g := t.gp b z a x y (by simp; grind)
  rw [t.last_rev a b x (by simp; grind),t.rev z b y (by simp; grind),
    t.cyc b x y (by simp; grind),t.cyc a b z (by simp; grind),
    t.cyc z a b (by simp; grind),t.cyc b y a (by simp; grind),
    t.cyc a b y (by simp; grind),t.rev z b x (by simp; grind),
    ax,by',out,ay e,bx] at g
  have h := ac z b x y (by simp; grind)
  unfold varied at g
  grind

def Supports (S : Finset X) (a b : X) : Prop :=
  a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ ∀ x ∈ S, x ≠ a → x ≠ b → t.side a b x = true

private theorem replace_edge [DecidableEq X] {S : Finset X} {z a b : X}
    (ac : t.Acyclic) (hz : z ∉ S) (h : t.Supports S a b) (out : t.side z a b = false) :
    ∃ x, t.Supports (insert z S) z x := by
  obtain ⟨ha,hb,ab,left⟩ := h
  have zb : z ≠ b := by grind
  let F := S.filter fun x => x = b ∨ t.side z b x = false
  have mem (x) : x ∈ F ↔ x ∈ S ∧ (x = b ∨ t.side z b x = false) := mem_filter
  have no : z ∉ F := fun e => hz ((mem z).mp e).1
  have lin := t.sector zb no false (fun x hx ne => ((mem x).mp hx).2.resolve_left ne)
  obtain ⟨x,hx,first⟩ := t.first_ray no lin ⟨b,(mem b).mpr ⟨hb,.inl rfl⟩⟩
  obtain ⟨xs,xb⟩ := (mem x).mp hx
  refine ⟨x,mem_insert_self _ _,mem_insert_of_mem xs,by grind,?_⟩
  intro y hy yz yx
  have ys := (mem_insert.mp hy).resolve_left yz
  by_cases yn : y ∈ F
  · exact first y yn yx
  have yb : y ≠ b := fun e => yn ((mem y).mpr ⟨ys,.inl e⟩)
  have side : t.side z b y = true := by
    have n : t.side z b y ≠ false := fun e => yn ((mem y).mpr ⟨ys,.inr e⟩)
    grind
  by_cases eq : x = b
  · rwa [eq]
  have s := xb.resolve_left eq
  have xa : x ≠ a := by
    rintro rfl
    rw [t.last_rev z x b (by simp; grind),out] at s
    contradiction
  exact t.across ac (by simp; grind) out (left x xs xa eq) s (by simp; grind)
    (fun ne => left y ys ne yb) side

theorem supporting_edge (ac : t.Acyclic) (S : Finset X) (size : 1 < S.card) :
    ∃ a b, t.Supports S a b := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at size
  | @insert z S hz ih =>
    rw [card_insert_of_notMem hz] at size
    by_cases many : 1 < S.card
    · obtain ⟨a,b,h⟩ := ih many
      by_cases e : t.side a b z = true
      · refine ⟨a,b,mem_insert_of_mem h.1,mem_insert_of_mem h.2.1,h.2.2.1,?_⟩
        intro y hy ya yb
        rcases mem_insert.mp hy with rfl|ys
        · exact e
        · exact h.2.2.2 y ys ya yb
      have za : z ≠ a := fun eq => hz (eq.symm ▸ h.1)
      have zb : z ≠ b := fun eq => hz (eq.symm ▸ h.2.1)
      have out : t.side z a b = false := by
        rw [← t.cyc z a b (by simp [za,zb,h.2.2.1])]
        grind
      exact ⟨z,t.replace_edge ac hz h out⟩
    obtain ⟨a,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
    simp at hz
    exact ⟨z,a,by simp [Supports,hz]⟩

end MRCN.Split.Turns
