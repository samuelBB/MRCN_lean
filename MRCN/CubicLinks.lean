import MRCN.BandDegrees
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace MRCN.Split.Band
open Finset
variable {V I : Type} {s : ℕ} (hs : 3 ≤ s)
def zeroIndex : Fin s := ⟨0,lt_of_lt_of_le (by decide : 0 < 3) hs⟩
def left : Nodes V s s := .inr (.inl (zeroIndex hs))
def right : Nodes V s s := .inr (.inr (zeroIndex hs))
def bridge (p q : V) (d : ℕ) : Option (Fin d) → Pair (Nodes V s s)
  | none => (.inl p,left hs)
  | some _ => (.inl q,right hs)

variable (G : I → Pair V) (p q : V) (d : ℕ)
def graph := output G (bridge hs p q d)

theorem simple (hd : d ≤ 1) (g : Graph.Simple G) :
    Graph.Simple (graph hs G p q d) := by
  have h := simple_core G hs g
  have unique (a b : Fin d) : a = b := by apply Fin.ext;omega
  refine ⟨?_,?_,?_⟩
  · rintro (i|(_|u))
    · exact h.1 i
    all_goals simp [graph,output,bridge,left,right]
  · rintro (i|a) (j|b) e
    · exact congrArg Sum.inl (h.2.1 e)
    · cases i <;> cases b <;> simp [graph,output,core,bridge,src,lift,strip,fan,joiner,left,right] at e
    · cases j <;> cases a <;> simp [graph,output,core,bridge,src,lift,strip,fan,joiner,left,right] at e
    · cases a <;> cases b <;> simp [graph,output,bridge,left,right] at e ⊢
      exact unique _ _
  · rintro (i|a) (j|b) e
    · exact h.2.2 i j e
    · cases i <;> cases b <;> simp [graph,output,core,bridge,src,lift,strip,fan,joiner,left,right] at e
    · cases j <;> cases a <;> simp [graph,output,core,bridge,src,lift,strip,fan,joiner,left,right] at e
    · cases a <;> cases b <;> simp [graph,output,bridge,left,right] at e

theorem through (P Q : Fin s → Prop) (e : ∀ i : Edges s, P (top i) ↔ Q (bot i)) :
    (∀ i, P i ↔ P (zeroIndex hs)) ∧ (∀ j, Q j ↔ P (zeroIndex hs)) := by
  have z (i : Fin s) (a : 0 < i.val) : P i ↔ Q i := by
    let j : Edges s := ⟨(i,0),by change i.val+0 ≠ 0;omega⟩
    have b : bot j = i := by apply Fin.ext;exact Nat.mod_eq_of_lt i.isLt
    exact (e j).trans (by rw [b])
  have next (i j : Fin s) (a : i.val+1 = j.val) : P i ↔ Q j := by
    let k : Edges s := ⟨(i,1),by change i.val+1 ≠ 0;omega⟩
    have b : bot k = j := by
      apply Fin.ext
      change (i.val+1) % s = j.val
      rw [a,Nat.mod_eq_of_lt j.isLt]
    exact (e k).trans (by rw [b])
  have path (n : ℕ) (l : n < s) : P ⟨n,l⟩ ↔ P (zeroIndex hs) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      exact (z _ (Nat.succ_pos n)).trans ((next ⟨n,by omega⟩ _ rfl).symm.trans (ih _))
  refine ⟨fun i => path i.val i.isLt,?_⟩
  intro j
  by_cases a : 0 < j.val
  · exact (z j a).symm.trans (path j.val j.isLt)
  let w : Fin s := ⟨s-1,by omega⟩
  let k : Edges s := ⟨(w,1),by change w.val+1 ≠ 0;omega⟩
  have b : bot k = j := by
    apply Fin.ext
    change (s-1+1)%s = j.val
    rw [show s-1+1=s by omega,Nat.mod_self];omega
  rw [← b]
  exact (e k).symm.trans (path w.val w.isLt)

theorem connected (a : linked G) : linked (graph hs G p q d) := by
  intro P e
  have r := through hs (fun i => P (.inr (.inl i))) (fun i => P (.inr (.inr i)))
    (fun i => e (.inl (.inr i)))
  have all (x) : P x ↔ P (left hs) := by
    rcases x with v|i|i
    · exact (a (fun v => P (.inl v)) (fun i => e (.inl (.inl i))) v p).trans (e (.inr none))
    · exact r.1 i
    · exact r.2 i
  exact fun x y => (all x).trans (all y).symm
end MRCN.Split.Band
