import MRCN.LayoutScore
set_option autoImplicit false
noncomputable section
namespace MRCN.Weighted
open Obstruction Strip Record Cells
open scoped Classical
variable {I V : Type} [Fintype I] (W : I → Row V)

/-- The row fields k,A,B are ignored. Only R and pos are part of the instance. -/
def Feasible := ∃ (z : V → Pt) (L : I → Form), ∀ i, Source.Genuine (L i) ∧
  Realized (W i) z (L i)

def exchange (f s : Bool) := if f then !s else s

theorem exchange_ne (f : Bool) : exchange f false ≠ exchange f true := by
  cases f <;> decide

theorem rotate (fit : Feasible W) :
    ∃ (w : V → Pt) (m c : I → ℝ) (f : I → Bool), ∀ i v, v ∈ (W i).R →
      if exchange (f i) ((W i).pos v) then m i*(w v).1+c i < (w v).2
      else (w v).2 < m i*(w v).1+c i := by
  obtain ⟨z,L,g⟩ := fit
  by_cases e : Nonempty I
  · obtain ⟨u,v,sep⟩ := Source.poles L (fun i => (g i).1)
    let f : I → Bool := fun i => decide ((L i).val u < 0)
    let F : I → Form := fun i => scale (if f i then -1 else 1) (L i)
    have poles (i) : (F i).val v < 0 ∧ 0 < (F i).val u := by
      rcases diffSide (sep i) with h|h
      · simp [F,f,scaled,h.1.not_gt,h.1,h.2]
      · simp [F,f,scaled,h.1,h.2]
    have ne : u ≠ v := by
      intro eq
      obtain ⟨i⟩ := e
      have k := poles i
      rw [eq] at k
      exact k.1.not_gt k.2
    obtain ⟨X,Y,t⟩ := verticalize ne
    choose m c a using fun i => t (F i) (poles i).1 (poles i).2
    refine ⟨fun i => (X (z i),Y (z i)),m,c,f,?_⟩
    intro i j hj
    have s : Strict (exchange (f i) ((W i).pos j)) ((F i).val (z j)) := by
      rw [show (F i).val (z j) = _ from scaled _ _ _]
      exact undo (b:=(W i).pos j) (f i) ((g i).2 j hj)
    have pos := sub_pos.mpr ((poles i).1.trans (poles i).2)
    unfold Strict at s
    split
    · exact fromPos pos (a i (z j)) (by rwa [if_pos ‹_›] at s)
    · exact fromNeg pos (a i (z j)) (by rwa [if_neg ‹_›] at s)
  · exact ⟨z,fun _ => 0,fun _ => 0,fun _ => false,fun i => (e ⟨i⟩).elim⟩

def ofs (ε : ℝ) (s : Bool) := if s then 3*ε/4 else ε/4

theorem offsets {ε : ℝ} (e : 0 < ε) (f : Bool) :
    (ε/2-ofs ε (exchange f false)) * (ε/2-ofs ε (exchange f true)) < 0 := by
  cases f <;> simp [ofs,exchange] <;>
    first | exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
          | exact mul_neg_of_neg_of_pos (by linarith) (by linarith)

theorem on_port {T ε : ℝ} {x y r q : Pt} (ht : 0 < T) (he : 0 < ε)
    (h : spans T x y) (hr : r.1 = T) (hq : inside T q) (s : Bool)
    (dif : r.2 - y.2 = ε/2-ofs ε s)
    (sig : if s then 0 < det x y q else det x y q < 0) : Cross x y q r := by
  apply traverse ht h hq (by rw [hr];constructor <;> linarith)
  rw [right h hr,dif]
  cases s
  · exact mul_neg_of_neg_of_pos sig (mul_pos (by positivity) (by simp [ofs];linarith))
  · exact mul_neg_of_pos_of_neg sig (mul_neg_of_pos_of_neg (by positivity) (by simp [ofs];linarith))
end MRCN.Weighted
