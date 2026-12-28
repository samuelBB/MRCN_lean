import MRCN.BlockTimes
import MRCN.CapExpansion

/-! # Expanding the block events to the full witness
Append a base-72 digit for the position within a block. The horizontal
key needs one digit, the time of an increasing pair needs two. A repeated
block in such a pair must be a cap, so its diagonal event is certified.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000
namespace MRCN.Example.Witness.NodeTimes
open Split BlockTimes

private def appendPos (n : ℕ) (a : Node) := 72 * n + pos a

private theorem higher {i j : ℕ} {a b : Node} (h : i < j) :
    appendPos i a < appendPos j b := by
  have := bound a
  unfold appendPos
  omega

private theorem unpack {i j : ℕ} {a b : Node} (h : appendPos i a = appendPos j b) :
    i = j ∧ pos a = pos b := by
  have e : i = j := le_antisymm (le_of_not_gt (fun g => (higher g).ne h.symm))
    (le_of_not_gt (fun g => (higher g).ne h))
  exact ⟨e, Nat.add_left_cancel (e ▸ h : 72 * j + pos a = 72 * j + pos b)⟩

private theorem identify {a b : Node} (e : block a = block b) (p : pos a = pos b) :
    a = b := by
  by_contra n
  exact (duplicate e n).2 p

def column (a : Node) := appendPos (x (block a)) a

theorem column_injective : Function.Injective column := by
  intro a b h
  obtain ⟨e,p⟩ := unpack h
  exact identify (separated _ _ e) p

private theorem increasing {a b : Node} (h : column a < column b) :
    x (block a) < x (block b) ∨
      (block a = block b ∧ (block a).val < 16 ∧ pos a < pos b) := by
  rcases lt_trichotomy (x (block a)) (x (block b)) with l|e|g
  · exact .inl l
  · have eq := separated _ _ e
    refine .inr ⟨eq,(duplicate eq (ne_of_apply_ne column h.ne)).1,?_⟩
    unfold column appendPos at h
    rw [e] at h
    exact Nat.lt_of_add_lt_add_left h
  · exact (h.asymm (higher g)).elim

private theorem validPair {a b : Node} (h : column a < column b) :
    x (block a) < x (block b) ∨ (block a = block b ∧ (block a).val < 16) :=
  (increasing h).imp_right fun e => ⟨e.1,e.2.1⟩

private def stamp (a b : Node) :=
  appendPos (appendPos (time (block a) (block b)) a) b

def event (a b : Node) :=
  if column a < column b then stamp a b else stamp b a

theorem symmetric (a b : Node) : event a b = event b a := by
  rcases lt_trichotomy (column a) (column b) with h|h|h
  · simp [event,h,h.not_gt]
  · rw [column_injective h]
  · simp [event,h,h.not_gt]

theorem unique_event {a b c d : Node} (ab : column a < column b) (cd : column c < column d)
    (h : event a b = event c d) : a = c ∧ b = d := by
  simp only [event, if_pos ab, if_pos cd, stamp] at h
  obtain ⟨ij,bd⟩ := unpack h
  obtain ⟨eq,ac⟩ := unpack ij
  obtain ⟨u,v⟩ := BlockTimes.unique (validPair ab) (validPair cd) eq
  exact ⟨identify u ac,identify v bd⟩

private theorem earlier {a b c d : Node}
    (h : time (block a) (block b) < time (block c) (block d)) :
    stamp a b < stamp c d :=
  higher (higher h)

private theorem left_digit {a b c : Node} (e : block a = block b) (p : pos a < pos b) :
    stamp a c < stamp b c := by
  unfold stamp appendPos
  rw [e]
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left p _) (by decide)) _

private theorem right_digit {a b c : Node} (e : block b = block c) (p : pos b < pos c) :
    stamp a b < stamp a c := by
  unfold stamp appendPos
  rw [e]
  exact Nat.add_lt_add_left p _

private theorem forward {a b c : Node} (l : stamp a b < stamp a c)
    (r : stamp a c < stamp b c) (s : side a b c = true) :
    ((stamp a b < stamp a c ∧ stamp a c < stamp b c) ∨
     (stamp b c < stamp a c ∧ stamp a c < stamp a b)) ∧
    side a b c = decide (stamp a b < stamp b c) :=
  ⟨.inl ⟨l,r⟩,s.trans (decide_eq_true (l.trans r)).symm⟩

/-- The time of the outer pair is strictly between the other two.
The direction of the inequalities recovers the original radial turn. -/
theorem triples {a b c : Node} (ab : column a < column b) (bc : column b < column c) :
    ((event a b < event a c ∧ event a c < event b c) ∨
     (event b c < event a c ∧ event a c < event a b)) ∧
    side a b c = decide (event a b < event b c) := by
  simp only [event,if_pos ab,if_pos bc,if_pos (ab.trans bc)]
  rcases increasing ab with i|⟨e,cap,p⟩ <;> rcases increasing bc with j|⟨f,cap',q⟩
  · -- Three distinct blocks. Only the leading digits matter.
    obtain ⟨order,sign⟩ := BlockTimes.triples _ _ _ i j
    rw [away (ne_of_apply_ne x i.ne) (ne_of_apply_ne x (i.trans j).ne)
      (ne_of_apply_ne x j.ne),sign]
    rcases order with ⟨l,r⟩|⟨l,r⟩
    · have u : stamp a b < stamp a c := earlier l
      have v : stamp a c < stamp b c := earlier r
      exact ⟨.inl ⟨u,v⟩,by simp [l.trans r,u.trans v]⟩
    · have u : stamp b c < stamp a c := earlier l
      have v : stamp a c < stamp a b := earlier r
      exact ⟨.inr ⟨u,v⟩,by simp [(l.trans r).not_gt,(u.trans v).not_gt]⟩
  · -- The right cap's tangent follows the inter-block event.
    refine forward (right_digit f q) (earlier ?_) ?_
    · rw [← f]
      exact (tangent _ _ i).2 cap'
    · rw [twin (ne_of_apply_ne x i.ne) f,decide_eq_true q]
  · -- The left cap's tangent precedes the inter-block event.
    refine forward (earlier ?_) (left_digit e p) ?_
    · rw [← e] at j ⊢
      exact (tangent _ _ j).1 cap
    · have ac : block a ≠ block c := e ▸ ne_of_apply_ne x j.ne
      rw [first e (ne_of_apply_ne column ab.ne) ac,decide_eq_true p]
  · -- Within one cap both comparisons are decided by position.
    refine forward (right_digit f q) (left_digit e p) ?_
    simp only [side,turn,key,dir,if_pos e,if_pos (e.trans f),if_pos cap,
      if_pos p,if_pos (p.trans q),decide_eq_true q]
    rfl

end MRCN.Example.Witness.NodeTimes
