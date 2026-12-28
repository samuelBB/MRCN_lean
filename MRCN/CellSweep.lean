import MRCN.CellReduction
import MRCN.StraightCuts

set_option autoImplicit false
set_option maxHeartbeats 500000
namespace MRCN.Arrangement.Sweep

abbrev Event (n : ℕ) := Fin (n.choose 2)
abbrev Cell (n : ℕ) := Fin (n+1) ⊕ Event n
variable {n : ℕ}

/-- Rank snapshots of a simple wiring. For each event only its pair's
order before and after is needed. Other adjacencies are immaterial here. -/
structure Wiring (n : ℕ) where
  initial : Fin n ≃ Fin n
  after : Event n → Fin n ≃ Fin n
  lo : Event n → Fin n
  hi : Event n → Fin n
  start : ∀ e, initial (lo e) < initial (hi e)
  earlier : ∀ d e, d < e → after d (lo e) < after d (hi e)
  swapped : ∀ e, after e (hi e) < after e (lo e)
  top : Fin n → Bool

variable (w : Wiring n)

/-- Read all initial cuts, then just the new cut immediately above
the newly lower member of each crossing pair. -/
def below (x : Cell n) (i : Fin n) : Bool :=
  match x with
  | .inl k => decide ((w.initial i).val < k.val)
  | .inr e => decide (w.after e i ≤ w.after e (w.hi e))

def table (x : Cell n) (i : Fin n) := below w x i == w.top i

theorem fresh (x : Cell n) (e : Event n)
    (before : ∀ d, x = Sum.inr d → d < e) : below w x ≠ below w (.inr e) := by
  intro eq
  have l := congrFun eq (w.lo e)
  have h := congrFun eq (w.hi e)
  have no := (w.swapped e).not_ge
  cases x with
  | inl k =>
    simp [below,no] at l h
    have a := w.start e
    omega
  | inr d =>
    simp [below,no] at l h
    exact (w.earlier d e (before d rfl)).not_gt (lt_of_le_of_lt h l)

theorem injective : Function.Injective (below w) := by
  rintro (a|a) (b|b) h
  · have mono (i j : Fin (n+1)) (e : below w (.inl i) = below w (.inl j)) : i ≤ j := by
      by_contra! gt
      let k : Fin n := ⟨j.val,by omega⟩
      have same := congrFun e (w.initial.symm k)
      simp [below,k] at same
      omega
    exact congrArg Sum.inl (le_antisymm (mono a b h) (mono b a h.symm))
  · exact (fresh w _ b (by simp) h).elim
  · exact (fresh w _ a (by simp) h.symm).elim
  · rcases lt_trichotomy a b with u|u|u
    · exact (fresh w (.inr a) b (by simp [u]) h).elim
    · rw [u]
    · exact (fresh w (.inr b) a (by simp [u]) h.symm).elim

theorem complete : Complete (table w) := by
  constructor
  · intro x y eq
    apply injective w
    funext i
    have hi := congrFun eq i
    cases e : w.top i <;> simpa [table,e] using hi
  · simp [Cell,Event,count,add_comm]

def upper (n : ℕ) : Cell n := .inl (Fin.last n)
def lower (n : ℕ) : Cell n := .inl 0

theorem opposite (i : Fin n) : table w (lower n) i = !table w (upper n) i := by
  simp [table,below,lower,upper,(w.initial i).isLt]

theorem normalized (x : Cell n) (i : Fin n) :
    normalize (table w) (upper n) x i = below w x i := by
  have ht : table w (upper n) i = w.top i := by
    simp [table,below,upper,(w.initial i).isLt]
  rw [normalize,ht,table]
  cases below w x i <;> cases w.top i <;> decide

theorem reduction [NeZero n] :
    let W := rows (table w) (upper n)
    Graph.Simple (Graph.ends W (.inr true) (.inr false)) ∧
    ((∃ F, homogeneous F = topes (patterns (table w))) ↔
      ∃ d : Graph.Vertex W → Pt, Graph.gp d ∧
        target W ≤ Graph.properCount W (.inr true) (.inr false) d) :=
  graph_iff (complete w) (opposite w)

theorem maximum_iff [NeZero n] :
    let W := rows (table w) (upper n)
    (∃ F, homogeneous F = topes (patterns (table w))) ↔
      target W ≤ (Split.opt Split.straight (Graph.ends W (.inr true) (.inr false)) : ℝ) := by
  let W := rows (table w) (upper n)
  let G := Graph.ends W (.inr true) (.inr false)
  obtain ⟨y,g,eq,best⟩ := Split.straight_opt G
  refine (reduction w).2.trans ?_
  constructor
  · rintro ⟨d,_,h⟩
    exact h.trans ((best d).trans_eq eq)
  · intro h
    exact ⟨y,g.gp,h.trans_eq eq.symm⟩

end MRCN.Arrangement.Sweep
