import MRCN.Flood
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace MRCN.Split.Chain
open Finset Band
open scoped Classical
variable {V I : Type} (G : I → Pair V)

structure State where
  X : Type
  E : Type
  [fx : Fintype X]
  [fe : Fintype E]
  [dx : DecidableEq X]
  schedule : List E
  covers : ∀ i, i ∈ schedule
  length : schedule.length = Fintype.card E
  edges : E → Pair X
  p : X
  q : X

attribute [instance] State.fx State.fe State.dx

namespace State
variable (A : State)
def size := Fintype.card A.E
def val := mc A.edges
def pending := missing A.edges A.p
def valid := Ready A.edges A.p A.q
def outside (i : A.E) := ¬Same A.edges A.p (A.edges i).1
def step (i : A.E) : State where
  X := A.X ⊕ Bool
  E := Option (A.E ⊕ Bool)
  schedule := none :: (A.schedule.map (fun j => some (Sum.inl j)) ++
    [some (.inr false),some (.inr true)])
  covers := by
    rintro (_|(j|(_|_))) <;> simp [A.covers]
  length := by simp [A.length,Fintype.card_option,Fintype.card_sum]
  edges := grow A.edges i A.q
  p := .inl A.p
  q := R

theorem next (a : A.valid) (i : A.E) (h : A.outside i) :
    (A.step i).valid ∧ (A.step i).val = A.val + 3 ∧
    (A.step i).pending + 1 ≤ A.pending ∧ (A.step i).size = A.size + 3 := by
  have r := advance A.edges A.p A.q a i h
  exact ⟨r.1,r.2,decreases A.edges i A.p A.q a.connected h,by
    simp [size,step,Fintype.card_option,Fintype.card_sum]⟩

/-- Uses only the graph and the remaining step budget. -/
def run : ℕ → State → State
  | 0, A => A
  | n+1, A => match search A.edges A.p A.schedule with
    | some i => run n (A.step i)
    | none => A

theorem done_if (a : A.valid) (h : ¬∃ i, A.outside i) : linked A.edges :=
  finished A.edges A.p A.q a (fun i => by_contra fun e => h ⟨i,e⟩)

theorem run_spec (n : ℕ) (a : A.valid) (f : A.pending ≤ n) :
    let B := run n A
    B.valid ∧ linked B.edges ∧ ∃ j ≤ n, B.size = A.size + 3*j ∧ B.val = A.val + 3*j := by
  induction n generalizing A with
  | zero =>
    have h : ¬∃ i, A.outside i := by
      rintro ⟨i,b⟩
      have z := (A.next a i b).2.2.1
      omega
    exact ⟨a,A.done_if a h,0,le_rfl,rfl,rfl⟩
  | succ n ih =>
    rw [run]
    split
    · rename_i h
      rename_i i
      obtain ⟨u,v,w,t⟩ := A.next a i (found A.edges A.p h)
      obtain ⟨b,c,j,l,e,g⟩ := ih _ u (by omega)
      exact ⟨b,c,j+1,by omega,by omega,by omega⟩
    · rename_i h
      exact ⟨a,finished _ _ _ a (exhausted A.edges A.p A.covers h),0,by omega,rfl,rfl⟩
end State

variable [Fintype V] [Fintype I] (i : I)
def seed : State where
  X := V ⊕ Bool
  E := I ⊕ Bool
  schedule := (univ : Finset (I ⊕ Bool)).toList
  covers := by simp
  length := by simp
  edges := path G i
  p := L
  q := R

def build := State.run (Fintype.card I - 1) (seed G i)

theorem preprocess (g : Graph.Simple G) (cub : ∀ v, degree G v = 3) :
    let A := build G i
    let m := Fintype.card I
    A.valid ∧ linked A.edges ∧ m ≤ A.size ∧ A.size ≤ 4*m ∧
      A.val = mc G + (A.size - m) ∧ ∃ j < m, A.size = m + 2 + 3*j := by
  have f : (seed G i).pending + 1 ≤ Fintype.card I := start_missing G i
  have r : (seed G i).size = Fintype.card I + 2 := by simp [State.size,seed,Fintype.card_sum]
  have e : (seed G i).val = mc G + 2 := path_mc G i
  obtain ⟨a,b,j,t,u,v⟩ := State.run_spec (seed G i) (Fintype.card I - 1)
    (initial G g cub i) (by omega)
  dsimp only [build]
  exact ⟨a,b,by omega,by omega,by omega,j,by omega,by omega⟩
end MRCN.Split.Chain
