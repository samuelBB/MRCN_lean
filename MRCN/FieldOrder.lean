import MRCN.FieldBridge

/-! Reuse the consumed input stack to put the tagged records in input
order. The accepting control doubles as a transfer loop. -/
set_option autoImplicit false
namespace MRCN.FieldMachine
open State Split.InputParser

def orderStep (c : Config) : Config :=
  match c.state with
  | accept => match c.output with
    | [] => c
    | b::bs => ⟨accept,b::c.input,c.tickets,bs⟩
  | _ => step c

/-- Logical projection only. Undo transfers to compare with the framing machine. -/
private def project (c : Config) : Config :=
  if c.state = accept then ⟨accept,[],c.tickets,c.input.reverse ++ c.output⟩ else c

private theorem simulate (c : Config) : project (orderStep c) = step (project c) := by
  obtain ⟨s,i,t,o⟩ := c
  cases s <;> cases i <;> cases t <;> cases o <;>
    simp [project,orderStep,step] <;> split <;> simp

private theorem projection (bs : List Bool) (k : ℕ) :
    project (orderStep^[k] (start bs)) = step^[k] (start bs) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',simulate,ih,Function.iterate_succ_apply']

private theorem same_space (c : Config) : space (project c) = space c := by
  unfold project
  split <;> simp [space]
  omega

private theorem drain (i o : List Bool) (t : List Unit) (k : ℕ) (h : o.length ≤ k) :
    orderStep^[k] ⟨accept,i,t,o⟩ = ⟨accept,o.reverse ++ i,t,[]⟩ := by
  induction o generalizing i k with
  | nil => exact Function.iterate_fixed (by rfl) k
  | cons b o ih =>
    cases k with
    | zero => simp at h
    | succ k =>
      rw [Function.iterate_succ_apply]
      simpa using ih (b::i) k (by simpa using h)

def orderedTime (bs : List Bool) := 13*bs.length+4
def ordered (bs : List Bool) := orderStep^[orderedTime bs] (start bs)

theorem ordered_storage (bs : List Bool) (k : ℕ) :
    space (orderStep^[k] (start bs)) ≤ 7*bs.length+2 := by
  rw [← same_space,projection]
  by_cases h : k ≤ time bs
  · exact storage bs k h
  have halt : step (run bs) = run bs := by
    have a := run_spec bs
    rcases e : (records readField bs bs).1 with _ | ⟨fs,_ | ⟨b,s⟩⟩ <;>
      simp only [e] at a <;> simp [step,a]
  rw [← Nat.sub_add_cancel (le_of_not_ge h),Function.iterate_add_apply]
  change space (step^[_] (run bs)) ≤ _
  rw [Function.iterate_fixed halt]
  exact storage bs _ le_rfl

theorem ordered_eq (bs : List Bool) :
    ordered bs = if (run bs).state = accept then
      ⟨accept,(run bs).output.reverse,(run bs).tickets,[]⟩ else run bs := by
  have a := projection bs (time bs)
  change _ = run bs at a
  have h := ordered_storage bs (time bs)
  unfold ordered
  rw [show orderedTime bs = (7*bs.length+2) + time bs by unfold orderedTime time; omega,
    Function.iterate_add_apply]
  have r := run_spec bs
  have stop : (run bs).state = accept ∨ (run bs).state = reject := by
    rcases e : (records readField bs bs).1 with _ | ⟨fs,_ | ⟨b,s⟩⟩ <;>
      simp only [e] at r <;> simp [r]
  rw [← a] at stop ⊢
  generalize orderStep^[time bs] (start bs) = c at stop h ⊢
  obtain ⟨s,i,t,o⟩ := c
  have state_eq (d : Config) : (project d).state = d.state := by
    unfold project
    split
    · exact (by assumption : d.state = accept).symm
    · rfl
  rw [state_eq] at stop
  dsimp only at stop
  rcases stop with e | e
  · subst s
    rw [drain i o t _ (by unfold space at h; dsimp at h; omega)]
    simp [project]
  · subst s
    rw [Function.iterate_fixed (show orderStep ⟨reject,i,t,o⟩ = ⟨reject,i,t,o⟩ from rfl)]
    simp [project]

def orderedFields (bs : List Bool) : Option (List Field × List Bool) :=
  let c := ordered bs
  if c.state = accept then some (unpack c.input [],[]) else none

theorem orderedFields_eq (bs : List Bool) : orderedFields bs = fields bs := by
  simp only [orderedFields,ordered_eq,fields]
  split <;> simp_all

end MRCN.FieldMachine
