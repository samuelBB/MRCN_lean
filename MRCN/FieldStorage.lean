import MRCN.FieldReader
set_option autoImplicit false
namespace MRCN.FieldMachine
open State Split.InputParser Incidence.Wiring

def space (c : Config) := c.input.length + c.tickets.length + c.output.length

theorem step_space (c : Config) : space (step c) ≤ space c + 1 := by
  obtain ⟨s,i,t,o⟩ := c
  cases s <;> simp only [space,step] <;> (try split) <;> (try simp only [List.length_cons]) <;> omega

def start (bs : List Bool) : Config := ⟨marker,bs,[],[]⟩
def time (bs : List Bool) := 6*bs.length+2
def run (bs : List Bool) := step^[time bs] (start bs)

theorem storage (bs : List Bool) (k : ℕ) (h : k ≤ time bs) :
    space (step^[k] (start bs)) ≤ 7*bs.length+2 := by
  have bound : space (step^[k] (start bs)) ≤ bs.length+k := by
    clear h
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (step_space _).trans (Nat.succ_le_succ ih)
  unfold time at h
  omega

private theorem stable {bs : List Bool} {c : Config}
    (e : Within (start bs) c ((records readField bs bs).2+1))
    (s : step c = c) : run bs = c := by
  obtain ⟨k,h,p⟩ := e
  have a := reader_charge bs bs
  have b : k ≤ time bs := by unfold time; omega
  unfold run
  rw [← Nat.sub_add_cancel b,Function.iterate_add_apply,p]
  exact Function.iterate_fixed s _

private theorem failed {bs : List Bool}
    (h : Failed (start bs) ((records readField bs bs).2+1)) :
    (run bs).state = reject := by
  obtain ⟨c,e,r⟩ := h
  rw [stable e (by simp [step,r]),r]

theorem run_spec (bs : List Bool) :
    match (records readField bs bs).1 with
    | some (fs,[]) => run bs = ⟨accept,[],[],pushAll [] fs⟩
    | _ => (run bs).state = reject := by
  have a := records_run bs bs [] le_rfl
  cases h : (records readField bs bs).1 with
  | none =>
    simp only [h] at a
    exact failed a
  | some pair =>
    obtain ⟨fs,s⟩ := pair
    simp only [h] at a
    cases s with
    | nil => exact stable a rfl
    | cons => exact failed a

end MRCN.FieldMachine
