import MRCN.StackOutput
import MRCN.SequentialBounds

/-! A single finite-control machine on arbitrary bit lists. -/
set_option autoImplicit false
namespace MRCN.Machines.Wire
open Prog Incidence.Wiring

def drain : Machine Unit :=
  loop (S := Unit) (fun _ => (pop (.inr 2)).bind fun x =>
    match x with
    | none => ret (.inr ())
    | some _ => ret (.inl ())) ()

theorem drain_runs (s : Stacks (Work Reg) Cell) :
    ∃ u, Runs drain s () u (2*(s (.inr 2)).length+2) ∧ u (.inr 2) = [] := by
  generalize h : s (.inr 2) = l
  induction l generalizing s with
  | nil => exact ⟨s, Runs.to (Runs.last (Runs.bind (Runs.none h) (Runs.ret _ _))) rfl rfl le_rfl, h⟩
  | cons a l ih =>
    obtain ⟨u,g,e⟩ := ih (Function.update s (.inr 2) l) (by simp)
    refine ⟨u, Runs.to (Runs.next (Runs.bind (Runs.some h) (Runs.ret _ _)) g) rfl rfl ?_, e⟩
    simp; omega

private theorem initial_cells (x : List Bool) : cells (input x) = x.length := by
  have he (k : Work Reg) : (input x k).length = if k = .inr 2 then x.length else 0 := by
    by_cases h : k = .inr 2
    · subst k; simp [input,word]
    · simp [input,h]
      cases k <;> rfl
  simp [cells,he]

def reduction : Machine Unit :=
  decoder.bind fun ok => if ok then deliver else drain ;; refuse

def clock (m : ℕ) := decoderTime m + (deliveryTime m + (2*(m + decoderTime m)+2+7))

theorem reduction_runs (x : List Bool) :
    ∃ s, Runs reduction (input x) () s (clock x.length) ∧ s (.inr 2) = word (binary x).1 := by
  obtain ⟨ok,s,g,h,j⟩ := decoder_runs x
  unfold reduction clock
  cases ok with
  | true =>
    obtain ⟨n,d,rfl⟩ := h.mp rfl
    rw [j n d rfl] at g
    obtain ⟨u,k,e⟩ := deliver_runs d
    rw [binary_value,reduce_eq]
    refine ⟨u, Runs.mono (Runs.bind g k) ?_, e⟩
    omega
  | false =>
    have no : decodeDiagram x = none := by
      cases he : decodeDiagram x with
      | none => rfl
      | some d =>
        obtain ⟨n,d⟩ := d
        exact absurd (h.mpr ⟨n,d,(decodeDiagram_iff x d).mp he⟩) (by decide)
    have bound := g.storage (decoderTime x.length)
    rw [g.halted,initial_cells] at bound
    have le : (s (.inr 2)).length ≤ cells s :=
      Finset.single_le_sum (f := fun i => (s i).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    obtain ⟨u,k,e⟩ := drain_runs s
    rw [binary_reject x no]
    refine ⟨_, Runs.mono (Runs.bind g (k.andThen (refuse_runs u e))) ?_, by simp [word]⟩
    change cells s ≤ _ at bound
    omega

def clockPoly : Charge.Bound :=
  let m := Charge.Bound.input
  let t := m*(m+1)
  let w := 2*((3*m+2+13)*6+3)+4
  let dec := 13*m+14+(20*(m*m)+80*m+50)*(40*(2*m+4+1))
  let u := 4*t
  let pass := (17*u+19018)*u+19039*t+6
  let stage := 63*t+53*m+30+(2*pass+8*u+7*w+54)
  let size := (504*t*3+2)*(2*((3*m+2+13)*6+3)+2)+1
  let out := (stage+(7*w+24)+(5*(18*t)+35*w+80))*(40*(w+1))+
    ((18*(504*t)+12)*(40*(w+1))+7*size+3)
  dec+(out+(2*(m+dec)+2+7))

theorem clock_eval (m : ℕ) : clockPoly.eval m = clock m := rfl

theorem polynomial_runs (x : List Bool) :
    ∃ s, Runs reduction (input x) () s (clockPoly.coeff * (x.length+1)^5) ∧
      s (.inr 2) = word (binary x).1 := by
  obtain ⟨s,g,e⟩ := reduction_runs x
  exact ⟨s,g.mono (clockPoly.le x.length),e⟩

theorem machine_reduction (x : List Bool) :
    ∃ s y, Runs reduction (input x) () s (clockPoly.coeff * (x.length+1)^5) ∧
      s (.inr 2) = word y ∧ (stretchLanguage x ↔ weightedLanguage y) := by
  obtain ⟨s,g,e⟩ := polynomial_runs x
  exact ⟨s,_,g,e,(binary_reduction x).1⟩

end MRCN.Machines.Wire
