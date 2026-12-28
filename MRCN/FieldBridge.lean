import MRCN.FieldStorage
import MRCN.WiringBounds

/-! Interpret the output stack and substitute the machine for the raw
reader. Stack interpretation and all later stages are outside run's clock. -/
set_option autoImplicit false
namespace MRCN.FieldMachine
open State Split.InputParser Incidence.Wiring

def unpack : List Bool → Field → List Field
  | [],_ | [true],_ => []
  | false::rest,f => f.reverse :: unpack rest []
  | true::b::rest,f => unpack rest (b::f)

private def code : Field → List Bool
  | [] => [false]
  | b::f => true::b::code f

private theorem reversed (f : Field) (o : List Bool) :
    (pushField f o).reverse = o.reverse ++ code f := by
  induction f generalizing o with
  | nil => simp [pushField,code]
  | cons b f ih => simp [pushField,ih,code]

private theorem layout (fs : List Field) (o : List Bool) :
    (pushAll o fs).reverse = o.reverse ++ fs.flatMap code := by
  induction fs generalizing o with
  | nil => simp [pushAll]
  | cons f fs ih =>
    change (pushAll (pushField f o) fs).reverse = _
    rw [ih,reversed,List.append_assoc,List.flatMap_cons]

private theorem pop_one (f acc rest : List Bool) :
    unpack (code f ++ rest) acc = (acc.reverse ++ f)::unpack rest [] := by
  induction f generalizing acc with
  | nil => simp [code,unpack]
  | cons b f ih => simp [code,unpack,ih]

theorem unpack_all (fs : List Field) : unpack (pushAll [] fs).reverse [] = fs := by
  rw [layout,List.reverse_nil,List.nil_append]
  induction fs with
  | nil => rfl
  | cons f fs ih => rw [List.flatMap_cons,pop_one,ih]; rfl

def fields (bs : List Bool) : Option (List Field × List Bool) :=
  let c := run bs
  if c.state = accept then some (unpack c.output.reverse [],[]) else none

theorem fields_eq (bs : List Bool) :
    fields bs = match (records readField bs bs).1 with
      | some (fs,[]) => some (fs,[])
      | _ => none := by
  have a := run_spec bs
  cases h : (records readField bs bs).1 with
  | none => simp [h] at a; simp [fields,a]
  | some p =>
    obtain ⟨fs,s⟩ := p
    cases s <;> simp [h] at a <;> simp [fields,a,unpack_all]

theorem validate_fields (bs : List Bool) : validate bs (fields bs) = decodeDiagram bs := by
  rw [fields_eq,← validate_eq]
  rcases (records readField bs bs).1 with _ | ⟨fs,_ | ⟨b,s⟩⟩ <;> rfl

def execute (bs : List Bool) := dispatch bs.length (validate bs (fields bs))

theorem execute_spec (bs : List Bool) :
    (execute bs).1 = (binary bs).1 ∧ time bs + (execute bs).2 ≤ binaryBound bs.length + 1 := by
  rw [execute,validate_fields,(binary_spec bs).1]
  have a := dispatch_spec bs
  refine ⟨a.1,?_⟩
  unfold binaryBound time
  exact (Nat.add_le_add (le_refl _) a.2).trans (by omega)

end MRCN.FieldMachine
