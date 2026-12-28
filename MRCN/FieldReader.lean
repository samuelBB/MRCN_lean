import MRCN.FieldMachine
set_option autoImplicit false
namespace MRCN.FieldMachine
open State Split.InputParser Incidence.Wiring

theorem field_run (bs o : List Bool) :
    let a : Config := ⟨unary,bs,[],o⟩
    let p := readField bs
    match p.1 with
    | none => Failed a p.2
    | some (f,s) => Within a ⟨marker,s,[],pushField f o⟩ p.2 := by
  have r := prefix_run bs [] o
  cases h : (readPrefix bs).1 with
  | none =>
    simp only [readField,h] at r ⊢
    obtain ⟨c,e,v⟩ := r
    exact ⟨c,extend e (by omega),v⟩
  | some pair =>
    obtain ⟨q,t⟩ := pair
    have b := body_run q t o
    simp only [h,List.append_nil] at r
    cases e : (payload q t).1 with
    | none =>
      simp only [readField,h,e] at b ⊢
      exact fail_after r b (by omega)
    | some pair =>
      obtain ⟨f,s⟩ := pair
      simp only [readField,h,e] at b ⊢
      exact join r b (by omega)

private theorem step_input (c : Config) : (step c).input.length ≤ c.input.length := by
  obtain ⟨q,bs,t,o⟩ := c
  cases q <;> simp only [step] <;> (try split) <;> simp

theorem input_le {a b : Config} {n : ℕ} (h : Within a b n) : b.input.length ≤ a.input.length := by
  obtain ⟨k,hk,rfl⟩ := h
  clear hk
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (step_input _).trans ih

def pushAll (o : List Bool) (fs : List Field) := fs.foldl (fun t f => pushField f t) o

def Complete (a : Config) (o : List Bool) (n : ℕ) : Option (List Field × List Bool) → Prop
  | some (fs,[]) => Within a ⟨accept,[],[],pushAll o fs⟩ n
  | _ => Failed a n

private theorem prepend {a b : Config} {m n k : ℕ} {o : List Bool}
    {r : Option (List Field × List Bool)} {f : Field}
    (p : Within a b m) (q : Complete b (pushField f o) n r) (le : m+n ≤ k) :
    Complete a o k (r.map fun (fs,s) => (f::fs,s)) := by
  rcases r with _ | ⟨fs,_ | ⟨u,s⟩⟩
  · exact fail_after p q le
  · exact join p q le
  · exact fail_after p q le

private theorem terminal (bs o : List Bool) (fuel : List Bool) :
    let p := records readField fuel (false::bs)
    Complete ⟨marker,false::bs,[],o⟩ o (p.2+1) p.1 := by
  simp only [records]
  cases bs with
  | nil => exact join (tick _) (tick _) le_rfl
  | cons b bs => exact ⟨_,join (tick _) (tick _) le_rfl,rfl⟩

theorem records_run (fuel bs o : List Bool) (h : bs.length ≤ fuel.length) :
    let p := records readField fuel bs
    Complete ⟨marker,bs,[],o⟩ o (p.2+1) p.1 := by
  induction fuel generalizing bs o with
  | nil =>
    have : bs = [] := by simpa using h
    subst bs
    exact ⟨_,extend (tick _) (by simp [records]),rfl⟩
  | cons u fuel ih =>
    cases bs with
    | nil => exact ⟨_,extend (tick _) (by simp [records]),rfl⟩
    | cons b bs =>
      cases b with
      | false => exact terminal _ _ _
      | true =>
        have p : Within ⟨marker,true::bs,[],o⟩ ⟨unary,bs,[],o⟩ 1 := tick _
        have a := field_run bs o
        cases e : (readField bs).1 with
        | none =>
          simp only [records,e] at a ⊢
          exact fail_after p a (by omega)
        | some pair =>
          obtain ⟨f,t⟩ := pair
          simp only [records,e] at a ⊢
          have ht : t.length ≤ bs.length := input_le a
          specialize ih t (pushField f o) (ht.trans (by simpa using h))
          exact prepend (join p a le_rfl) ih (by omega)

end MRCN.FieldMachine
