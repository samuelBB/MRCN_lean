import MRCN.WiringReadCost

/-! Deterministic three-stack field reader. A transition may inspect the
control and stack tops and make at most one edit on each stack. The input
is consumed left to right. A field b₁…bₖ is pushed as 1 b₁ … 1 bₖ 0
(top last). The two payload pushes use distinct transitions. -/
set_option autoImplicit false
namespace MRCN.FieldMachine
open Split.InputParser

inductive State where
  | marker | unary | body | copy | finish | accept | reject
  deriving DecidableEq, Repr

structure Config where
  state : State
  input : List Bool
  tickets : List Unit
  output : List Bool

open State

def step (c : Config) : Config :=
  let t := c.tickets
  let o := c.output
  match c.state with
  | marker => match c.input with
    | [] => ⟨reject,[],t,o⟩
    | true::bs => ⟨unary,bs,t,o⟩
    | false::bs => ⟨finish,bs,t,o⟩
  | finish => match c.input with
    | [] => ⟨accept,[],t,o⟩
    | b::bs => ⟨reject,b::bs,t,o⟩
  | unary => match c.input with
    | [] => ⟨reject,[],t,o⟩
    | true::bs => ⟨unary,bs,()::t,o⟩
    | false::bs => ⟨body,bs,t,o⟩
  | body => match t with
    | [] => ⟨marker,c.input,[],false::o⟩
    | _::ts => ⟨copy,c.input,ts,true::o⟩
  | copy => match c.input with
    | [] => ⟨reject,[],t,o⟩
    | b::bs => ⟨body,bs,t,b::o⟩
  | _ => c

def Within (a b : Config) (n : ℕ) : Prop := ∃ k ≤ n, step^[k] a = b

theorem tick (a : Config) : Within a (step a) 1 := ⟨1,le_rfl,rfl⟩

theorem join {a b c : Config} {m n r : ℕ} (p : Within a b m) (q : Within b c n)
    (le : m+n ≤ r) : Within a c r := by
  obtain ⟨i,hi,e⟩ := p
  obtain ⟨j,hj,f⟩ := q
  exact ⟨j+i,by omega, by rw [Function.iterate_add_apply,e,f]⟩

theorem extend {a b : Config} {m n : ℕ} (p : Within a b m) (le : m ≤ n) : Within a b n := by
  obtain ⟨i,h,e⟩ := p
  exact ⟨i,h.trans le,e⟩

def Failed (a : Config) (n : ℕ) := ∃ c, Within a c n ∧ c.state = reject

theorem fail_after {a b : Config} {m n r : ℕ} (p : Within a b m) (q : Failed b n)
    (le : m+n ≤ r) : Failed a r := by
  obtain ⟨c,h,e⟩ := q
  exact ⟨c,join p h le,e⟩

theorem prefix_run (bs : List Bool) (t : List Unit) (o : List Bool) :
    let a : Config := ⟨unary,bs,t,o⟩
    let p := readPrefix bs
    match p.1 with
    | none => Failed a p.2
    | some (q,s) => Within a ⟨body,s,q++t,o⟩ p.2 := by
  induction bs generalizing t with
  | nil => exact ⟨_,tick _,rfl⟩
  | cons b bs ih =>
    cases b with
    | false => exact tick _
    | true =>
      specialize ih (()::t)
      have first : Within ⟨unary,true::bs,t,o⟩ ⟨unary,bs,()::t,o⟩ 1 := tick _
      cases h : (readPrefix bs).1 with
      | none =>
        simp only [readPrefix,h,Option.map_none] at ih ⊢
        exact fail_after first ih (by omega)
      | some pair =>
        obtain ⟨q,s⟩ := pair
        simp only [readPrefix,h,Option.map_some,List.cons_append] at ih ⊢
        have e : q ++ (()::t) = ()::(q++t) := by
          clear ih h
          induction q with
          | nil => rfl
          | cons u q ind => rw [List.cons_append,ind]; rfl
        rw [e] at ih
        exact join first ih (by omega)

def pushField : Field → List Bool → List Bool
  | [],o => false::o
  | b::bs,o => pushField bs (b::true::o)

theorem body_run (q : List Unit) (bs o : List Bool) :
    let a : Config := ⟨body,bs,q,o⟩
    let p := payload q bs
    match p.1 with
    | none => Failed a (p.2+1)
    | some (f,s) => Within a ⟨marker,s,[],pushField f o⟩ p.2 := by
  induction q generalizing bs o with
  | nil => exact tick _
  | cons u q ih =>
    have first : Within ⟨body,bs,u::q,o⟩ ⟨copy,bs,q,true::o⟩ 1 := tick _
    cases bs with
    | nil =>
      exact ⟨_,join first (tick _) (by simp [payload]),rfl⟩
    | cons b bs =>
      have both : Within ⟨body,b::bs,u::q,o⟩ ⟨body,bs,q,b::true::o⟩ 2 :=
        join first (tick _) le_rfl
      specialize ih bs (b::true::o)
      cases h : (payload q bs).1 with
      | none =>
        simp only [payload,h,Option.map_none] at ih ⊢
        exact fail_after both ih (by omega)
      | some pair =>
        obtain ⟨f,s⟩ := pair
        simp only [payload,h,Option.map_some,pushField] at ih ⊢
        exact join both ih (by omega)

end MRCN.FieldMachine
