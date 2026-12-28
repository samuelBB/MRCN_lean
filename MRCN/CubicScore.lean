import MRCN.BandLoss
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace MRCN.Split
open Finset
variable {X I J V : Type}

theorem append_bound [Fintype I] [Fintype J] (G : I → Pair X) (S : J → Pair X)
    {R : Test X} (a : Law R) :
    score G R ≤ score (Sum.elim G S) R ∧
    score (Sum.elim G S) R ≤ score G R + choose2 (Fintype.card J) + Fintype.card J * Fintype.card I := by
  rw [split_score G S a]
  refine ⟨by omega,add_le_add (Nat.add_le_add_left (cap S a) _) ?_⟩
  have u (j) : ∑ i, tick (R (S j) (G i)) ≤ Fintype.card I := by
    simpa using sum_le_sum (s:=univ) fun i _ => unit (R (S j) (G i))
  simpa [mixed] using sum_le_sum (s:=univ) fun j _ => u j

namespace Band
variable {s : ℕ}

def rot : Nodes V s s → Nodes V s s
  | .inr (.inr j) => .inr (.inr (rotate j))
  | x => x

theorem rot_inj : Function.Injective (rot (V:=V) (s:=s)) := by
  rintro (v|i|j) (w|a|b) e <;> simp [rot] at *
  all_goals first | assumption | exact injective e

variable (G : I → Pair V)
def core (s : ℕ) : I ⊕ Edges s → Pair (Nodes V s s) := Sum.elim (src G) strip
def output (S : J → Pair (Nodes V s s)) := Sum.elim (core G s) S

theorem simple_core (hs : 3 ≤ s) (g : Graph.Simple G) : Graph.Simple (core G s) := by
  apply simple_merge G top bot g
  intro i j e
  exact unique hs (congrArg (fun p : Fin s × Fin s => Fin.val (Prod.fst p)) e) (congrArg (fun p : Fin s × Fin s => Fin.val p.2) e)

variable [Fintype V] [Fintype I] (M : Model (Nodes V s s))
theorem realized :
    ∃ R, M.adm R ∧ mixed (src G) strip R = Fintype.card (Edges s) * mc G ∧ Layout R := by
  obtain ⟨c,bc⟩ := best G
  obtain ⟨R,r,h⟩ := M.realize _ ((order_inj c s s).comp rot_inj)
  refine ⟨R,r,le_antisymm (across G Sum.inl strip (M.laws _ r)) ?_,?_⟩
  · have g (j : Edges s) : mc G ≤ ∑ i, tick (R (strip j) (src G i)) := by
      rw [← bc]
      exact sum_le_sum fun i _ => mono fun e => h _ _
        (interlace c (a:=top j) (b:=rotate (bot j)) e)
    simpa only [mixed,sum_const,card_univ,smul_eq_mul] using sum_le_sum (s:=univ) fun j _ => g j
  · exact fun i j a b => h _ _ (Or.inl (parallel c a b))

variable [Fintype J] (S : J → Pair (Nodes V s s))

/-- Rotating the second block saves all but one wrap. This score interval
does not require degree restrictions, or that the connectors be used. -/
theorem cubic_score (hs : 3 ≤ s) :
    let t := 3*s-1
    let c := Fintype.card J
    let f := Fintype.card I
    let v := opt M (output G S)
    choose2 t + t*mc G ≤ v + 3*t + (s-1) ∧
    v ≤ choose2 t + t*mc G + independent G + c*(f+t) + choose2 c := by
  dsimp only
  constructor
  · obtain ⟨R,r,x,y⟩ := realized G M
    have l := M.laws _ r
    have low := loss hs l y
    have q := (append_bound (core G s) S l).1.trans (le_opt M (output G S) r)
    rw [core,split_score _ _ l,x,size hs] at q
    omega
  · obtain ⟨R,r,e⟩ := attained M (output G S)
    have l := M.laws _ r
    have a := (append_bound (core G s) S l).2
    have b := lift_cap G Sum.inl l
    have c := cap strip l
    have d := across G Sum.inl strip l
    rw [core,split_score (src G) strip l,Fintype.card_sum] at a
    rw [size hs] at a c d
    unfold output core src at *
    omega
end Band
end MRCN.Split
