import MRCN.CutModel
import MRCN.Reduction
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace MRCN.Split
open Finset
variable {V I J : Type} {n m : ℕ}
abbrev Nodes (V : Type) (n m : ℕ) := V ⊕ Fin n ⊕ Fin m
def src (G : I → Pair V) : I → Pair (Nodes V n m) := lift G Sum.inl
def joiner (a : Fin n) (b : Fin m) : Pair (Nodes V n m) :=
  (.inr (.inl a),.inr (.inr b))
def fan (A : J → Fin n) (B : J → Fin m) (j : J) : Pair (Nodes V n m) := joiner (A j) (B j)

variable [Fintype V] (u : V → Bool)
def order (u : V → Bool) (n m : ℕ) : Nodes V n m → ℕ
  | .inl i => if u i then n+rank i else n+Fintype.card V+m+rank i
  | .inr (.inl a) => a.val
  | .inr (.inr b) => n+Fintype.card V+b.val

theorem order_inj (n m : ℕ) : Function.Injective (order u n m) := by
  rintro (v|a|b) (w|c|d) e
  · have f := rank_lt v
    have g := rank_lt w
    exact congrArg Sum.inl (rank_inj (by change rank v = rank w;simp only [order] at e;split_ifs at e <;> omega))
  all_goals
    try have f := rank_lt v
    try have g := rank_lt w
    simp only [order] at e
    try simp only [Sum.inr.injEq,Sum.inl.injEq,Fin.ext_iff]
    first | omega | split_ifs at e <;> omega

theorem interlace {a : Fin n} {b : Fin m} {v w : V} (e : u v ≠ u w) :
    alt (order u n m) (joiner a b) (.inl v,.inl w) ∨
    alt (order u n m) (joiner a b) (.inl w,.inl v) := by
  have hv := rank_lt v
  have hw := rank_lt w
  simp only [alt,order,joiner]
  split_ifs <;> first | omega | simp_all

theorem parallel {a c : Fin n} {b d : Fin m} (h : a.val < c.val) (e : b.val < d.val) :
    alt (order u n m) (joiner a b) (joiner c d) := by
  simp only [alt,order,joiner]
  omega

variable [Fintype I] [Fintype J] (G : I → Pair V) (A : J → Fin n) (B : J → Fin m)

theorem four_arcs (M : Model (Nodes V n m)) :
    ∃ R, M.adm R ∧ mixed (src G) (fan A B) R = Fintype.card J * mc G ∧
      ∀ i j, (A i).val < (A j).val → (B i).val < (B j).val →
        R (fan A B i) (fan A B j) := by
  obtain ⟨c,bc⟩ := best G
  obtain ⟨R,r,h⟩ := M.realize _ (order_inj c n m)
  refine ⟨R,r,le_antisymm (across G Sum.inl (fan A B) (M.laws _ r)) ?_,
    fun i j a b => h _ _ (Or.inl (parallel c a b))⟩
  have g (j : J) : mc G ≤ ∑ i, tick (R (fan A B j) (src G i)) := by
    rw [← bc]
    exact sum_le_sum fun i _ => mono fun e => h _ _ (interlace c e)
  simpa only [mixed,sum_const,card_univ,smul_eq_mul] using sum_le_sum (s:=univ) fun j _ => g j

omit [Fintype V] [Fintype I] [Fintype J] in
theorem simple_merge (simple : Graph.Simple G)
    (inj : Function.Injective (fun i => (A i,B i))) :
    Graph.Simple (Sum.elim (src G) (fan A B)) := by
  refine ⟨?_,?_,?_⟩
  · rintro (i|i)
    · exact fun e => simple.1 i (Sum.inl.inj e)
    · simp [fan,joiner]
  · rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (simple_lift G Sum.inl Sum.inl_injective simple.2.1 e)
    · simp [src,lift,fan,joiner] at e
    · simp [src,lift,fan,joiner] at e
    · simp [fan,joiner] at e
      exact congrArg Sum.inr (inj (Prod.ext e.1 e.2))
  · rintro (i|i) (j|j) e <;> simp [src,lift,fan,joiner] at e
    exact simple.2.2 i j (Prod.ext e.1 e.2)
end MRCN.Split
