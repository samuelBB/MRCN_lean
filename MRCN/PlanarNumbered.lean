import MRCN.CrossNumbering
import MRCN.PlanarCross
import MRCN.WireNP

/-! # Consecutive vertex and edge labels for the planar output
Number x,y, the position and symbol terminals, then both sets of path
interiors. Edge labels concatenate the original five edge lists.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace MRCN.Planar.Numbered
open Red Split
open Bundle (multiplier graph cutoff)
variable {r : ℕ} (K : ℕ) (arcs : List (Fin r × Fin r)) (loop : ∀ a ∈ arcs, a.1 ≠ a.2)

def glue {A : Type} {n m : ℕ} (e : A ≃ Fin m) : (Fin n ⊕ A) ≃ Fin (n+m) :=
  ((Equiv.refl _).sumCongr e).trans finSumFinEquiv

abbrev Parts := Fin 2 ⊕ Fin (Ln arcs+1) ⊕ Fin (r+1) ⊕ Fin (na K arcs) ⊕ Fin (nb r K)

def blocks : Vx K arcs ≃ Parts K arcs where
  toFun
    | ⟨.x,_⟩ => .inl 0
    | ⟨.y,_⟩ => .inl 1
    | ⟨.a i,h⟩ => .inr (.inl ⟨i,Nat.lt_succ_of_le h⟩)
    | ⟨.b i,h⟩ => .inr (.inr (.inl ⟨i,Nat.lt_succ_of_le h⟩))
    | ⟨.D i,h⟩ => .inr (.inr (.inr (.inl ⟨i,h⟩)))
    | ⟨.E i,h⟩ => .inr (.inr (.inr (.inr ⟨i,h⟩)))
  invFun
    | .inl i => if i.val = 0 then ⟨.x,trivial⟩ else ⟨.y,trivial⟩
    | .inr (.inl i) => ⟨.a i,Nat.le_of_lt_succ i.isLt⟩
    | .inr (.inr (.inl i)) => ⟨.b i,Nat.le_of_lt_succ i.isLt⟩
    | .inr (.inr (.inr (.inl i))) => ⟨.D i,i.isLt⟩
    | .inr (.inr (.inr (.inr i))) => ⟨.E i,i.isLt⟩
  left_inv := by rintro ⟨v,h⟩; cases v <;> rfl
  right_inv := by
    rintro (i|i|i|i|i)
    · fin_cases i <;> rfl
    all_goals rfl

def vertices := 2 + (Ln arcs+1 + (r+1 + (na K arcs + nb r K)))
def edges := na K arcs + (na K arcs + (nb r K + (nb r K + len arcs)))

def label : Vx K arcs ≃ Fin (vertices K arcs) :=
  (blocks K arcs).trans (glue (glue (glue finSumFinEquiv)))

def number : Edge (na K arcs) (nb r K) (len arcs) ≃ Fin (edges K arcs) :=
  glue (glue (glue finSumFinEquiv))

def output (j : Fin (edges K arcs)) : Pair (Fin (vertices K arcs)) :=
  Prod.map (label K arcs) (label K arcs) (graph K arcs loop ((number K arcs).symm j))

def numbering : Numbering (graph K arcs loop) (output K arcs loop) where
  vertex := label K arcs
  edge := number K arcs
  ends i := by simp [output]

theorem simple : Graph.Simple (output K arcs loop) :=
  (numbering K arcs loop).simple (Bundle.graph_simple K arcs loop)

theorem adjacency (u v : Vx K arcs) :
    Adj K arcs u v ↔ ∃ i, output K arcs loop i = (label K arcs u,label K arcs v) ∨
      output K arcs loop i = (label K arcs v,label K arcs u) := by
  rw [Bundle.graph_adj K arcs loop]
  have pair (j) (a b : Vx K arcs) :
      output K arcs loop (number K arcs j) = (label K arcs a,label K arcs b) ↔
        graph K arcs loop j = (a,b) := by
    simp [output,Prod.map,Prod.ext_iff]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨number K arcs i,by rwa [pair,pair]⟩
  · rintro ⟨i,h⟩
    obtain ⟨j,rfl⟩ := (number K arcs).surjective i
    exact ⟨j,by rwa [pair,pair] at h⟩

def instanceOf (k : ℕ) : ETR.Inst :=
  ⟨vertices K arcs,edges K arcs,output K arcs loop,cutoff K arcs k⟩

end MRCN.Planar.Numbered
