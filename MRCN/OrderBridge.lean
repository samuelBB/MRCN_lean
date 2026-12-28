import MRCN.OrderMaximum
import MRCN.PseudolinearSweep

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace MRCN.Split.Pseudolinear
variable {X I Q P : Type} [TopologicalSpace P]

namespace Chart
variable (A : Chart X P)

/-- The chart may choose each side coordinate in either direction. On the
perturbation side, a previously collinear triple is free to take either sign. -/
def Compatible (t : Turns X) : Prop :=
  ∀ a b, ∃ k : Bool, ∀ c, [a,b,c].Nodup → A.side (a,b) (A.vertex c) ≠ 0 →
    t.side a b c = (k == signBit (A.side (a,b) (A.vertex c)))

def Uniform : Prop := ∀ a b c, [a,b,c].Nodup → A.side (a,b) (A.vertex c) ≠ 0

variable {A} {t : Turns X}

private theorem opposite_bit (h : A.Compatible t) {a b c d : X} (nd : [a,b,c,d].Nodup)
    (u : A.side (a,b) (A.vertex c) ≠ 0) (v : A.side (a,b) (A.vertex d) ≠ 0) :
    (t.side a b c != t.side a b d) = true ↔ A.opposite (a,b) (c,d) := by
  obtain ⟨k,w⟩ := h a b
  simp at nd
  rw [w c (by simp; grind) u,w d (by simp; grind) v]
  have flip : ∀ i j k : Bool, ((k == i) != (k == j)) = (i != j) := by decide
  rw [flip]
  exact bit_opp u v

theorem preserved (h : A.Compatible t) (e f : Pair X) (cr : A.crosses e f) :
    t.cross e f := by
  rcases e with ⟨a,b⟩
  rcases f with ⟨c,d⟩
  obtain ⟨s,u⟩ := (A.crosses_iff_opposite _ _ cr.2.1 cr.2.2.1 cr.1).mp cr
  have nd : [a,b,c,d].Nodup := by
    have ne := cr.1
    have l := cr.2.1
    have r := cr.2.2.1
    simp only [separate] at ne
    simp only at l r
    simp; grind
  refine ⟨nd,?_⟩
  change discord (t.side c d a) (t.side c d b) (t.side a b c) (t.side a b d) = true
  have m := ne_of_lt s
  have n := ne_of_lt u
  obtain ⟨l,r⟩ := mul_ne_zero_iff.mp m
  obtain ⟨j,k⟩ := mul_ne_zero_iff.mp n
  rw [discord,Bool.and_eq_true]
  exact ⟨(opposite_bit h (a:=c) (b:=d) (c:=a) (d:=b) (by simp at nd; simp; grind) j k).mpr u,
    (opposite_bit h nd l r).mpr s⟩

theorem same_test (h : A.Compatible t) (g : A.Uniform) : A.crosses = t.cross := by
  funext e f
  apply propext
  refine ⟨preserved h e f,?_⟩
  rcases e with ⟨a,b⟩
  rcases f with ⟨c,d⟩
  rintro ⟨nd,hit⟩
  change [a,b,c,d].Nodup at nd
  have n := nd
  simp at nd
  apply (A.crosses_iff_opposite _ _ nd.1.1 nd.2.2 (by simp [separate]; grind)).mpr
  change discord (t.side c d a) (t.side c d b) (t.side a b c) (t.side a b d) = true at hit
  rw [discord,Bool.and_eq_true] at hit
  exact ⟨(opposite_bit h n (g _ _ _ (by simp; grind)) (g _ _ _ (by simp; grind))).mp hit.2,
    (opposite_bit h (a:=c) (b:=d) (c:=a) (d:=b) (by simp; grind)
      (g _ _ _ (by simp; grind)) (g _ _ _ (by simp; grind))).mp hit.1⟩

end Chart

/-- Transfer of the marked bounded arcs into an affine chart. -/
structure Extension (G : I → Pair X) (arc : I → unitInterval → Q) (A : Chart X P) where
  place : Q → P
  inj : Function.Injective place
  arcs : ∀ i, (A.join (G i)) '' {s | interior s} = place '' (arc i '' {s | interior s})
  supports : ∀ i j, i ≠ j → A.support (G i) ≠ A.support (G j)

variable [Fintype I] {G : I → Pair X} {arc : I → unitInterval → Q}
  {A : Chart X P} {t : Turns X}

theorem arc_value (e : Extension G arc A) (h : A.Compatible t) (g : A.Uniform) :
    arcTotal G arc (fun _ => 1) = score G t.cross := by
  rw [arcCount_eq G arc A e.place e.inj e.arcs e.supports,Chart.same_test h g]

variable [Fintype X]

theorem arc_upper (e : Extension G arc A) (h : A.Compatible t) (ac : t.Acyclic) :
    arcTotal G arc (fun _ => 1) ≤ (opt abstractOrders G : ℝ) := by
  rw [arcCount_eq G arc A e.place e.inj e.arcs e.supports]
  apply Nat.cast_le.mpr
  refine le_trans ?_ (le_opt abstractOrders G (R:=t.cross) ⟨t,ac,trivial,rfl⟩)
  exact Nat.div_le_div_right (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
    mono (Chart.preserved h _ _))

omit [Fintype I] [Fintype X] in
/-- Geometric representation input, with no crossing count premise. -/
def Represents (G : I → Pair X) (allowed : (I → unitInterval → Q) → Prop) (t : Turns X) :=
  ∃ arc, allowed arc ∧ ∃ (P : Type) (_ : TopologicalSpace P) (A : Chart X P),
    Nonempty (Extension G arc A) ∧ A.Compatible t ∧ A.Uniform

omit [Fintype I] [Fintype X] in
/-- The external marked extension and perturbation may resolve collinearities. -/
def Completes (G : I → Pair X) (arc : I → unitInterval → Q) :=
  ∃ (P : Type) (_ : TopologicalSpace P) (A : Chart X P),
    Nonempty (Extension G arc A) ∧ ∃ t, A.Compatible t ∧ t.Acyclic

theorem characterization (G : I → Pair X) (allowed : (I → unitInterval → Q) → Prop)
    (forward : ∀ t : Turns X, t.Acyclic → Represents G allowed t)
    (backward : ∀ a, allowed a → Completes G a) :
    IsGreatest {v : ℝ | ∃ a, allowed a ∧ arcTotal G a (fun _ => 1) = v}
      (opt abstractOrders G : ℝ) := by
  constructor
  · obtain ⟨R,⟨t,ac,_,rfl⟩,best⟩ := attained abstractOrders G
    obtain ⟨a,ok,P,top,A,⟨ext⟩,h,g⟩ := forward t ac
    exact ⟨a,ok,by rw [arc_value ext h g,best]⟩
  · rintro _ ⟨a,ok,rfl⟩
    obtain ⟨P,top,A,⟨ext⟩,t,h,ac⟩ := backward a ok
    exact arc_upper ext h ac

end MRCN.Split.Pseudolinear

namespace MRCN.Example.Witness
open Split Split.Pseudolinear

/-- Only the forward representation for this one order is needed for the gap. -/
theorem drawing_gap {Q : Type}
    {allowed : (Graph.Label fixed → unitInterval → Q) → Prop}
    (rep : Represents (Graph.ends fixed 0 1) allowed orders.turns) :
    ∃ arc, allowed arc ∧ ∀ d : Node → Pt, Graph.properCount fixed 0 1 d + 104 ≤
        arcTotal (Graph.ends fixed 0 1) arc (fun _ => 1) := by
  obtain ⟨a,ok,P,top,A,⟨ext⟩,h,g⟩ := rep
  exact ⟨a,ok,fun d => by rw [arc_value ext h g]; exact gap d⟩

end MRCN.Example.Witness
