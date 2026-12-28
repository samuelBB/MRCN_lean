import MRCN.PlanarTurnBound
import MRCN.PlanarPackage

/-! # The original edge list as an abstract joint score -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Planar.TurnFan
open Split Finset Red
open Bundle (interiors)
variable {X : Type} (t : Turns X) (φ : V → X) {n m L r M : ℕ}

private theorem reverse_left (p q : X) (e : Pair X) :
    t.cross (p,q) e ↔ t.cross (q,p) e := by
  rcases e with ⟨_,_⟩
  exact ⟨flip t,flip t⟩

private theorem reverse_right (e : Pair X) (p q : X) :
    t.cross e (p,q) ↔ t.cross e (q,p) := by
  rw [t.law.symm,reverse_left,t.law.symm]

def rawSrc (s : Fin L → Fin r) (i : Fin L) : Pair X :=
  (φ (.a (i.val+1)),φ (.b (s i).val))

def positions (i : Fin (M+1)) := φ (.a i.val)
def symbols (j : Fin (r+1)) := φ (.b j.val)

theorem edges_joint (g : Fin n → Fin (M+1)) (h : Fin m → Fin (r+1)) (s : Fin L → Fin r) :
    2 * Split.score (Split.lift (ends (Fin.val ∘ g) (Fin.val ∘ h) (Fin.val ∘ s)) φ) t.cross =
      joint t (rawSrc φ s) (Sum.map g h) (center (φ .y) (φ .x))
        (Sum.elim (positions φ) (symbols φ)) (φ ∘ interiors) := by
  have swap {k : ℕ} (v : Fin k → X) (d : Fin k → X) :
      (∑ i, ∑ j, tick (t.cross (d i,v i) (rawSrc φ s j))) =
      ∑ i, ∑ j, tick (t.cross (rawSrc φ s j) (v i,d i)) := by
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      congrArg tick (propext ((reverse_left t _ _ _).trans (t.law.symm _ _)))
  have srcFlip {k : ℕ} (v : Fin k → X) (d : Fin k → X) :
      (∑ j, ∑ i, tick (t.cross (rawSrc φ s j) (d i,v i))) =
      ∑ i, ∑ j, tick (t.cross (rawSrc φ s j) (v i,d i)) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      congrArg tick (propext (reverse_right t _ _ _))
  have both (d v e w : X) : t.cross (d,v) (e,w) ↔ t.cross (v,d) (w,e) :=
    (reverse_left t _ _ _).trans (reverse_right t _ _ _)
  let D := fun i : Fin n => φ (.D i.val)
  let E := fun j : Fin m => φ (.E j.val)
  let a := fun i => φ (.a (g i).val)
  let b := fun j => φ (.b (h j).val)
  rw [double _ t.law,joint,double _ t.law]
  simp only [Edge,Fintype.sum_sum_type,ends,Split.lift,sum_add_distrib,interaction,contacts,
    pair,legs,center,positions,symbols,interiors,Sum.map_inl,Sum.map_inr,Sum.elim_inl,
    Sum.elim_inr,Function.comp_apply,rawSrc,two_mul]
  unfold rawSrc at swap srcFlip
  rw [swap (fun _ => φ .y) D,swap a D,swap (fun _ => φ .x) E,swap b E,
    srcFlip (fun _ => φ .y) D,srcFlip a D,srcFlip (fun _ => φ .x) E,srcFlip b E]
  have dd (i j : Fin n) (v w) := both (D i) v (D j) w
  have de (i : Fin n) (j : Fin m) (v w) := both (D i) v (E j) w
  have ed (i : Fin m) (j : Fin n) (v w) := both (E i) v (D j) w
  have ee (i j : Fin m) (v w) := both (E i) v (E j) w
  simp only [D,E] at dd de ed ee
  simp only [dd,de,ed,ee]
  unfold D E a b
  ac_rfl

end MRCN.Planar.TurnFan
