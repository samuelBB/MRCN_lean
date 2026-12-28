import MRCN.DiskQuotient

/-! # Embedded loops in the antipodal quotient
The circle model used here is a closed real interval with its endpoints
identified. No other pair of chord parameters is identified.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk
open Antipodal

namespace Chord
variable {R : ℝ} (c : Chord R)

abbrev Span := Set.Icc (-c.d) c.d

def rightEnd : c.Span := ⟨c.d,neg_le_self c.pos.le,le_rfl⟩
def leftEnd : c.Span := ⟨-c.d,le_rfl,neg_le_self c.pos.le⟩

def graph (x : c.Span) : Ball R :=
  ⟨(x,c.fn x),by
    change (x:ℝ)^2 + (c.fn x)^2 ≤ R
    rcases (abs_le.mpr x.property).lt_or_eq with h|h
    · exact (c.inside _ h).le
    exact ((c.on_circle _).mpr ((abs_eq c.pos.le).mp h).symm).le⟩

def curve (x : c.Span) := glue (c.graph x)
def tip := c.curve c.rightEnd
def loop := Set.range c.curve

theorem continuous_curve : Continuous c.curve := by
  apply continuous_glue.comp
  unfold graph
  fun_prop

theorem curve_eq {x y : c.Span} :
    c.curve x = c.curve y ↔ x = y ∨
      (x = c.leftEnd ∧ y = c.rightEnd) ∨ (x = c.rightEnd ∧ y = c.leftEnd) := by
  rw [curve,curve,glue_eq]
  constructor
  · rintro (h|⟨b,h⟩)
    · exact .inl (Subtype.ext (congrArg Prod.fst h))
    have e : (x:ℝ) = -(y:ℝ) := congrArg Prod.fst h
    rcases (c.on_circle x).mp b with l|r
    · exact .inr (.inl ⟨Subtype.ext l,Subtype.ext (show (y:ℝ) = c.d by linarith)⟩)
    · exact .inr (.inr ⟨Subtype.ext r,Subtype.ext (show (y:ℝ) = -c.d by linarith)⟩)
  · rintro (rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact .inl rfl
    · exact .inr ⟨(c.on_circle _).mpr (.inl rfl),Prod.ext rfl c.antipodal⟩
    · exact .inr ⟨c.boundary,by simp [graph,rightEnd,leftEnd,c.antipodal]⟩

theorem end_eq : c.curve c.leftEnd = c.tip :=
  c.curve_eq.mpr (.inr (.inl ⟨rfl,rfl⟩))

/-- The generating relation has just the ordered endpoint pair. -/
def ends (x y : c.Span) := x = c.leftEnd ∧ y = c.rightEnd

def circleMap : Quot c.ends → Plane R :=
  Quot.lift c.curve (by rintro _ _ ⟨rfl,rfl⟩; exact c.end_eq)

theorem embedded_loop : Topology.IsClosedEmbedding c.circleMap ∧
    Set.range c.circleMap = c.loop := by
  have cont : Continuous c.circleMap := continuous_quot_lift _ c.continuous_curve
  constructor
  · apply cont.isClosedEmbedding
    intro x y
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        intro e
        rcases c.curve_eq.mp (show c.curve a = c.curve b from e) with h|h|h
        · exact congrArg (Quot.mk _) h
        · exact Quot.sound h
        · exact (Quot.sound (show c.ends b a from h.symm)).symm
  · ext p
    constructor
    · rintro ⟨x,rfl⟩
      induction x using Quot.ind with
      | _ a => exact ⟨a,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨Quot.mk _ x,rfl⟩

theorem tip_mem : c.tip ∈ c.loop ∩ infinity R :=
  ⟨⟨c.rightEnd,rfl⟩,(on_infinity _).mpr c.boundary⟩

theorem horizon : ∃! p, p ∈ c.loop ∩ infinity R := by
  refine ⟨c.tip,c.tip_mem,?_⟩
  rintro p ⟨⟨x,rfl⟩,h⟩
  rcases (c.on_circle x).mp ((on_infinity _).mp h) with e|e
  · rw [show x = c.leftEnd from Subtype.ext e,c.end_eq]
  · rw [show x = c.rightEnd from Subtype.ext e]; rfl

theorem tip_ne {e : Chord R} (ne : c.height ≠ e.height) : c.tip ≠ e.tip := by
  intro h
  rcases (glue_eq (c.graph c.rightEnd) (e.graph e.rightEnd)).mp h with eq|⟨_,eq⟩
  · exact ne (congrArg Prod.snd eq)
  · have w : c.d = -e.d := congrArg Prod.fst eq
    linarith [c.pos,e.pos]

theorem pair {e : Chord R} (cross : CrossOnce c e) :
    ∃! p, p ∈ c.loop ∩ e.loop := by
  obtain ⟨z,s,l,u,h,a⟩ := cross
  have ne : c.height ≠ e.height := by
    intro eq
    rw [eq,sub_self,mul_zero] at a
    exact lt_irrefl _ a
  let x : c.Span := ⟨z,abs_le.mp l.le⟩
  let y : e.Span := ⟨z,abs_le.mp u.le⟩
  have eq : c.curve x = e.curve y :=
    (glue_eq _ _).mpr (.inl (Prod.ext rfl h.meet))
  refine ⟨c.curve x,⟨⟨x,rfl⟩,⟨y,eq.symm⟩⟩,?_⟩
  rintro p ⟨⟨v,rfl⟩,⟨w,m⟩⟩
  rcases (glue_eq (c.graph v) (e.graph w)).mp m.symm with t|⟨b,_⟩
  · have f : (v:ℝ) = (w:ℝ) := congrArg Prod.fst t
    have g : c.fn v = e.fn w := congrArg Prod.snd t
    rw [← f] at g
    exact congrArg c.curve (Subtype.ext (h.unique g))
  · have hit : c.curve v ∈ infinity R := (on_infinity _).mpr b
    have first := c.horizon.unique c.tip_mem ⟨⟨v,rfl⟩,hit⟩
    have second := e.horizon.unique ⟨⟨w,m⟩,hit⟩ e.tip_mem
    exact (c.tip_ne ne (first.trans second)).elim

end Chord
end MRCN.Split.Pseudolinear.Disk
