import MRCN.ReaderBonus
import MRCN.ExtremeChord

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
namespace MRCN.Example
open Split Finset

abbrev Site := Ix 70
def siteRank : Site → ℕ
  | .inl true => 0
  | .inl false => 71
  | .inr k => k.val + 1

theorem siteRank_inj : Function.Injective siteRank := by
  rintro ((_ | _) | u) ((_ | _) | v) <;> simp [siteRank] <;> omega

def cap (i : I) (a : Bool) (u : Site) : Node := .inr ⟨i,a,u⟩
def apex (v : V) : Node := .inl v
def chord (i : I) (u v : Site) := (cap i true u,cap i false v)
def tip (p : Path) (a : Bool) := cap p.1 a (.inl (pol p.1 p.2.val))

theorem leg_eq (p : Path) (a : Bool) : leg p a = (apex p.2.val,tip p a) := rfl

@[simp] theorem cap_eq {i j : I} {a b : Bool} {u v : Site} :
    cap i a u = cap j b v ↔ i = j ∧ a = b ∧ u = v := by
  constructor
  · intro e
    have row := congrArg (fun x : Node => Sum.elim (fun _ => (0:I)) Sigma.fst x) e
    change i = j at row
    subst j
    simpa [cap] using e
  · rintro ⟨rfl,rfl,rfl⟩; rfl

@[simp] theorem cap_ne (i a u v) : cap i a u ≠ apex v := by simp [cap,apex]
@[simp] theorem apex_ne (v i a u) : apex v ≠ cap i a u := (cap_ne _ _ _ _).symm
@[simp] theorem apex_eq {v w} : apex v = apex w ↔ v = w := by simp [apex]

/-- All premises describe signs at cap vertices. No scores or properties
of simultaneous crossing pairs are supplied. -/
structure CapSigns (t : Turns Node) : Prop where
  hull : ∀ i a u, t.extreme (cap i a u)
  readers : ∀ i u v z, z ∈ used i →
    t.side (cap i true u) (cap i false v) (apex z) = pol i z
  left : ∀ i u v x, u ≠ x →
    t.side (cap i true u) (cap i false v) (cap i true x) = decide (siteRank u < siteRank x)
  right : ∀ i u v y, v ≠ y →
    t.side (cap i true u) (cap i false v) (cap i false y) = decide (siteRank v < siteRank y)
  across : ∀ i j, i ≠ j → ∀ u v, ∃ s : Bool, ∀ a x,
    t.side (cap i true u) (cap i false v) (cap j a x) = (s == a)
  supports : ∀ i a z, z ∈ used i →
    t.side (cap i a (.inl true)) (cap i a (.inl false)) (apex z) = !a

namespace CapSigns
variable {t : Turns Node} (h : CapSigns t)
include h

theorem foreign {i j : I} (ij : i ≠ j) (u v x y : Site) :
    t.cross (chord i u v) (chord j x y) := by
  obtain ⟨s,hs⟩ := h.across i j ij u v
  exact t.chord (h.hull _ _ _) (h.hull _ _ _) (by simp [ij])
    (by rw [hs,hs]; cases s <;> decide)

theorem two_paths (p q : Path) (ij : p.1 ≠ q.1) (vw : p.2.val ≠ q.2.val) :
    ∃ a b, t.cross (leg p a) (leg q b) := by
  have alt : t.hit (tip p true) (tip p false) (tip q true) (tip q false) = true :=
    (h.foreign ij (.inl (pol p.1 p.2.val)) (.inl (pol p.1 p.2.val))
      (.inl (pol q.1 q.2.val)) (.inl (pol q.1 q.2.val))).2
  have nd : [tip p true,tip p false,tip q true,tip q false,
      apex p.2.val,apex q.2.val].Nodup := by simp [tip,ij,vw]
  have turn (a b : Bool) (hit : t.hit (tip p a) (apex p.2.val)
      (tip q b) (apex q.2.val) = true) : t.cross (leg p a) (leg q b) := by
    rw [leg_eq,leg_eq]
    refine ⟨by simp [tip,ij,vw],?_⟩
    change t.hit (apex _) (tip _ _) (apex _) (tip _ _) = true
    rw [t.reverse (tip p a) (apex p.2.val) _ _ (by simp [tip,ij,vw]),t.hit_comm,
      t.reverse (tip q b) (apex q.2.val) _ _ (by simp [tip,ij.symm,vw.symm]),t.hit_comm]
    exact hit
  rcases t.alternating_paths _ _ _ _ _ _ nd (h.hull _ _ _) (h.hull _ _ _)
    (h.hull _ _ _) (h.hull _ _ _) alt with a|b|c|d
  · exact ⟨true,true,turn _ _ a⟩
  · exact ⟨true,false,turn _ _ b⟩
  · exact ⟨false,true,turn _ _ c⟩
  · exact ⟨false,false,turn _ _ d⟩

theorem orientation (i : I) (a : Bool) (u v : Site) (z : V) (hz : z ∈ used i) :
    t.side (cap i a u) (cap i (!a) v) (apex z) = (pol i z == a) := by
  cases a
  · simp only [Bool.not_false]
    rw [t.rev _ _ _ (by simp), h.readers _ _ _ _ hz]
    simp
  · simp [h.readers _ _ _ _ hz]

theorem opposite (i : I) (z w : ↥(used i)) (hz : pol i z = true)
    (hw : pol i w = false) (a : Bool) :
    t.cross (leg ⟨i,z⟩ a) (leg ⟨i,w⟩ a) := by
  have ne : z.val ≠ w.val := by grind
  simp only [leg_eq,tip,hz,hw]
  apply t.adjacent_ports (b := cap i (!a) (.inl true)) (h.hull _ _ _) (h.hull _ _ _)
  · cases a <;> simp [ne]
  all_goals simp only [h.supports _ _ _ z.property,h.supports _ _ _ w.property,
    h.orientation _ _ _ _ _ z.property,h.orientation _ _ _ _ _ w.property,hz,hw]
  all_goals cases a <;> decide

theorem witness : ReaderWitness t.cross := by
  refine ⟨h.two_paths,?_⟩
  rintro ⟨i,z⟩ ⟨j,w⟩ (eq : i = j)
  subst j
  intro diff a
  change pol i z ≠ pol i w at diff
  cases hz : pol i z <;> cases hw : pol i w
  · exact False.elim (diff (hz.trans hw.symm))
  · exact (t.law.symm _ _).mp (h.opposite i w z hw hz a)
  · exact h.opposite i z w hz hw a
  · exact False.elim (diff (hz.trans hw.symm))

end CapSigns
end MRCN.Example
