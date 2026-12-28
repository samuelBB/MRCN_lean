import MRCN.CrossRadial

/-! # Acyclic completion, including ties on a support
For every finite XCross configuration, construct a compatible acyclic
Turns. Collinear triples take their sign from abscissa order. This is a
sign completion and imposes no geometric perturbation on the input arcs.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace MRCN.Split.Pseudolinear.XCross
open Finset
variable {X : Type} [Fintype X] (M : XCross X)

theorem orientation_tie {p a b : X} (pb : p ≠ b) (ab : a ≠ b)
    (z : M.chart.side (p,a) (M.chart.vertex b) = 0) :
    M.orientation p a b = (M.rayDir a b == (M.rayDir p a == M.rayDir p b)) := by
  have eq : M.fn (p,a) = M.fn (p,b) := by
    by_contra ne
    obtain ⟨x,s,_,pos⟩ := M.cross _ _ ne
    have hp : (M.pt p).1 = x :=
      M.meet_eq pos ((M.through (p,a)).trans (M.through (p,b)).symm)
    rw [side_raw,sub_eq_zero] at z
    have hb : (M.pt b).1 = x :=
      M.meet_eq pos (z.symm.trans (M.through' (p,b)).symm)
    exact pb (M.x_inj (hp.trans hb.symm))
  have gap : (M.pt a).1 ≠ (M.pt b).1 := M.x_inj.ne ab
  have lt : M.rayKey p a < M.rayKey p b ↔ (M.pt a).1 ≤ (M.pt b).1 := by
    rw [rayKey_lt,ray,ray,Prod.Lex.toLex_lt_toLex]
    simp [rayHeight,eq,le_iff_lt_or_eq,gap]
  simp only [orientation,turn,lt,rayDir]

theorem orientation_rev {p a b : X} (n : [p,a,b].Nodup) :
    M.orientation a p b = !M.orientation p a b := by
  simp at n
  by_cases z : M.chart.side (p,a) (M.chart.vertex b) = 0
  · rw [M.orientation_tie n.2 n.1.2 ((M.side_swap p a b).trans z),
      M.orientation_tie n.1.2 n.2 z,M.dir_flip n.1.1]
    have bits : ∀ i j k : Bool, (i == ((!j) == k)) = !(k == (j == i)) := by decide
    exact bits _ _ _
  · have nz : M.chart.side (a,p) (M.chart.vertex b) ≠ 0 := by rwa [M.side_swap p a b]
    rw [M.orientation_side n.2 nz,M.orientation_side n.1.2 z,M.side_swap p a b,M.dir_flip n.1.1]
    have bits : ∀ i j : Bool, ((!i) == j) = !(i == j) := by decide
    exact bits _ _

def radial : Radial X where
  key := M.rayKey
  dir := M.rayDir
  sep p a b n := by
    simp at n
    exact (M.rayKey_inj p).ne n.2
  rotate p a b n := by
    have rev := M.orientation_rev n
    simp at n
    rw [turn_rev ((M.rayKey_inj a).ne n.1.2)]
    change (!M.orientation a p b) = M.orientation p a b
    rw [rev,Bool.not_not]

theorem compatible : M.chart.Compatible M.radial.turns := by
  intro p a
  refine ⟨M.rayDir p a,?_⟩
  intro b n nz
  simp at n
  exact M.orientation_side n.1.2 nz

theorem acyclic : M.radial.turns.Acyclic := by
  intro a b c d nd
  obtain ⟨p,_,first⟩ := exists_min_image univ (fun x => (M.pt x).1) ⟨a,mem_univ _⟩
  have pos (x : X) : M.radial.dir p x = true := decide_eq_true (first x (mem_univ _))
  exact M.radial.acyclic pos a b c d nd

theorem completion : ∃ t : Turns X, M.chart.Compatible t ∧ t.Acyclic :=
  ⟨M.radial.turns,M.compatible,M.acyclic⟩

end MRCN.Split.Pseudolinear.XCross
