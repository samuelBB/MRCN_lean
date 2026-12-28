import MRCN.DiskRefine
import MRCN.OrderAcyclic

/-! # Acyclic radial orders for arbitrary disk drawings
Only strict betweenness of the three pair times is needed to rotate a
triple. A leftmost vertex supplies the common direction for acyclicity.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 300000
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk.Drawing
open Finset
variable {X I : Type} [Fintype X] [Fintype I] {G : I → Pair X}
  {arc : I → unitInterval → Pt} (D : Drawing G arc)

def dir (a b : X) := decide (D.v a ≤ D.v b)

def readTurn (a b c : X) :=
  turn (D.time a b) (D.time a c) (D.dir a b) (D.dir a c)

private def triangle (a b c : X) : Prop :=
  D.time a b ≠ D.time a c ∧ D.time b c ≠ D.time b a ∧ D.time c a ≠ D.time c b ∧
  D.readTurn a b c = D.readTurn b c a ∧ D.readTurn b c a = D.readTurn c a b

private theorem sorted {a b c : X} (ab : D.v a < D.v b) (bc : D.v b < D.v c) :
    D.triangle a b c := by
  have ac := ab.trans bc
  unfold triangle readTurn dir turn
  rw [D.time_swap b a,D.time_swap c a,D.time_swap c b]
  rcases D.chain ab bc with ⟨u,w⟩|⟨u,w⟩ <;>
    simp [ab.le,bc.le,ac.le,ab.not_ge,bc.not_ge,ac.not_ge,
      u,w,u.ne,w.ne,u.ne',w.ne',u.trans w,(u.trans w).ne,(u.trans w).ne',
      u.not_gt,w.not_gt,(u.trans w).not_gt]

private theorem rotate {a b c : X} (h : D.triangle a b c) : D.triangle b c a :=
  ⟨h.2.1,h.2.2.1,h.1,h.2.2.2.2,(h.2.2.2.1.trans h.2.2.2.2).symm⟩

private theorem flip {a b c : X} (h : D.triangle a b c) : D.triangle a c b := by
  refine ⟨h.1.symm,h.2.2.1.symm,h.2.1.symm,?_⟩
  unfold readTurn
  rw [turn_rev h.1,turn_rev h.2.2.1,turn_rev h.2.1]
  exact ⟨congrArg Bool.not (h.2.2.2.1.trans h.2.2.2.2),congrArg Bool.not h.2.2.2.2.symm⟩

private theorem all_triangles (a b c : X) (nd : [a,b,c].Nodup) : D.triangle a b c := by
  simp at nd
  rcases lt_or_gt_of_ne (D.v_inj.ne nd.1.1) with ab|ba
  · rcases lt_or_gt_of_ne (D.v_inj.ne nd.2) with bc|cb
    · exact D.sorted ab bc
    rcases lt_or_gt_of_ne (D.v_inj.ne nd.1.2) with ac|ca
    · exact D.flip (D.sorted ac cb)
    · exact D.rotate (D.sorted ca ab)
  · rcases lt_or_gt_of_ne (D.v_inj.ne nd.1.2) with ac|ca
    · exact D.flip (D.rotate (D.sorted ba ac))
    rcases lt_or_gt_of_ne (D.v_inj.ne nd.2) with bc|cb
    · exact D.rotate (D.rotate (D.sorted bc ca))
    · exact D.flip (D.rotate (D.rotate (D.sorted cb ba)))

def rays : Radial X where
  key := D.time
  dir := D.dir
  sep a b c nd := (D.all_triangles a b c nd).1
  rotate a b c nd := (D.all_triangles a b c nd).2.2.2.1.symm

theorem acyclic : D.rays.turns.Acyclic := by
  intro a b c d nd
  obtain ⟨p,_,first⟩ := exists_min_image univ D.v ⟨a,mem_univ _⟩
  have pos (x : X) : D.rays.dir p x = true := decide_eq_true (first x (mem_univ _))
  exact D.rays.acyclic pos a b c d nd

end MRCN.Split.Pseudolinear.Disk.Drawing
