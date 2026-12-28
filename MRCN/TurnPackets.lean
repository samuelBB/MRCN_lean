import MRCN.TurnSupport
import Mathlib.Data.Finset.Sort

/-! # An order with at most one sign change per four labels
Start with a supporting edge pq, put p first and sort the rest radially
at p. For four increasing labels the three-term relations exclude each
alternating subsequence of their four triple signs.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 900000
namespace MRCN.Split.Turns
open Finset
variable {X : Type} (t : Turns X) {n : ℕ}

def Packet (u v w y : Bool) : Prop :=
  (u = w → u = v) ∧ (u = y → u = v ∧ u = w) ∧ (v = y → v = w)

def Consistent (x : X ≃ Fin n) : Prop :=
  ∀ a b c d, x a < x b → x b < x c → x c < x d →
    Packet (t.side a b c) (t.side a b d) (t.side a c d) (t.side b c d)

private theorem packet_of_rays {p a b c d : X} (nd : [p,a,b,c,d].Nodup)
    (ab : t.side p a b = true) (ac : t.side p a c = true) (ad : t.side p a d = true)
    (bc : t.side p b c = true) (bd : t.side p b d = true) (cd : t.side p c d = true) :
    Packet (t.side a b c) (t.side a b d) (t.side a c d) (t.side b c d) := by
  simp at nd
  have A := t.gp a p b c d (by simp; grind)
  rw [t.cyc a b c (by simp; grind),t.cyc a c d (by simp; grind),
    t.cyc a d b (by simp; grind),t.last_rev a b d (by simp; grind),
    t.rev p a d (by simp; grind),t.rev p a b (by simp; grind),
    t.rev p a c (by simp; grind),ab,ac,ad] at A
  have B := t.gp b p a c d (by simp; grind)
  rw [t.last_rev a b c (by simp; grind),t.cyc b c d (by simp; grind),
    t.cyc b d a (by simp; grind),t.cyc a b d (by simp; grind),
    t.rev p b d (by simp; grind),t.rev p b a (by simp; grind),
    t.last_rev p a b (by simp; grind),t.rev p b c (by simp; grind),ab,bc,bd] at B
  have C := t.gp c p a b d (by simp; grind)
  rw [t.last_rev b c d (by simp; grind),t.cyc c d a (by simp; grind),
    t.cyc a c d (by simp; grind),t.rev p c d (by simp; grind),
    t.rev p c a (by simp; grind),t.last_rev p a c (by simp; grind),
    t.rev p c b (by simp; grind),t.last_rev p b c (by simp; grind),ac,bc,cd] at C
  have D := t.gp d p a b c (by simp; grind)
  rw [t.rev a c d (by simp; grind),t.rev p d c (by simp; grind),
    t.last_rev p c d (by simp; grind),t.rev p d a (by simp; grind),
    t.last_rev p a d (by simp; grind),t.rev p d b (by simp; grind),
    t.last_rev p b d (by simp; grind),ad,bd,cd] at D
  unfold varied at A B C D
  unfold Packet
  grind

private theorem consistent_of_first {x : X ≃ Fin n} {p : X}
    (first : ∀ a, a ≠ p → x p < x a)
    (h : ∀ a b, a ≠ p → x a < x b → t.side p a b = true) : t.Consistent x := by
  intro a b c d ab bc cd
  have ac := ab.trans bc
  have bd := bc.trans cd
  have ad := ac.trans cd
  have bp : b ≠ p := by
    rintro rfl
    exact ab.asymm (first a (ne_of_apply_ne x ab.ne))
  have cp : c ≠ p := ne_of_apply_ne x ((first b bp).trans bc).ne'
  by_cases ap : a = p
  · subst a
    rw [h b c bp bc,h b d bp bd,h c d cp cd]
    simp [Packet]
  have pa := first a ap
  apply t.packet_of_rays _ (h a b ap ab) (h a c ap ac) (h a d ap ad)
    (h b c bp bc) (h b d bp bd) (h c d cp cd)
  simp
  grind

theorem consistent_order [Fintype X] [Nontrivial X] (ac : t.Acyclic) :
    ∃ x : X ≃ Fin (Fintype.card X), t.Consistent x := by
  classical
  obtain ⟨p,q,hp,hq,pq,left⟩ := t.supporting_edge ac univ (by
    rw [card_univ]; exact Fintype.one_lt_card)
  let S := (univ : Finset X).erase p
  have mem (a) : a ∈ S ↔ a ≠ p := by simp [S]
  have out : p ∉ S := by simp [S]
  have lin := t.sector pq out true (fun a ha => left a (mem_univ _) ((mem a).mp ha))
  obtain ⟨r,hr⟩ := t.ray_numbers out lin
  let k (a : X) := if a = p then 0 else r a + 1
  have key (a b : X) (ap : a ≠ p) (bp : b ≠ p) (ab : a ≠ b) :
      k a < k b ↔ t.side p a b = true := by
    simpa [k,ap,bp] using hr a ((mem a).mpr ap) b ((mem b).mpr bp) ab
  have minp (a : X) (ap : a ≠ p) : k p < k a := by simp [k,ap]
  have inj : Function.Injective k := by
    intro a b eq
    by_contra ne
    have ap : a ≠ p := by rintro rfl; exact (minp b (Ne.symm ne)).ne eq
    have bp : b ≠ p := by rintro rfl; exact (minp a ne).ne' eq
    have l := mt (key a b ap bp ne).mpr (not_lt.mpr eq.ge)
    have u := mt (key b a bp ap (Ne.symm ne)).mpr (not_lt.mpr eq.le)
    rw [t.last_rev p a b (by simp; grind)] at u
    grind
  letI : LinearOrder X := LinearOrder.lift' k inj
  let o := (Fintype.orderIsoFinOfCardEq X rfl).symm
  have ord (a b) : o a < o b ↔ k a < k b := o.lt_iff_lt
  refine ⟨o.toEquiv,t.consistent_of_first (p:=p) (fun a ap => (ord p a).mpr (minp a ap)) ?_⟩
  intro a b ap ab
  have lt := (ord a b).mp ab
  have bp : b ≠ p := ne_of_apply_ne k ((minp a ap).trans lt).ne'
  exact (key a b ap bp (ne_of_apply_ne k lt.ne)).mp lt

end MRCN.Split.Turns
