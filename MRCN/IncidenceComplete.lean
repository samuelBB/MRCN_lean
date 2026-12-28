import MRCN.IncidenceChain
import MRCN.IncidenceSeparators

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace MRCN.Incidence
open Gate Record

private theorem origin (f : Form) (g : Source.Genuine f) : ∃ o, f.val o = 0 := by
  by_cases hb : f.b = 0
  · have ha := g.resolve_right (fun nz => nz hb)
    refine ⟨(-f.c/f.a,0),?_⟩
    simp [Form.val,hb,mul_comm f.a,ha]
  · refine ⟨(0,-f.c/f.b),?_⟩
    simp [Form.val,mul_comm f.b,hb]

private def linePoint (f : Form) (o : Pt) (t : ℝ) : Pt :=
  (o.1 + t*f.b, o.2 - t*f.a)

private theorem line_parameter (f : Form) (g : Source.Genuine f)
    {o y : Pt} (ho : f.val o = 0) (hy : f.val y = 0) : ∃ t, linePoint f o t = y := by
  have h : f.a*(y.1-o.1) + f.b*(y.2-o.2) = 0 := by
    simp only [Form.val] at ho hy
    linear_combination hy-ho
  have q : 0 < f.a^2+f.b^2 := by
    rcases g with a|b <;> positivity
  refine ⟨((y.1-o.1)*f.b - (y.2-o.2)*f.a)/(f.a^2+f.b^2),Prod.ext ?_ ?_⟩
  · dsimp [linePoint]
    field_simp [q.ne']
    linear_combination -f.a*h
  · dsimp [linePoint]
    field_simp [q.ne']
    linear_combination -f.b*h

private theorem line_mix (f : Form) (o : Pt) (u v t : ℝ) :
    mix (linePoint f o u) (linePoint f o v) t = linePoint f o ((1-t)*u+t*v) := by
  apply Prod.ext <;> simp only [mix,linePoint] <;> ring

private theorem cross_large (f : Form) (g : Source.Genuine f)
    {o x y : Pt} (ho : f.val o = 0) (opp : (f.val x)*(f.val y) < 0) :
    Strip.Large (fun T => Cross (linePoint f o (-T)) (linePoint f o T) x y) := by
  obtain ⟨v,hv0,hv1,hv⟩ := zeroMix opp
  obtain ⟨t,eq⟩ := line_parameter f g ho hv
  refine ⟨|t|, fun T ht => ?_⟩
  have hp := (abs_nonneg t).trans_lt ht
  have lo := (neg_le_abs t).trans_lt ht
  have hi := (le_abs_self t).trans_lt ht
  let u := (t+T)/(2*T)
  have u0 : 0 < u := div_pos (by linarith) (by positivity)
  have u1 : u < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have ueq : (1-u)*(-T)+u*T = t := by
    dsimp [u]
    field_simp [hp.ne']
    ring
  have meet : mix (linePoint f o (-T)) (linePoint f o T) u = mix x y v := by
    rw [line_mix,ueq,eq]
  have directions :
      ((linePoint f o T).1-(linePoint f o (-T)).1)*(y.2-x.2) -
          ((linePoint f o T).2-(linePoint f o (-T)).2)*(y.1-x.1)
        = 2*T*(f.val y-f.val x) := by simp only [linePoint,Form.val]; ring
  apply (Graph.proper_iff _ _ _ _).mp
  refine ⟨u,v,u0,u1,hv0,hv1,meet,?_⟩
  rw [directions]
  refine mul_ne_zero (by positivity) ?_
  rcases diffSide opp with hd | hd <;> linarith [hd.1,hd.2]

/-- One segment on the form's zero line crosses all the prescribed segments.
The two reference points serve every sign test in the row. -/
theorem row_crossings {V : Type} (S : Finset V) (b : V → Bool) (z : V → Pt)
    (f : Form) (g : Source.Genuine f) (h : ∀ v ∈ S, Strict (b v) (f.val (z v))) :
    ∃ A B Pp Pm : Pt, Cross A B Pp Pm ∧
      ∀ v ∈ S, Cross A B (z v) (if b v then Pm else Pp) := by
  obtain ⟨o,ho⟩ := origin f g
  let Pp : Pt := (o.1+f.a,o.2+f.b)
  let Pm : Pt := (o.1-f.a,o.2-f.b)
  have q : 0 < f.a^2+f.b^2 := by rcases g with a|b <;> positivity
  have ppos : 0 < f.val Pp := by
    simp only [Pp,Form.val] at ho ⊢
    nlinarith only [q,ho]
  have mneg : f.val Pm < 0 := by
    simp only [Pm,Form.val] at ho ⊢
    nlinarith only [q,ho]
  let pair : Option ↥S → Pt × Pt := fun t => match t with
    | none => (Pp,Pm)
    | some w => (z w, if b w then Pm else Pp)
  have side (j : Option ↥S) : (f.val (pair j).1)*(f.val (pair j).2) < 0 := by
    cases j with
    | none => exact mul_neg_of_pos_of_neg ppos mneg
    | some w =>
      have hs := h w w.property
      cases e : b w with
      | false =>
        have hw : f.val (z w) < 0 := by simpa [Strict,e] using hs
        simpa [pair,e] using mul_neg_of_neg_of_pos hw ppos
      | true =>
        have hw : 0 < f.val (z w) := by simpa [Strict,e] using hs
        simpa [pair,e] using mul_neg_of_pos_of_neg hw mneg
  obtain ⟨T,_,cross⟩ := Strip.pick (Strip.allLarge fun j => cross_large f g ho (side j))
  exact ⟨_,_,Pp,Pm,cross none,fun v hv => cross (some ⟨v,hv⟩)⟩

namespace Bounded
variable {I V : Type} [Fintype I] [Fintype V] (R : I → Finset V) (pos : I → V → Bool)

theorem bounded_complete_with (assign : Use R → Node R pos)
    (base : ∀ u, (assign u).1 = pt R pos u) (h : Orig R pos) : Realizes (sgnWith R pos assign) := by
  obtain ⟨x,f,hf⟩ := h
  have rows (i : I) := row_crossings (R i) (pos i) x (f i) (hf i).1 (hf i).2
  choose A B Pp Pm hrow using rows
  let z : Base I V → Pt := Sum.elim x (fun (i,j) => (![A i,B i,Pp i,Pm i] : Fin 4 → Pt) j)
  have crosses (r : Test R) :
      Cross (z (pt R pos (r,0))) (z (pt R pos (r,1))) (z (pt R pos (r,2))) (z (pt R pos (r,3))) := by
    rcases r with i | ⟨⟨i,v⟩,hv⟩
    · exact (hrow i).1
    · have hit := (hrow i).2 v hv
      cases e : pos i v <;> simpa [pt,z,e] using hit
  have sep (r : Test R × Six) := crosses_separates (p := fun k => z (pt R pos (r.1,k)))
    (crosses r.1) r.2.val r.2.property.2
  choose L hL using sep
  exact realizes_of_separators_with R pos assign base z L (fun r => (hL r).1) (fun r => (hL r).2)

theorem bounded_complete (h : Orig R pos) : Realizes (sgn R pos) := by
  rw [← sgnWith_nodeOf]
  exact bounded_complete_with R pos (nodeOf R pos) (fun _ => rfl) h

/-- Realizability is independent of the order of uses over each base.
Even distinct tests sharing a node are allowed here. -/
theorem bounded_iff_with (assign : Use R → Node R pos)
    (base : ∀ u, (assign u).1 = pt R pos u) :
    Realizes (sgnWith R pos assign) ↔ Orig R pos :=
  ⟨bounded_sound_with R pos assign base, bounded_complete_with R pos assign base⟩

theorem bounded_iff : Realizes (sgn R pos) ↔ Orig R pos :=
  ⟨bounded_sound R pos,bounded_complete R pos⟩

end Bounded
end MRCN.Incidence
