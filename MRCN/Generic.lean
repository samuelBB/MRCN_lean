import MRCN.Directions
set_option autoImplicit false
noncomputable section
namespace MRCN.Lattice

variable {X : Type} [Fintype X] {d : X → Pt}

/-- Each unordered pair is written in increasing tag order. For the last
condition, order the three pairs by their larger endpoints. The stated
inequalities cover every triple of pairwise independent supports. -/
structure Generic (d : X → Pt) : Prop where
  gp : Graph.gp d
  distinct : Function.Injective (fun i => (d i).1)
  nonparallel : ∀ i j k l, tag i < tag j → tag k < tag l → i ≠ k ∨ j ≠ l →
    slope (d i) (d j) ≠ slope (d k) (d l)
  noThree : ∀ i j k l m n, tag i < tag j → tag k < tag l → tag m < tag n →
    tag j < tag l → tag l < tag n → m ≠ i → m ≠ j →
    ∀ r, det (d i) (d j) r = 0 → det (d k) (d l) r = 0 → det (d m) (d n) r ≠ 0

theorem coincident {p q r : Pt} (x : p.1 ≠ q.1) (u : p.1 = r.1) (e : det p q r = 0) :
    r = p := by
  exact Prod.ext u.symm (by rw [on x e,level,← u,sub_self,mul_zero,add_zero])

theorem Good.generic (g : Good d) : Generic d := by
  refine ⟨g.general,g.xs,?_,?_⟩
  · intro i j k l a b ne
    by_cases h : j = l
    · subst l
      have c : i ≠ k := ne.resolve_right (not_not.mpr rfl)
      rw [swap (d i),swap (d k)]
      intro y
      have u := delta (p:=d k) (q:=d j) (g.xs.ne (fun w => b.ne (congrArg tag w)))
      have v := delta (p:=d i) (q:=d j) (g.xs.ne (fun w => a.ne (congrArg tag w)))
      rw [swap,← y] at u
      rw [swap] at v
      apply g.angle b a c.symm
      simp only [det,join,Form.val]
      linear_combination ((d j).1-(d k).1)*v - ((d j).1-(d i).1)*u
    exact g.directions a b h
  · intro i j k l m n a b c u v mi mj r e f w
    have x : (d i).1 ≠ (d j).1 := g.xs.ne (fun z => a.ne (congrArg tag z))
    have y : (d k).1 ≠ (d l).1 := g.xs.ne (fun z => b.ne (congrArg tag z))
    have z : (d m).1 ≠ (d n).1 := g.xs.ne (fun z => c.ne (congrArg tag z))
    have hx : (d m).1 ≠ r.1 := by
      intro h
      have t := coincident z h w
      exact g.general.2 i j m (fun z => a.ne (congrArg tag z)) mj.symm mi.symm (t ▸ e)
    apply (g.safe n).2 m i j k l c (a.trans (u.trans v)) (u.trans v) (b.trans v) v
    rw [intersection x y (g.directions a b (fun s => u.ne (congrArg tag s))) e f,level,
      solve hx (on z w)]
    exact delta z
end MRCN.Lattice
