import MRCN.DiskBoundary

/-! # Disk arrangements with antipodal terminals
The arrangement is indexed by edges. Its crossing condition applies to
every distinct pair, including edges incident at a common vertex.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk

variable {I X : Type} {R : ℝ}

def Chord.height (c : Chord R) := c.fn c.d

def CrossOnce (c d : Chord R) : Prop :=
  ∃ z s : ℝ, |z| < c.d ∧ |z| < d.d ∧ Exchange c.fn d.fn z s ∧
    0 < s * (d.height - c.height)

structure Arrangement (I : Type) where
  radiusSq : ℝ
  pos : 0 < radiusSq
  line : I → Chord radiusSq
  cross : ∀ i j, i ≠ j → CrossOnce (line i) (line j)

/-- Reading both semicircles from bottom to top gives reverse orders.
Each height occurs only once on a given semicircle. -/
theorem Arrangement.terminals (A : Arrangement I) (i j : I) (ne : i ≠ j) :
    (A.line i).height ≠ (A.line j).height ∧
    ((A.line i).height < (A.line j).height ↔
      (A.line j).fn (-(A.line j).d) < (A.line i).fn (-(A.line i).d)) := by
  obtain ⟨_,_,_,_,_,h⟩ := A.cross i j ne
  constructor
  · intro e
    rw [e,sub_self,mul_zero] at h
    exact lt_irrefl _ h
  · rw [(A.line j).antipodal,(A.line i).antipodal,neg_lt_neg_iff]
    rfl

/-- Enclose every ordered vertex pair, using the diagonal rows also
to include vertices with no incident edge. Repeated rows need no
meeting condition. -/
structure Enclosure (M : XCross X) where
  B : ℝ
  vertex : ∀ a, |(M.pt a).1| < B
  radiusSq : ℝ
  pos : 0 < radiusSq
  line : Pair X → Chord radiusSq
  wide : ∀ e, B < (line e).d
  fixed : ∀ e x, |x| < B → (line e).fn x = M.fn e x
  cross : ∀ e f, M.fn e ≠ M.fn f → CrossOnce (line e) (line f)

private theorem strip [Fintype X] (M : XCross X) :
    ∃ B : ℝ, 0 < B ∧ (∀ a, |(M.pt a).1| < B) ∧
    ∀ e f, M.fn e ≠ M.fn f → ∃ z s, |z| < B ∧ Exchange (M.fn e) (M.fn f) z s := by
  have pair (e f : Pair X) : ∃ z s, M.fn e ≠ M.fn f → Exchange (M.fn e) (M.fn f) z s := by
    by_cases h : M.fn e = M.fn f
    · exact ⟨0,0,fun bad => (bad h).elim⟩
    obtain ⟨z,s,m,w⟩ := M.cross e f h
    exact ⟨z,s,fun _ => exchange_of_cross m w⟩
  choose z s w using pair
  obtain ⟨B,b,h⟩ := bound (Sum.elim (fun a => (M.pt a).1)
    (fun p : Pair X × Pair X => z p.1 p.2))
  exact ⟨B,b,fun a => h (.inl a),fun e f ne =>
    ⟨z e f,s e f,h (.inr (e,f)),w e f ne⟩⟩

theorem enclose [Fintype X] (M : XCross X) : Nonempty (Enclosure M) := by
  obtain ⟨B,b,v,h⟩ := strip M
  obtain ⟨R,p,c,w⟩ := common_disk M.fn b
  have wide (e) : B < (c e).d := lt_trans (lt_add_one _) (w e).2
  refine ⟨⟨B,v,R,p,c,wide,?_,?_⟩⟩
  · intro e x hx
    rw [(w e).1]
    exact fixed_strip _ (abs_lt.mp hx).1.le (abs_lt.mp hx).2.le
  intro e f ne
  obtain ⟨z,s,l,t⟩ := h e f ne
  have ex := t.extend_strip (abs_lt.mp l).1 (abs_lt.mp l).2
  refine ⟨z,s,l.trans (wide e),l.trans (wide f),?_,?_⟩
  · rw [(w e).1,(w f).1]
    exact ex
  have ht (a) : (c a).height = extend B (M.fn a) (B+1) := by
    rw [Chord.height,(w a).1,(tails _ b (w a).2.le).1,
      (tails _ b (le_refl (B+1))).1]
  rw [ht e,ht f]
  exact ex.right _ ((abs_lt.mp l).2.trans (lt_add_one _))

end MRCN.Split.Pseudolinear.Disk
