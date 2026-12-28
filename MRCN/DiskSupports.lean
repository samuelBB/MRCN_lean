import MRCN.DiskParallel
import MRCN.DiskCrossings

/-! # Enclosing finite graph supports, including parallel classes
The vertex rows participate only in the radius bound. We retain the
original placement and all parameters on the bounded arcs.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk

variable {X I : Type} {G : I → Pair X} {arc : I → unitInterval → Pt}

structure Supports (G : I → Pair X) (arc : I → unitInterval → Pt) where
  simple : Graph.Simple G
  pt : X → Pt
  inj : Function.Injective pt
  start : ∀ i, arc i 0 = pt (G i).1
  finish : ∀ i, arc i 1 = pt (G i).2
  cont : ∀ i, Continuous (arc i)
  sweep : ∀ i, Function.Injective fun t => (arc i t).1
  avoids : ∀ i t, interior t → ∀ a, arc i t ≠ pt a
  fn : I → C(ℝ, ℝ)
  onLine : ∀ i t, fn i (arc i t).1 = (arc i t).2
  pairs : ∀ i j, i ≠ j → Compatible (fn i) (fn j)

def Drawing.supports (D : Drawing G arc) : Supports G arc :=
  ⟨D.simple,D.pt,D.inj,D.start,D.finish,D.cont,D.sweep,D.avoids,
    fun i => (D.A.line i).fn,fun i t => (D.onLine i t).2,by
      intro i j ne
      obtain ⟨z,s,_,_,h,_⟩ := D.A.cross i j ne
      exact .inl ⟨z,s,h⟩⟩

namespace Supports
variable (S : Supports G arc)

private theorem bounded {B : ℝ} (v : ∀ a, |(S.pt a).1| < B)
    (i : I) (t : unitInterval) : |(arc i t).1| < B := by
  have l : |(arc i 0).1| < B := by rw [S.start]; exact v _
  have u : |(arc i 1).1| < B := by rw [S.finish]; exact v _
  have c : Continuous fun a => (arc i a).1 := (S.cont i).fst
  have a : (0 : unitInterval) ≤ t := bot_le
  have d : t ≤ (1 : unitInterval) := le_top
  apply abs_lt.mpr
  rcases c.strictMono_of_inj_boundedOrder' (S.sweep i) with inc|dec
  · exact ⟨(abs_lt.mp l).1.trans_le (inc.monotone a),
      (inc.monotone d).trans_lt (abs_lt.mp u).2⟩
  · exact ⟨(abs_lt.mp u).1.trans_le (dec.antitone d),
      (dec.antitone a).trans_lt (abs_lt.mp l).2⟩

private theorem clip_pair {R L : ℝ} (p : 0 < L) (c d : Chord R) (f g : C(ℝ, ℝ))
    (a : c.fn = extend L f ∧ L+1 < c.d) (b : d.fn = extend L g ∧ L+1 < d.d)
    {z s : ℝ} (hz : |z| < L) (e : Exchange f g z s) : CrossOnce c d := by
  have ex := e.extend_strip (abs_lt.mp hz).1 (abs_lt.mp hz).2
  have w := hz.trans (lt_add_one _)
  refine ⟨z,s,w.trans a.2,w.trans b.2,?_,?_⟩
  · rw [a.1,b.1]
    exact ex
  rw [Chord.height,Chord.height,a.1,b.1,(tails f p a.2.le).1,(tails g p b.2.le).1,
    ← (tails f p (le_refl (L+1))).1,← (tails g p (le_refl (L+1))).1]
  exact ex.right _ ((le_abs_self z).trans_lt w)

variable [Fintype X] [Fintype I]

theorem enclose : ∃ D : Drawing G arc, D.pt = S.pt := by
  obtain ⟨B,b,v,_,pairs⟩ := simultaneous S.fn (fun a => (S.pt a).1) S.pairs
  let L := B+2
  have bl : B < L := by dsimp [L]; linarith
  have p := b.trans bl
  let F : I ⊕ X → C(ℝ, ℝ) := Sum.elim (fun i => reverseTail B (S.fn i))
    (fun a => ContinuousMap.const ℝ (S.pt a).2)
  obtain ⟨R,r,c,h⟩ := common_disk F p
  have wide (i) : B < (c i).d := bl.trans ((lt_add_one _).trans (h i).2)
  have fixed (i) (x : ℝ) (hx : |x| < B) : (c i).fn x = F i x := by
    obtain ⟨l,u⟩ := abs_lt.mp (hx.trans bl)
    rw [(h i).1,fixed_strip _ l.le u.le]
  have cross (i j : I) (ne : i ≠ j) : CrossOnce (c (.inl i)) (c (.inl j)) := by
    obtain ⟨z,s,hz,e⟩ := pairs i j ne
    exact clip_pair p _ _ _ _ (h (.inl i)) (h (.inl j))
      (hz.trans (by dsimp [L]; linarith : B+1 < L)) e
  let A : Arrangement I := ⟨R,r,fun i => c (.inl i),cross⟩
  refine ⟨⟨S.simple,A,S.pt,S.inj,?_,S.start,S.finish,S.cont,S.sweep,?_,S.avoids⟩,rfl⟩
  · intro a
    have t := (c (.inr a)).inside _ ((v a).trans (wide _))
    rw [fixed _ _ (v a)] at t
    exact t
  · intro i t
    have x := S.bounded v i t
    exact ⟨x.trans (wide (.inl i)),(fixed (.inl i) _ x).trans
      ((reverseTail_fixed (S.fn i) b x.le).trans (S.onLine i t))⟩

theorem transfer : ∃ D : Drawing G arc, D.pt = S.pt ∧
    (∀ i j, D.Proper i j ↔ arcCross G arc i j) ∧ ∀ w, D.total w = arcTotal G arc w := by
  obtain ⟨D,h⟩ := S.enclose
  exact ⟨D,h,D.proper_iff,D.total_eq⟩

end Supports

theorem empty_edges [Fintype X] (pt : X → Pt) (inj : Function.Injective pt)
    (g : Empty → Pair X) (a : Empty → unitInterval → Pt) :
    ∃ D : Drawing g a, D.pt = pt := by
  have simple : Graph.Simple g := by
    exact ⟨(fun i => nomatch i),(fun {i} => nomatch i),(fun i => nomatch i)⟩
  let S : Supports g a := {
    simple := simple
    pt := pt
    inj := inj
    start i := nomatch i
    finish i := nomatch i
    cont i := nomatch i
    sweep i := nomatch i
    avoids i := nomatch i
    fn i := nomatch i
    onLine i := nomatch i
    pairs i := nomatch i }
  exact S.enclose

end MRCN.Split.Pseudolinear.Disk
