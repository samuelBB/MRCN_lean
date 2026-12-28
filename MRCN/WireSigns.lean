import MRCN.WireTimes

/-! # A dual time certificate for the x-monotone drawing gap
Only increasing triples need sign checks. The two outside columns and
the interpolation are supplied by Wire.Sweep and Wire.Schedule.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace MRCN.Split.Pseudolinear.Wire.Times
variable {X : Type} {n : ℕ} (T : Times X n) {t : Turns X}

def Correct (t : Turns X) := ∀ a b c, T.x a < T.x b → T.x b < T.x c →
  t.side a b c = decide (T.τ a b < T.τ b c)

private def Reads (t : Turns X) (a b c : X) : Prop :=
    (T.before (T.τ a b) a c ∧ t.side a b c = decide (T.x a < T.x b)) ∨
    (T.before (T.τ a b) c a ∧ t.side a b c ≠ decide (T.x a < T.x b))

private theorem read_abc (h : T.Correct t) (a b c : X)
    (u : T.x a < T.x b) (v : T.x b < T.x c) :
    T.Reads t a b c := by
  have s := h a b c u v
  have z := T.between a b c u v
  have w := u.trans v
  simp only [Reads, before, T.symm c a, u, w, w.not_gt] at s z ⊢
  cases e : t.side a b c <;> simp [e] at s ⊢ <;> omega

private theorem read_acb (h : T.Correct t) (a b c : X)
    (nd : [a,b,c].Nodup) (u : T.x a < T.x c) (v : T.x c < T.x b) :
    T.Reads t a b c := by
  have s := h a c b u v
  rw [t.last_rev a b c nd] at s
  have z := T.between a c b u v
  have w := u.trans v
  simp only [Reads, before, T.symm c a, T.symm c b, u, w, u.not_gt] at s z ⊢
  cases e : t.side a b c <;> simp [e] at s ⊢ <;> omega

private theorem read_bac (h : T.Correct t) (a b c : X)
    (nd : [a,b,c].Nodup) (u : T.x b < T.x a) (v : T.x a < T.x c) :
    T.Reads t a b c := by
  have s := h b a c u v
  rw [t.rev a b c nd] at s
  have z := T.between b a c u v
  simp only [Reads, before, T.symm b a, T.symm c a, v, u.not_gt, v.not_gt] at s z ⊢
  cases e : t.side a b c <;> simp [e] at s ⊢ <;> omega

private theorem read_bca (h : T.Correct t) (a b c : X)
    (nd : [a,b,c].Nodup) (u : T.x b < T.x c) (v : T.x c < T.x a) :
    T.Reads t a b c := by
  have s := h b c a u v
  rw [t.cyc a b c nd] at s
  have z := T.between b c a u v
  have w := u.trans v
  simp only [Reads, before, T.symm b a, T.symm c a, v, v.not_gt, w.not_gt] at s z ⊢
  cases e : t.side a b c <;> simp [e] at s ⊢ <;> omega

private theorem read_cab (h : T.Correct t) (a b c : X)
    (nd : [a,b,c].Nodup) (u : T.x c < T.x a) (v : T.x a < T.x b) :
    T.Reads t a b c := by
  have s := h c a b u v
  have nd' : [b,c,a].Nodup := by simp at nd ⊢; grind
  rw [t.cyc b c a nd', t.cyc a b c nd] at s
  have z := T.between c a b u v
  simp only [Reads, before, T.symm c a, T.symm c b, u, v, u.not_gt] at s z ⊢
  cases e : t.side a b c <;> simp [e] at s ⊢ <;> omega

private theorem read_cba (h : T.Correct t) (a b c : X)
    (nd : [a,b,c].Nodup) (u : T.x c < T.x b) (v : T.x b < T.x a) :
    T.Reads t a b c := by
  have s := h c b a u v
  have nd' : [b,c,a].Nodup := by simp at nd ⊢; grind
  rw [t.rev b c a nd', t.cyc a b c nd] at s
  have z := T.between c b a u v
  have w := u.trans v
  simp only [Reads, before, T.symm b a, T.symm c a, T.symm c b, w, v.not_gt, w.not_gt] at s z ⊢
  cases e : t.side a b c <;> simp [e] at s ⊢ <;> omega

theorem read (h : T.Correct t) (a b c : X) (nd : [a,b,c].Nodup) :
    (T.before (T.τ a b) a c ∧ t.side a b c = decide (T.x a < T.x b)) ∨
    (T.before (T.τ a b) c a ∧ t.side a b c ≠ decide (T.x a < T.x b)) := by
  have ne := nd
  simp at ne
  rcases lt_or_gt_of_ne (T.x.injective.ne ne.1.1) with ab|ba
  · rcases lt_or_gt_of_ne (T.x.injective.ne ne.2) with bc|cb
    · exact T.read_abc h a b c ab bc
    rcases lt_or_gt_of_ne (T.x.injective.ne ne.1.2) with ac|ca
    · exact T.read_acb h a b c nd ac cb
    · exact T.read_cab h a b c nd ca ab
  · rcases lt_or_gt_of_ne (T.x.injective.ne ne.1.2) with ac|ca
    · exact T.read_bac h a b c nd ba ac
    rcases lt_or_gt_of_ne (T.x.injective.ne ne.2) with bc|cb
    · exact T.read_bca h a b c nd bc ca
    · exact T.read_cba h a b c nd cb ba

variable [Nontrivial X]

theorem signs (h : T.Correct t) : T.sweep.Signs t := by
  intro a b c nd
  have ne : a ≠ b := by simp at nd; exact nd.1.1
  let p := (T.row (a,b)).val.1
  have on := T.incident (a,b)
  rw [band,T.event ne] at on
  have left : ¬ T.before (T.τ a b) p a := by
    intro z
    rw [if_pos z] at on
    contradiction
  have right : ¬ T.before (T.τ a b) a p := by
    intro z
    rw [if_neg left,if_pos z] at on
    contradiction
  change T.band (T.row (a,b)) c =
    if t.side a b c = decide (T.x a < T.x b) then 0 else 2
  unfold band
  rw [T.event ne]
  rcases T.read h a b c nd with ⟨l,eq⟩|⟨r,eq⟩
  · have pos : T.before (T.τ a b) p c := by
      by_contra w
      exact T.trans _ c p a w right l
    rw [if_pos pos,if_pos eq]
  · have neg : T.before (T.τ a b) c p := by
      by_contra w
      exact T.trans _ a p c left w r
    have no : ¬ T.before (T.τ a b) p c := by
      rw [before,T.symm p c]
      unfold before at neg
      omega
    rw [if_neg no,if_pos neg,if_neg eq]

instance [Fintype X] : Fintype T.Link := by
  unfold Link
  infer_instance

theorem representation [Fintype X] (h : T.Correct t) :
    ∃ M : XCross X, M.chart.Uniform ∧ M.chart.Compatible t :=
  ⟨T.sweep.model,T.sweep.realizes (T.signs h)⟩

end MRCN.Split.Pseudolinear.Wire.Times

namespace MRCN.Example.Witness
open Split Split.Pseudolinear

theorem drawing_gap_times {n : ℕ} (T : Wire.Times Node n) (h : T.Correct orders.turns) :
    ∃ arc, crossDrawn (Graph.ends fixed 0 1) arc ∧ ∀ d : Node → Pt,
      Graph.properCount fixed 0 1 d + 104 ≤ arcTotal (Graph.ends fixed 0 1) arc (fun _ => 1) := by
  letI : Nontrivial Node := ⟨⟨.inl 0,.inl 1,by simp⟩⟩
  obtain ⟨M,u,c⟩ := T.representation h
  exact drawing_gap_xcross M c u

end MRCN.Example.Witness
