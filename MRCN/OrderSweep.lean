import MRCN.OrderMaximum
import MRCN.Folding

/-! Every finite acyclic order type has a sweep order, from the sign axioms
alone. Take a hull edge and rank the points by angle around its first end.
No representation by pseudolines or parallel sweep is used. Hence folding
holds for all abstract order types. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace MRCN.Split
namespace Turns
variable {X : Type} (t : Turns X)

/-- The six orientations of a triple. -/
theorem forms {a b c : X} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    t.side b c a = t.side a b c ∧ t.side c a b = t.side a b c ∧ t.side b a c = !t.side a b c ∧
      t.side a c b = !t.side a b c ∧ t.side c b a = !t.side a b c := by
  have h1 := t.cyc a b c (by simp; grind)
  have h2 := t.cyc c a b (by simp; grind)
  have h3 := t.rev a b c (by simp; grind)
  have h4 := t.last_rev a b c (by simp; grind)
  have h5 := t.cyc a c b (by simp; grind)
  exact ⟨h1, h2.symm, h3, h4, h5.trans h4⟩

/-- A point inside a triangle that lies left of pm is left of pm. -/
theorem inside_left {p m x c d e : X} (nd : [p,m,x,c,d,e].Nodup) (ac : t.Acyclic)
    (hc : t.side p m c = true) (hd : t.side p m d = true) (he : t.side p m e = true)
    (i : t.inside x c d e = true) : t.side p m x = true := by
  simp at nd
  have a1 := ac x c d e (by simp; grind)
  have g1 := t.gp p m x c d (by simp; grind)
  have g2 := t.gp x c p d e (by simp; grind)
  have g3 := t.gp p m x c e (by simp; grind)
  have g4 := t.gp c d p x e (by simp; grind)
  have g5 := t.gp p m x d e (by simp; grind)
  have g6 := t.gp d e p x c (by simp; grind)
  have f1 := t.forms (a := p) (b := m) (c := x) (by grind) (by grind) (by grind)
  have f2 := t.forms (a := p) (b := m) (c := c) (by grind) (by grind) (by grind)
  have f3 := t.forms (a := p) (b := m) (c := d) (by grind) (by grind) (by grind)
  have f4 := t.forms (a := p) (b := m) (c := e) (by grind) (by grind) (by grind)
  have f5 := t.forms (a := p) (b := x) (c := c) (by grind) (by grind) (by grind)
  have f6 := t.forms (a := p) (b := x) (c := d) (by grind) (by grind) (by grind)
  have f7 := t.forms (a := p) (b := x) (c := e) (by grind) (by grind) (by grind)
  have f8 := t.forms (a := p) (b := c) (c := d) (by grind) (by grind) (by grind)
  have f9 := t.forms (a := p) (b := c) (c := e) (by grind) (by grind) (by grind)
  have f10 := t.forms (a := p) (b := d) (c := e) (by grind) (by grind) (by grind)
  have f11 := t.forms (a := x) (b := c) (c := d) (by grind) (by grind) (by grind)
  have f12 := t.forms (a := x) (b := c) (c := e) (by grind) (by grind) (by grind)
  have f13 := t.forms (a := x) (b := d) (c := e) (by grind) (by grind) (by grind)
  have f14 := t.forms (a := c) (b := d) (c := e) (by grind) (by grind) (by grind)
  clear nd
  by_contra bad
  unfold inside three at i
  unfold varied at *
  grind

/-- The same when the triangle has the corner p. -/
theorem inside_left_first {p m x d e : X} (nd : [p,m,x,d,e].Nodup) (ac : t.Acyclic)
    (hd : t.side p m d = true) (he : t.side p m e = true)
    (i : t.inside x p d e = true) : t.side p m x = true := by
  simp at nd
  have a1 := ac p x d e (by simp; grind)
  have g1 := t.gp p m x d e (by simp; grind)
  have f1 := t.forms (a := p) (b := x) (c := d) (by grind) (by grind) (by grind)
  have f2 := t.forms (a := p) (b := x) (c := e) (by grind) (by grind) (by grind)
  have f3 := t.forms (a := p) (b := d) (c := e) (by grind) (by grind) (by grind)
  have f4 := t.forms (a := x) (b := d) (c := e) (by grind) (by grind) (by grind)
  clear nd
  by_contra bad
  unfold inside three at i
  unfold varied at *
  grind

/-- The same when the triangle has the corner m. -/
theorem inside_left_second {p m x d e : X} (nd : [p,m,x,d,e].Nodup) (ac : t.Acyclic)
    (hd : t.side p m d = true) (he : t.side p m e = true)
    (i : t.inside x m d e = true) : t.side p m x = true := by
  simp at nd
  have a1 := ac m x d e (by simp; grind)
  have g1 := t.gp m x p d e (by simp; grind)
  have f1 := t.forms (a := m) (b := x) (c := d) (by grind) (by grind) (by grind)
  have f2 := t.forms (a := m) (b := x) (c := e) (by grind) (by grind) (by grind)
  have f3 := t.forms (a := m) (b := d) (c := e) (by grind) (by grind) (by grind)
  have f4 := t.forms (a := x) (b := d) (c := e) (by grind) (by grind) (by grind)
  have f5 := t.forms (a := p) (b := m) (c := x) (by grind) (by grind) (by grind)
  have f6 := t.forms (a := p) (b := m) (c := d) (by grind) (by grind) (by grind)
  have f7 := t.forms (a := p) (b := m) (c := e) (by grind) (by grind) (by grind)
  have f8 := t.forms (a := p) (b := x) (c := d) (by grind) (by grind) (by grind)
  have f9 := t.forms (a := p) (b := x) (c := e) (by grind) (by grind) (by grind)
  have f10 := t.forms (a := p) (b := d) (c := e) (by grind) (by grind) (by grind)
  clear nd
  by_contra bad
  unfold inside three at i
  unfold varied at *
  grind

theorem inside_left_both {p m x e : X} (nd : [p,m,x,e].Nodup) (ac : t.Acyclic)
    (he : t.side p m e = true) (i : t.inside x p m e = true) : t.side p m x = true := by
  unfold inside three at i
  simp only [Bool.and_eq_true, beq_iff_eq] at i
  simp at nd
  have a1 := ac p m x e (by simp; grind)
  have f1 := t.forms (a := m) (b := x) (c := e) (by grind) (by grind) (by grind)
  have f2 := t.forms (a := p) (b := x) (c := e) (by grind) (by grind) (by grind)
  have f3 := t.forms (a := p) (b := m) (c := e) (by grind) (by grind) (by grind)
  clear nd
  by_contra bad
  grind

/-- Around a point with the others on one side of a line through it, no
three other points surround it. -/
theorem not_inside {p m a b c : X} (nd : [p,a,b,c].Nodup) (pm : p ≠ m)
    (left : ∀ y ∈ [a,b,c], y ≠ m → t.side p m y = true) : t.inside p a b c = false := by
  simp at nd left
  obtain ⟨la, lb, lc⟩ := left
  have f1 := t.forms (a := p) (b := a) (c := b) (by grind) (by grind) (by grind)
  have f2 := t.forms (a := p) (b := b) (c := c) (by grind) (by grind) (by grind)
  have f3 := t.forms (a := p) (b := a) (c := c) (by grind) (by grind) (by grind)
  unfold inside three
  by_cases am : a = m
  · subst am
    have := lb (by grind); have := lc (by grind)
    clear nd; grind
  by_cases bm : b = m
  · subst bm
    have := la (by grind); have := lc (by grind)
    clear nd; grind
  by_cases cm : c = m
  · subst cm
    have := la (by grind); have := lb (by grind)
    clear nd; grind
  have ha := la am
  have hb := lb bm
  have hc := lc cm
  have g := t.gp p m a b c (by simp; grind)
  clear nd
  unfold varied at g
  grind

theorem inside_rot {x a b c : X} : t.inside x b c a = t.inside x a b c := by
  unfold inside three
  cases t.side a b x <;> cases t.side b c x <;> cases t.side c a x <;> rfl

/-- The same for any triangle whose corners lie on or left of pm. -/
theorem inside_left_any {p m x c d e : X} (nd : [x,c,d,e].Nodup) (ac : t.Acyclic)
    (pm : p ≠ m) (xp : x ≠ p) (xm : x ≠ m)
    (left : ∀ y ∈ [c,d,e], y ≠ p → y ≠ m → t.side p m y = true)
    (i : t.inside x c d e = true) : t.side p m x = true := by
  have swap {x a b c : X} (nd : [x,a,b,c].Nodup) : t.inside x a c b = t.inside x a b c := by
    simp at nd
    have f1 := t.forms (a := x) (b := a) (c := b) (by grind) (by grind) (by grind)
    have f2 := t.forms (a := x) (b := b) (c := c) (by grind) (by grind) (by grind)
    have f3 := t.forms (a := x) (b := a) (c := c) (by grind) (by grind) (by grind)
    unfold inside three
    clear nd
    grind
  have first {d e : X} (nd : [x,p,d,e].Nodup)
      (left : ∀ y ∈ [d,e], y ≠ m → t.side p m y = true) (i : t.inside x p d e = true) : t.side p m x = true := by
    by_cases dm : d = m
    · subst dm
      refine t.inside_left_both (e := e) (by simp at nd ⊢; grind) ac (left e (by simp) (by simp at nd; grind)) i
    by_cases em : e = m
    · subst em
      rw [← swap nd] at i
      refine t.inside_left_both (e := d) (by simp at nd ⊢; grind) ac (left d (by simp) dm) i
    exact t.inside_left_first (d := d) (e := e) (by simp at nd ⊢; grind) ac (left d (by simp) dm) (left e (by simp) em) i
  have second {d e : X} (nd : [x,m,d,e].Nodup) (dp : d ≠ p) (ep : e ≠ p)
      (left : ∀ y ∈ [d,e], y ≠ m → t.side p m y = true) (i : t.inside x m d e = true) : t.side p m x = true :=
    t.inside_left_second (d := d) (e := e) (by simp at nd ⊢; grind) ac (left d (by simp) (by simp at nd; grind))
      (left e (by simp) (by simp at nd; grind)) i
  have i1 : t.inside x d e c = true := t.inside_rot.trans i
  have i2 : t.inside x e c d = true := t.inside_rot.trans i1
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at left
  simp at nd
  by_cases h1 : c = p
  · subst h1; exact first (by simp; grind) (by simp; grind) i
  by_cases h2 : d = p
  · subst h2; exact first (by simp; grind) (by simp; grind) i1
  by_cases h3 : e = p
  · subst h3; exact first (by simp; grind) (by simp; grind) i2
  by_cases h4 : c = m
  · subst h4; exact second (by simp; grind) h2 h3 (by simp; grind) i
  by_cases h5 : d = m
  · subst h5; exact second (by simp; grind) h3 h1 (by simp; grind) i1
  by_cases h6 : e = m
  · subst h6; exact second (by simp; grind) h1 h2 (by simp; grind) i2
  exact t.inside_left (by simp; grind) ac (left.1 h1 h4) (left.2.1 h2 h5) (left.2.2 h3 h6) i

theorem turn_trans {p a b c : X} (nd : [p,a,b,c].Nodup) (i : t.inside p a b c = false)
    (ab : t.side p a b = true) (bc : t.side p b c = true) : t.side p a c = true := by
  simp at nd
  have f1 := t.forms (a := p) (b := a) (c := b) (by grind) (by grind) (by grind)
  have f2 := t.forms (a := p) (b := b) (c := c) (by grind) (by grind) (by grind)
  have f3 := t.forms (a := p) (b := a) (c := c) (by grind) (by grind) (by grind)
  unfold inside three at i
  clear nd
  grind

variable [DecidableEq X]

/-- Every finite set of at least two points has a hull edge. -/
theorem hull_edge (ac : t.Acyclic) (S : Finset X) : 2 ≤ S.card →
    ∃ p ∈ S, ∃ m ∈ S, p ≠ m ∧ ∀ y ∈ S, y ≠ p → y ≠ m → t.side p m y = true := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S xS ih =>
    intro big
    rw [Finset.card_insert_of_notMem xS] at big
    by_cases h : ∃ c ∈ S, ∃ d ∈ S, ∃ e ∈ S, [x,c,d,e].Nodup ∧ t.inside x c d e = true
    · obtain ⟨c, hc, d, hd, e, he, nd, i⟩ := h
      have two : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨c, hc, d, hd, by simp at nd; grind⟩
      obtain ⟨p, hp, m, hm, pm, left⟩ := ih two
      refine ⟨p, Finset.mem_insert_of_mem hp, m, Finset.mem_insert_of_mem hm, pm, fun y hy yp ym => ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hy
      · refine t.inside_left_any nd ac pm yp ym (fun z hz => left z ?_) i
        simp at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      · exact left y hy yp ym
    · have low : ∀ T : Finset X, T ⊆ S → T.Nonempty → ∃ m ∈ T, ∀ y ∈ T, y ≠ m → t.side x m y = true := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | insert z T zT ih' =>
          intro sub _
          have zS := sub (Finset.mem_insert_self z T)
          rcases T.eq_empty_or_nonempty with rfl | ne
          · exact ⟨z, by simp, by simp⟩
          obtain ⟨m, mT, min⟩ := ih' (fun y hy => sub (Finset.mem_insert_of_mem hy)) ne
          have mS := sub (Finset.mem_insert_of_mem mT)
          have xz : x ≠ z := fun e => xS (e ▸ zS)
          have xm : x ≠ m := fun e => xS (e ▸ mS)
          have zm : z ≠ m := fun e => zT (e ▸ mT)
          by_cases s : t.side x m z = true
          · refine ⟨m, Finset.mem_insert_of_mem mT, fun y hy ym => ?_⟩
            rcases Finset.mem_insert.mp hy with rfl | hy
            · exact s
            · exact min y hy ym
          · have s' : t.side x z m = true := by
              have := (t.forms xm xz zm.symm).2.2.2.1
              rw [this]; simpa using s
            refine ⟨z, Finset.mem_insert_self z T, fun y hy yz => ?_⟩
            rcases Finset.mem_insert.mp hy with rfl | hy
            · exact absurd rfl yz
            by_cases ym : y = m
            · rw [ym]; exact s'
            have yS := sub (Finset.mem_insert_of_mem hy)
            have xy : x ≠ y := fun e => xS (e ▸ yS)
            have nd : [x,z,m,y].Nodup := by simp; grind
            refine t.turn_trans nd ?_ s' (min y hy ym)
            by_contra i
            exact h ⟨z, zS, m, mS, y, yS, nd, by simpa using i⟩
      obtain ⟨m, hm, min⟩ := low S (Finset.Subset.refl S) (Finset.card_pos.mp (by omega))
      refine ⟨x, Finset.mem_insert_self x S, m, Finset.mem_insert_of_mem hm, fun e => xS (e ▸ hm), fun y hy yx ym => ?_⟩
      exact min y ((Finset.mem_insert.mp hy).resolve_left yx) ym

/-- Points ranked by angle around p. -/
def angular [Fintype X] (p y : X) : ℕ :=
  if y = p then 0 else 1 + (Finset.univ.filter fun z => z ≠ p ∧ z ≠ y ∧ t.side p z y = true).card

theorem angular_lt [Fintype X] {p a b : X} (ex : t.extreme p) (pa : p ≠ a) (pb : p ≠ b) (ab : a ≠ b)
    (s : t.side p a b = true) : t.angular p a < t.angular p b := by
  unfold angular
  rw [if_neg pa.symm, if_neg pb.symm]
  refine Nat.add_lt_add_left (Finset.card_lt_card ⟨fun z hz => ?_, fun sub => ?_⟩) 1
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    obtain ⟨zp, za, zs⟩ := hz
    have zb : z ≠ b := by
      rintro rfl
      have := (t.forms pa pb ab).2.2.2.1
      rw [s] at this
      simp [this] at zs
    have nd : [p,z,a,b].Nodup := by simp; grind
    exact ⟨zp, zb, t.turn_trans nd (ex _ _ _ nd) zs s⟩
  · have := sub (Finset.mem_filter.mpr ⟨Finset.mem_univ a, pa.symm, ab, s⟩)
    simp at this

theorem angular_iff [Fintype X] {p a b : X} (ex : t.extreme p) (pa : p ≠ a) (pb : p ≠ b) (ab : a ≠ b) :
    t.angular p a < t.angular p b ↔ t.side p a b = true := by
  refine ⟨fun h => ?_, t.angular_lt ex pa pb ab⟩
  by_contra s
  have s' : t.side p b a = true := by rw [(t.forms pa pb ab).2.2.2.1]; simpa using s
  exact (t.angular_lt ex pb pa ab.symm s').not_gt h

/-- An edge pair separated in the angular order does not cross. -/
theorem angular_sep [Fintype X] {p : X} (ex : t.extreme p) {a b c d : X} (nd : [a,b,c,d].Nodup)
    (h : t.hit a b c d = true) (sep : Fold.before (t.angular p) (a,b) (c,d)) : False := by
  obtain ⟨s1, s2, s3, s4⟩ := sep
  simp only at s1 s2 s3 s4
  have zero : t.angular p p = 0 := if_pos rfl
  have cp : p ≠ c := by rintro rfl; omega
  have dp : p ≠ d := by rintro rfl; omega
  simp at nd
  unfold hit discord at h
  by_cases ap : p = a
  · subst ap
    have u := (t.angular_iff ex (by grind) cp (by grind)).mp s3
    have v := (t.angular_iff ex (by grind) dp (by grind)).mp s4
    simp [u, v] at h
  by_cases bp : p = b
  · subst bp
    have u := (t.angular_iff ex (by grind) cp (by grind)).mp s1
    have v := (t.angular_iff ex (by grind) dp (by grind)).mp s2
    have f1 := t.forms (a := p) (b := a) (c := c) (by grind) (by grind) (by grind)
    have f2 := t.forms (a := p) (b := a) (c := d) (by grind) (by grind) (by grind)
    simp [f1, f2, u, v] at h
  have u1 := (t.angular_iff ex ap cp (by grind)).mp s1
  have u2 := (t.angular_iff ex ap dp (by grind)).mp s2
  have u3 := (t.angular_iff ex bp cp (by grind)).mp s3
  have u4 := (t.angular_iff ex bp dp (by grind)).mp s4
  have g1 := t.gp a b p c d (by simp; grind)
  have g2 := t.gp c d p a b (by simp; grind)
  have g3 := t.gp b a p c d (by simp; grind)
  have g4 := t.gp d c p a b (by simp; grind)
  have f1 := t.forms (a := p) (b := a) (c := b) (by grind) (by grind) (by grind)
  have f2 := t.forms (a := p) (b := a) (c := c) (by grind) (by grind) (by grind)
  have f3 := t.forms (a := p) (b := a) (c := d) (by grind) (by grind) (by grind)
  have f4 := t.forms (a := p) (b := b) (c := c) (by grind) (by grind) (by grind)
  have f5 := t.forms (a := p) (b := b) (c := d) (by grind) (by grind) (by grind)
  have f6 := t.forms (a := p) (b := c) (c := d) (by grind) (by grind) (by grind)
  have f7 := t.forms (a := a) (b := b) (c := c) (by grind) (by grind) (by grind)
  have f8 := t.forms (a := a) (b := b) (c := d) (by grind) (by grind) (by grind)
  have f9 := t.forms (a := a) (b := c) (c := d) (by grind) (by grind) (by grind)
  have f10 := t.forms (a := b) (b := c) (c := d) (by grind) (by grind) (by grind)
  clear nd s1 s2 s3 s4 zero
  unfold varied at *
  grind

theorem angular_injective [Fintype X] {p : X} (ex : t.extreme p) : Function.Injective (t.angular p) := by
  intro a b e
  by_contra ab
  have zero : t.angular p p = 0 := if_pos rfl
  have pos (y : X) (h : y ≠ p) : 0 < t.angular p y := by unfold angular; rw [if_neg h]; omega
  by_cases pa : p = a
  · subst pa; exact ((pos b (Ne.symm ab)).ne (zero.symm.trans e)).elim
  by_cases pb : p = b
  · subst pb; exact ((pos a ab).ne (zero.symm.trans e.symm)).elim
  by_cases s : t.side p a b = true
  · exact (t.angular_lt ex pa pb ab s).ne e
  · have s' : t.side p b a = true := by rw [(t.forms pa pb ab).2.2.2.1]; simpa using s
    exact (t.angular_lt ex pb pa (Ne.symm ab) s').ne e.symm

omit [DecidableEq X] in
/-- Every finite acyclic order type has a sweep order. -/
theorem exists_sweep [Fintype X] (ac : t.Acyclic) : ∃ r, Fold.Sweeps r t.cross := by
  classical
  have base (r : X → ℕ) (inj : Function.Injective r)
      (sep : ∀ a b c d, [a,b,c,d].Nodup → t.hit a b c d = true → ¬Fold.before r (a,b) (c,d)) :
      Fold.Sweeps r t.cross := by
    refine ⟨inj, fun e f h => ⟨t.law.disjoint e f h, ?_, ?_, sep _ _ _ _ h.1 h.2, ?_⟩⟩
    · have := h.1; simp at this; grind
    · have := h.1; simp at this; grind
    · have h' := (t.law.symm e f).mp h
      exact sep _ _ _ _ h'.1 h'.2
  by_cases big : 2 ≤ (Finset.univ : Finset X).card
  · obtain ⟨p, _, m, _, pm, left⟩ := t.hull_edge ac Finset.univ big
    have ex : t.extreme p := fun a b c nd => t.not_inside nd pm fun y hy ym =>
      left y (Finset.mem_univ y) (by simp at nd hy; grind) ym
    exact ⟨t.angular p, base _ (t.angular_injective ex) fun a b c d nd h s => t.angular_sep ex nd h s⟩
  · refine ⟨fun x => Fintype.equivFin X x, base _ (fun a b e => (Fintype.equivFin X).injective (Fin.ext e)) ?_⟩
    intro a b _ _ nd
    refine absurd (Finset.one_lt_card.mpr ⟨a, Finset.mem_univ a, b, Finset.mem_univ b, ?_⟩) big
    simp at nd; grind
end Turns

/-! ## Folding for order types -/

variable {X I : Type} [Fintype X] [Fintype I] (G : I → Pair X)

/-- Any acyclic order type folds to a convex drawing with at least half the
weighted crossing count. -/
theorem Turns.folding (t : Turns X) (ac : t.Acyclic) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ d : X → Pt, Lattice.Generic d ∧ (∃ q, Function.Injective q ∧ curve q d) ∧
      Fold.total G w t.cross ≤ 2 * Fold.total G w (geom d) := by
  obtain ⟨_, s⟩ := t.exists_sweep ac
  exact Fold.folding G w hw s

theorem half_abstract : opt abstractOrders G ≤ 2 * opt convex G := by
  obtain ⟨_, ⟨t, ac, _, rfl⟩, e⟩ := attained abstractOrders G
  obtain ⟨y, g, c, a⟩ := t.folding G ac (fun _ => 1) (by simp)
  rw [Fold.total_unit _ _ t.law, Fold.total_unit _ _ (geom_law y), e] at a
  have l := le_opt convex G (R := geom y) ⟨y, ⟨g, c⟩, rfl⟩
  exact (show opt abstractOrders G ≤ 2 * score G (geom y) by exact_mod_cast a).trans (Nat.mul_le_mul_left _ l)

end MRCN.Split
