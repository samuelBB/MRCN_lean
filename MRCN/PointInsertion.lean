import MRCN.ConvexCert

/-! # Adding a point to an abstract order type

Given an acyclic order type on a set with two points h and d, a new point can
be placed next to h in direction d. Every acyclic order type on a subset with
two points therefore extends to all points, so isolated vertices never affect
the pseudolinear optimum. -/
set_option autoImplicit false
namespace MRCN.Split.Insert
variable {X : Type}

/-- The rank-two relation at one pivot, for an antisymmetric f. -/
def W (f : X → X → Bool) (q a b c : X) : Prop := varied (f a b == f q c) (f b c == f q a) (f c a == f q b)

/-- Four signs describing four points in cyclic, hence impossible, position. -/
def Bad (s : X → X → X → Bool) (a b c d : X) : Prop :=
  s a b c = !s a b d ∧ s a b c = s a c d ∧ s a b c = !s b c d

/-- The order type axioms on a set. -/
structure On (S : Set X) (s : X → X → X → Bool) : Prop where
  rev : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → s b a c = !s a b c
  cyc : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → s b c a = s a b c
  gp : ∀ p ∈ S, ∀ q ∈ S, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, [p,q,a,b,c].Nodup → W (s p) q a b c
  acyc : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, [a,b,c,d].Nodup → ¬Bad s a b c d

/-- The relation does not depend on the order of its four points. -/
theorem W_perm {f : X → X → Bool} {q a b c : X}
    (qa : f a q = !f q a) (qb : f b q = !f q b) (qc : f c q = !f q c)
    (ab : f b a = !f a b) (bc : f c b = !f b c) (ca : f a c = !f c a) :
    (W f q a b c ↔ W f a q b c) ∧ (W f q a b c ↔ W f b q c a) ∧ (W f q a b c ↔ W f c q a b) ∧
    (W f q a b c ↔ W f q b c a) ∧ (W f q a b c ↔ W f q c a b) := by
  unfold W varied
  rw [qa, qb, qc, ab, bc, ca]
  generalize f q a = x1, f q b = x2, f q c = x3, f a b = x4, f b c = x5, f c a = x6
  revert x1 x2 x3 x4 x5 x6
  decide

open Classical in
/-- Signs of triples with the new point first. -/
noncomputable def core (s : X → X → X → Bool) (h d x y : X) : Bool :=
  if x = h then (if y = d then true else s d h y)
  else if y = h then (if x = d then false else !s d h x)
  else s h x y

open Classical in
/-- Place z next to h in direction d. -/
noncomputable def add (s : X → X → X → Bool) (h d z a b c : X) : Bool :=
  if a = z then core s h d b c else if b = z then core s h d c a else if c = z then core s h d a b else s a b c

section
variable {S : Set X} {s : X → X → X → Bool} (G : On S s) {h d z : X} (hh : h ∈ S) (hd : d ∈ S) (ne : h ≠ d) (hz : z ∉ S)

open Classical in
theorem core_h (y : X) : core s h d h y = if y = d then true else s d h y := by simp [core]
theorem core_other {x y : X} (x' : x ≠ h) (y' : y ≠ h) : core s h d x y = s h x y := by simp [core, x', y']

include G hh ne in
theorem core_anti {x y : X} (hx : x ∈ S) (hy : y ∈ S) (xy : x ≠ y) : core s h d y x = !core s h d x y := by
  unfold core
  by_cases x' : x = h
  · subst x'
    by_cases y' : y = d <;> simp [xy.symm, y', ne.symm]
  · by_cases y' : y = h
    · subst y'
      by_cases x'' : x = d <;> simp [xy, x'', ne.symm]
    · simp only [x', y', if_false]
      have a := G.rev h hh x hx y hy (Ne.symm x') (Ne.symm y') xy
      have b := G.cyc h hh x hx y hy (Ne.symm x') (Ne.symm y') xy
      have c := G.rev x hx y hy h hh xy x' y'
      have e := G.cyc h hh y hy x hx (Ne.symm y') (Ne.symm x') xy.symm
      rw [← e, c, b]

theorem add_old {a b c : X} (a' : a ≠ z) (b' : b ≠ z) (c' : c ≠ z) : add s h d z a b c = s a b c := by
  simp [add, a', b', c']
theorem add_first (b c : X) : add s h d z z b c = core s h d b c := by simp [add]
theorem add_second {a c : X} (a' : a ≠ z) : add s h d z a z c = core s h d c a := by simp [add, a']
theorem add_third {a b : X} (a' : a ≠ z) (b' : b ≠ z) : add s h d z a b z = core s h d a b := by simp [add, a', b']

include G hh hd ne hz

omit hd in
theorem add_alt : (∀ a ∈ insert z S, ∀ b ∈ insert z S, ∀ c ∈ insert z S, a ≠ b → a ≠ c → b ≠ c →
      add s h d z b a c = !add s h d z a b c) ∧
    (∀ a ∈ insert z S, ∀ b ∈ insert z S, ∀ c ∈ insert z S, a ≠ b → a ≠ c → b ≠ c →
      add s h d z b c a = add s h d z a b c) := by
  have out {x : X} (hx : x ∈ S) : x ≠ z := fun e => hz (e ▸ hx)
  constructor
  · rintro a (rfl | ha) b (rfl | hb) c (rfl | hc) ab ac bc
    all_goals first
      | exact absurd rfl ab
      | exact absurd rfl ac
      | exact absurd rfl bc
      | skip
    · rw [add_second (out hb), add_first]; exact core_anti G hh ne hb hc bc
    · rw [add_first, add_second (out ha), core_anti G hh ne ha hc ac, Bool.not_not]
    · rw [add_third (out hb) (out ha), add_third (out ha) (out hb)]; exact core_anti G hh ne ha hb ab
    · rw [add_old (out hb) (out ha) (out hc), add_old (out ha) (out hb) (out hc)]
      exact G.rev a ha b hb c hc ab ac bc
  · rintro a (rfl | ha) b (rfl | hb) c (rfl | hc) ab ac bc
    all_goals first
      | exact absurd rfl ab
      | exact absurd rfl ac
      | exact absurd rfl bc
      | skip
    · rw [add_third (out hb) (out hc), add_first]
    · rw [add_first, add_second (out ha)]
    · rw [add_second (out hb), add_third (out ha) (out hb)]
    · rw [add_old (out hb) (out hc) (out ha), add_old (out ha) (out hb) (out hc)]
      exact G.cyc a ha b hb c hc ab ac bc

theorem add_gp : ∀ p ∈ insert z S, ∀ q ∈ insert z S, ∀ a ∈ insert z S, ∀ b ∈ insert z S, ∀ c ∈ insert z S,
    [p,q,a,b,c].Nodup → W (add s h d z p) q a b c := by
  obtain ⟨rev, cyc⟩ := add_alt G hh ne hz
  have out {x : X} (hx : x ∈ S) : x ≠ z := fun e => hz (e ▸ hx)
  have swap {p x y : X} (hp : p ∈ insert z S) (hx : x ∈ insert z S) (hy : y ∈ insert z S) (px : p ≠ x) (py : p ≠ y)
      (xy : x ≠ y) : add s h d z p y x = !add s h d z p x y := by
    rw [cyc x hx p hp y hy px.symm xy py, rev p hp x hx y hy px py xy]
  -- the order of the last four points does not matter
  have perm {p q a b c : X} (hp : p ∈ insert z S) (hq : q ∈ insert z S) (ha : a ∈ insert z S) (hb : b ∈ insert z S)
      (hc : c ∈ insert z S) (nd : [p,q,a,b,c].Nodup) :=
    have n : (p ≠ q ∧ p ≠ a ∧ p ≠ b ∧ p ≠ c) ∧ (q ≠ a ∧ q ≠ b ∧ q ≠ c) ∧ (a ≠ b ∧ a ≠ c) ∧ b ≠ c := by
      simpa [and_assoc] using nd
    W_perm (f := add s h d z p) (swap hp hq ha n.1.1 n.1.2.1 n.2.1.1) (swap hp hq hb n.1.1 n.1.2.2.1 n.2.1.2.1)
      (swap hp hq hc n.1.1 n.1.2.2.2 n.2.1.2.2) (swap hp ha hb n.1.2.1 n.1.2.2.1 n.2.2.1.1)
      (swap hp hb hc n.1.2.2.1 n.1.2.2.2 n.2.2.2) (swap hp hc ha n.1.2.2.2 n.1.2.1 n.2.2.1.2.symm)
  have front (x p : X) (hp : p ∈ insert z S) (hx : x ∈ insert z S)
      (H : ∀ a ∈ insert z S, ∀ b ∈ insert z S, ∀ c ∈ insert z S, [p,x,a,b,c].Nodup → W (add s h d z p) x a b c) :
      ∀ q ∈ insert z S, ∀ a ∈ insert z S, ∀ b ∈ insert z S, ∀ c ∈ insert z S, [p,q,a,b,c].Nodup →
        (x = q ∨ x = a ∨ x = b ∨ x = c) → W (add s h d z p) q a b c := by
    intro q hq a ha b hb c hc nd
    have w := perm hp hq ha hb hc nd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
      and_true] at nd H
    rintro (rfl | rfl | rfl | rfl)
    · exact H a ha b hb c hc (by tauto)
    · exact w.1.mpr (H q hq b hb c hc (by simp only [eq_comm] at nd ⊢; tauto))
    · exact w.2.1.mpr (H q hq c hc a ha (by simp only [eq_comm] at nd ⊢; tauto))
    · exact w.2.2.1.mpr (H q hq a ha b hb (by simp only [eq_comm] at nd ⊢; tauto))
  have anti {p x y : X} (hp : p ∈ S) (hx : x ∈ S) (hy : y ∈ S) (px : p ≠ x) (py : p ≠ y) (xy : x ≠ y) :
      s p y x = !s p x y := by
    rw [G.cyc x hx p hp y hy px.symm xy py, G.rev p hp x hx y hy px py xy]
  have mem {x : X} (hx : x ∈ insert z S) (n : x ≠ z) : x ∈ S := hx.resolve_left n
  have lift {x : X} (hx : x ∈ S) : x ∈ insert z S := Or.inr hx
  intro p hp q hq a ha b hb c hc nd
  have n := nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
    and_true] at n
  obtain ⟨⟨pq, pa, pb, pc⟩, ⟨qa, qb, qc⟩, ⟨ab, ac⟩, bc⟩ := n
  by_cases pz : p = z
  · subst pz
    by_cases m : h = q ∨ h = a ∨ h = b ∨ h = c
    · refine front h p (Or.inl rfl) (lift hh) ?_ q hq a ha b hb c hc nd m
      clear nd pq pa pb pc qa qb qc ab ac bc m hq ha hb hc
      intro a ha b hb c hc nd
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
        and_true] at nd
      obtain ⟨⟨ph, pa, pb, pc⟩, ⟨qa, qb, qc⟩, ⟨ab, ac⟩, bc⟩ := nd
      have ha := mem ha (Ne.symm pa)
      have hb := mem hb (Ne.symm pb)
      have hc := mem hc (Ne.symm pc)
      unfold W varied
      simp only [add_first, core_h, core_other (Ne.symm qa) (Ne.symm qb), core_other (Ne.symm qb) (Ne.symm qc),
        core_other (Ne.symm qc) (Ne.symm qa)]
      by_cases da : a = d
      · subst da
        rw [if_pos rfl, if_neg (Ne.symm ab), if_neg (Ne.symm ac), G.rev h hh a ha c hc qa qc ac,
          G.rev h hh a ha b hb qa qb ab, anti hh ha hc qa qc ac]
        generalize s h a b = u, s h a c = v, s h b c = w
        revert u v w; decide
      by_cases db : b = d
      · subst db
        rw [if_pos rfl, if_neg da, if_neg (Ne.symm bc), G.rev h hh b hb c hc qb qc bc,
          G.rev h hh b hb a ha qb qa (Ne.symm ab), anti hh hb ha qb qa (Ne.symm ab)]
        generalize s h b a = u, s h b c = v, s h c a = w
        revert u v w; decide
      by_cases dc : c = d
      · subst dc
        rw [if_pos rfl, if_neg da, if_neg db, G.rev h hh c hc a ha qc qa (Ne.symm ac),
          G.rev h hh c hc b hb qc qb (Ne.symm bc), anti hh hc hb qc qb (Ne.symm bc)]
        generalize s h c a = u, s h c b = v, s h a b = w
        revert u v w; decide
      have g := G.gp h hh d hd a ha b hb c hc (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
          List.nodup_nil, and_true]
        exact ⟨⟨ne, qa, qb, qc⟩, ⟨Ne.symm da, Ne.symm db, Ne.symm dc⟩, ⟨ab, ac⟩, bc⟩)
      unfold W varied at g
      rw [if_neg da, if_neg db, if_neg dc, G.rev h hh d hd a ha ne qa (Ne.symm da),
        G.rev h hh d hd b hb ne qb (Ne.symm db), G.rev h hh d hd c hc ne qc (Ne.symm dc)]
      revert g
      generalize s h a b = u1, s h b c = u2, s h c a = u3, s h d a = u4, s h d b = u5, s h d c = u6
      revert u1 u2 u3 u4 u5 u6; decide
    · simp only [not_or] at m
      have hq := mem hq (Ne.symm pq)
      have ha := mem ha (Ne.symm pa)
      have hb := mem hb (Ne.symm pb)
      have hc := mem hc (Ne.symm pc)
      unfold W
      simp only [add_first, core_other (Ne.symm m.1) (Ne.symm m.2.1), core_other (Ne.symm m.1) (Ne.symm m.2.2.1),
        core_other (Ne.symm m.1) (Ne.symm m.2.2.2), core_other (Ne.symm m.2.1) (Ne.symm m.2.2.1),
        core_other (Ne.symm m.2.2.1) (Ne.symm m.2.2.2), core_other (Ne.symm m.2.2.2) (Ne.symm m.2.1)]
      exact G.gp h hh q hq a ha b hb c hc (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
          List.nodup_nil, and_true]
        exact ⟨m, ⟨qa, qb, qc⟩, ⟨ab, ac⟩, bc⟩)
  have hp := mem hp pz
  by_cases m : z = q ∨ z = a ∨ z = b ∨ z = c
  · refine front z p (lift hp) (Or.inl rfl) ?_ q hq a ha b hb c hc nd m
    clear nd pq pa pb pc qa qb qc ab ac bc m hq ha hb hc
    intro a ha b hb c hc nd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
      and_true] at nd
    obtain ⟨⟨-, pa, pb, pc⟩, ⟨qa, qb, qc⟩, ⟨ab, ac⟩, bc⟩ := nd
    have ha := mem ha (Ne.symm qa)
    have hb := mem hb (Ne.symm qb)
    have hc := mem hc (Ne.symm qc)
    unfold W varied
    rw [add_second pz, add_second pz, add_second pz, add_old pz (Ne.symm qa) (Ne.symm qb),
      add_old pz (Ne.symm qb) (Ne.symm qc), add_old pz (Ne.symm qc) (Ne.symm qa)]
    by_cases ph : p = h
    · subst ph
      rw [core_anti G hh ne hh ha pa, core_anti G hh ne hh hb pb, core_anti G hh ne hh hc pc]
      simp only [core_h]
      by_cases da : a = d
      · subst da
        rw [if_pos rfl, if_neg (Ne.symm ab), if_neg (Ne.symm ac), G.rev p hh a ha c hc pa pc ac,
          G.rev p hh a ha b hb pa pb ab, anti hh ha hc pa pc ac]
        generalize s p a b = u, s p a c = v, s p b c = w
        revert u v w; decide
      by_cases db : b = d
      · subst db
        rw [if_pos rfl, if_neg da, if_neg (Ne.symm bc), G.rev p hh b hb c hc pb pc bc,
          G.rev p hh b hb a ha pb pa (Ne.symm ab), anti hh hb ha pb pa (Ne.symm ab)]
        generalize s p b a = u, s p b c = v, s p c a = w
        revert u v w; decide
      by_cases dc : c = d
      · subst dc
        rw [if_pos rfl, if_neg da, if_neg db, G.rev p hh c hc a ha pc pa (Ne.symm ac),
          G.rev p hh c hc b hb pc pb (Ne.symm bc), anti hh hc hb pc pb (Ne.symm bc)]
        generalize s p c a = u, s p c b = v, s p a b = w
        revert u v w; decide
      have g := G.gp p hh d hd a ha b hb c hc (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
          List.nodup_nil, and_true]
        exact ⟨⟨ne, pa, pb, pc⟩, ⟨Ne.symm da, Ne.symm db, Ne.symm dc⟩, ⟨ab, ac⟩, bc⟩)
      unfold W varied at g
      rw [if_neg da, if_neg db, if_neg dc, G.rev p hh d hd a ha ne pa (Ne.symm da),
        G.rev p hh d hd b hb ne pb (Ne.symm db), G.rev p hh d hd c hc ne pc (Ne.symm dc)]
      revert g
      generalize s p a b = u1, s p b c = u2, s p c a = u3, s p d a = u4, s p d b = u5, s p d c = u6
      revert u1 u2 u3 u4 u5 u6; decide
    · have turn {x : X} (hx : x ∈ S) (xp : x ≠ p) (xh : x ≠ h) : core s h d x p = s p h x := by
        rw [core_other xh ph]
        exact G.cyc p hp h hh x hx ph (Ne.symm xp) (Ne.symm xh)
      by_cases ea : a = h
      · subst ea
        rw [turn hb (Ne.symm pb) (Ne.symm ab), turn hc (Ne.symm pc) (Ne.symm ac), anti hp ha hc pa pc ac]
        generalize s p a b = u, s p a c = v, s p b c = w, core s a d a p = x
        revert u v w x; decide
      by_cases eb : b = h
      · subst eb
        rw [turn ha (Ne.symm pa) ea, turn hc (Ne.symm pc) (Ne.symm bc), anti hp hb ha pb pa (Ne.symm ab)]
        generalize s p b a = u, s p b c = v, s p c a = w, core s b d b p = x
        revert u v w x; decide
      by_cases ec : c = h
      · subst ec
        rw [turn ha (Ne.symm pa) ea, turn hb (Ne.symm pb) eb, anti hp hc hb pc pb (Ne.symm bc)]
        generalize s p c a = u, s p c b = v, s p a b = w, core s c d c p = x
        revert u v w x; decide
      rw [turn ha (Ne.symm pa) ea, turn hb (Ne.symm pb) eb, turn hc (Ne.symm pc) ec]
      exact G.gp p hp h hh a ha b hb c hc (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
          List.nodup_nil, and_true]
        exact ⟨⟨ph, pa, pb, pc⟩, ⟨Ne.symm ea, Ne.symm eb, Ne.symm ec⟩, ⟨ab, ac⟩, bc⟩)
  · simp only [not_or] at m
    unfold W
    simp only [add_old pz (Ne.symm m.1) (Ne.symm m.2.1), add_old pz (Ne.symm m.1) (Ne.symm m.2.2.1),
      add_old pz (Ne.symm m.1) (Ne.symm m.2.2.2), add_old pz (Ne.symm m.2.1) (Ne.symm m.2.2.1),
      add_old pz (Ne.symm m.2.2.1) (Ne.symm m.2.2.2), add_old pz (Ne.symm m.2.2.2) (Ne.symm m.2.1)]
    exact G.gp p hp q (mem hq (Ne.symm m.1)) a (mem ha (Ne.symm m.2.1)) b (mem hb (Ne.symm m.2.2.1)) c
      (mem hc (Ne.symm m.2.2.2)) nd

omit G hh hd ne hz in
/-- Four signs in the forbidden position stay so under reordering. -/
theorem bad_perm {T : Set X} {f : X → X → X → Bool}
    (rev : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a ≠ b → a ≠ c → b ≠ c → f b a c = !f a b c)
    (cyc : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a ≠ b → a ≠ c → b ≠ c → f b c a = f a b c)
    {a b c d : X} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T) (nd : [a,b,c,d].Nodup) :
    (Bad f a b c d → Bad f b a c d) ∧ (Bad f a b c d → Bad f c a b d) ∧ (Bad f a b c d → Bad f d a b c) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
    and_true] at nd
  obtain ⟨⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := nd
  unfold Bad
  rw [rev a ha b hb c hc ab ac bc, rev a ha b hb d hd ab ad bd,
    cyc c hc a ha b hb (Ne.symm ac) (Ne.symm bc) ab |>.symm, rev a ha c hc d hd ac ad cd,
    rev b hb c hc d hd bc bd cd,
    cyc d hd a ha b hb (Ne.symm ad) (Ne.symm bd) ab |>.symm, cyc d hd a ha c hc (Ne.symm ad) (Ne.symm cd) ac |>.symm,
    cyc d hd b hb c hc (Ne.symm bd) (Ne.symm cd) bc |>.symm]
  generalize f a b c = u1, f a b d = u2, f a c d = u3, f b c d = u4
  revert u1 u2 u3 u4; decide

omit hd in
theorem add_acyclic : ∀ a ∈ insert z S, ∀ b ∈ insert z S, ∀ c ∈ insert z S, ∀ e ∈ insert z S,
    [a,b,c,e].Nodup → ¬Bad (add s h d z) a b c e := by
  obtain ⟨rev, cyc⟩ := add_alt G hh ne hz
  have mem {x : X} (hx : x ∈ insert z S) (n : x ≠ z) : x ∈ S := hx.resolve_left n
  -- with the new point first
  have first : ∀ a ∈ insert z S, ∀ b ∈ insert z S, ∀ c ∈ insert z S, [z,a,b,c].Nodup → ¬Bad (add s h d z) z a b c := by
    have lift {x : X} (hx : x ∈ S) : x ∈ insert z S := Or.inr hx
    -- the old point h second
    have second : ∀ a ∈ insert z S, ∀ b ∈ insert z S, [z,h,a,b].Nodup → ¬Bad (add s h d z) z h a b := by
      intro a ha b hb nd bad
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
        List.nodup_nil, and_true] at nd
      obtain ⟨⟨zh, za, zb⟩, ⟨h_a, h_b⟩, ab⟩ := nd
      unfold Bad at bad
      rw [add_first, add_first, add_first, add_old (Ne.symm zh) (Ne.symm za) (Ne.symm zb),
        core_other (Ne.symm h_a) (Ne.symm h_b)] at bad
      obtain ⟨-, x, y⟩ := bad
      rw [x] at y
      simp at y
    intro a ha b hb c hc nd bad
    have nd' := nd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true] at nd'
    obtain ⟨⟨za, zb, zc⟩, ⟨ab, ac⟩, bc⟩ := nd'
    have zi : z ∈ insert z S := Or.inl rfl
    have nd3 {x y w : X} (a1 : z ≠ x) (a2 : z ≠ y) (a3 : z ≠ w) (a4 : x ≠ y) (a5 : x ≠ w) (a6 : y ≠ w) :
        [z,x,y,w].Nodup ∧ [x,z,y,w].Nodup := by
      constructor <;> simp [a1, a2, a3, a4, a5, a6, a1.symm]
    by_cases ea : a = h
    · subst ea; exact second b hb c hc nd bad
    by_cases eb : b = h
    · subst eb
      have t := (bad_perm rev cyc zi ha hb hc nd).2.1 bad
      have n2 : [b,z,a,c].Nodup := by simp [Ne.symm zb, Ne.symm ab, bc, za, zc, ac]
      exact second a ha c hc (nd3 zb za zc (Ne.symm ab) bc ac).1 ((bad_perm rev cyc hb zi ha hc n2).1 t)
    by_cases ec : c = h
    · subst ec
      have t := (bad_perm rev cyc zi ha hb hc nd).2.2 bad
      have n2 : [c,z,a,b].Nodup := by simp [Ne.symm zc, Ne.symm ac, Ne.symm bc, za, zb, ab]
      exact second a ha b hb (nd3 zc za zb (Ne.symm ac) (Ne.symm bc) ab).1 ((bad_perm rev cyc hc zi ha hb n2).1 t)
    have ha := mem ha (Ne.symm za)
    have hb := mem hb (Ne.symm zb)
    have hc := mem hc (Ne.symm zc)
    unfold Bad at bad
    rw [add_first, add_first, add_first, add_old (Ne.symm za) (Ne.symm zb) (Ne.symm zc), core_other ea eb,
      core_other ea ec, core_other eb ec] at bad
    exact G.acyc h hh a ha b hb c hc (by simp [Ne.symm ea, Ne.symm eb, Ne.symm ec, ab, ac, bc]) bad
  intro a ha b hb c hc e he nd bad
  have nd' := nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at nd'
  obtain ⟨⟨ab, ac, ae⟩, ⟨bc, be⟩, ce⟩ := nd'
  by_cases za : a = z
  · subst za; exact first b hb c hc e he nd bad
  by_cases zb : b = z
  · subst zb
    exact first a ha c hc e he (by simp [Ne.symm ab, bc, be, ac, ae, ce]) ((bad_perm rev cyc ha hb hc he nd).1 bad)
  by_cases zc : c = z
  · subst zc
    exact first a ha b hb e he (by simp [Ne.symm ac, Ne.symm bc, ce, ab, ae, be]) ((bad_perm rev cyc ha hb hc he nd).2.1 bad)
  by_cases ze : e = z
  · subst ze
    exact first a ha b hb c hc (by simp [Ne.symm ae, Ne.symm be, Ne.symm ce, ab, ac, bc]) ((bad_perm rev cyc ha hb hc he nd).2.2 bad)
  unfold Bad at bad
  rw [add_old za zb zc, add_old za zb ze, add_old za zc ze, add_old zb zc ze] at bad
  exact G.acyc a (mem ha za) b (mem hb zb) c (mem hc zc) e (mem he ze) nd bad

/-- One more point. -/
theorem insert_point : On (insert z S) (add s h d z) :=
  ⟨(add_alt G hh ne hz).1, (add_alt G hh ne hz).2, add_gp G hh hd ne hz, add_acyclic G hh ne hz⟩
end

/-- An order type on a set with two points extends to any finite superset. -/
theorem extend {S : Set X} {s : X → X → X → Bool} (G : On S s) {h d : X} (hh : h ∈ S) (hd : d ∈ S) (ne : h ≠ d)
    (T : Finset X) : ∃ s', On (S ∪ T) s' ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, s' a b c = s a b c := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨s, by simpa using G, fun _ _ _ _ _ _ => rfl⟩
  | insert z T _ ih =>
    obtain ⟨s', G', e⟩ := ih
    by_cases hz : z ∈ S ∪ (T : Set X)
    · refine ⟨s', ?_, e⟩
      rwa [Finset.coe_insert, Set.union_insert, Set.insert_eq_of_mem hz]
    · refine ⟨add s' h d z, ?_, fun a ha b hb c hc => ?_⟩
      · rw [Finset.coe_insert, Set.union_insert]
        exact insert_point G' (Or.inl hh) (Or.inl hd) ne hz
      · have out {x : X} (hx : x ∈ S) : x ≠ z := fun q => hz (Or.inl (q ▸ hx))
        rw [add_old (out ha) (out hb) (out hc), e a ha b hb c hc]

theorem to_turns [Fintype X] {s : X → X → X → Bool} (G : On (Set.univ) s) :
    ∃ t : Turns X, t.Acyclic ∧ t.side = s := by
  have three {a b c : X} (nd : [a,b,c].Nodup) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by simpa [and_assoc] using nd
  refine ⟨⟨s, fun a b c nd => ?_, fun a b c nd => ?_, fun p q a b c nd => ?_⟩, fun a b c d nd => ?_, rfl⟩
  · exact G.rev a trivial b trivial c trivial (three nd).1 (three nd).2.1 (three nd).2.2
  · exact G.cyc a trivial b trivial c trivial (three nd).1 (three nd).2.1 (three nd).2.2
  · have g := G.gp p trivial q trivial a trivial b trivial c trivial nd
    have n : (p ≠ q ∧ p ≠ a ∧ p ≠ b ∧ p ≠ c) ∧ (q ≠ a ∧ q ≠ b ∧ q ≠ c) ∧ (a ≠ b ∧ a ≠ c) ∧ b ≠ c := by
      simpa [and_assoc] using nd
    rw [G.cyc p trivial a trivial b trivial n.1.2.1 n.1.2.2.1 n.2.2.1.1,
      G.cyc p trivial b trivial c trivial n.1.2.2.1 n.1.2.2.2 n.2.2.2,
      G.cyc p trivial c trivial a trivial n.1.2.2.2 n.1.2.1 n.2.2.1.2.symm]
    exact g
  · exact G.acyc a trivial b trivial c trivial d trivial nd
end MRCN.Split.Insert
