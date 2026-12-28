import MRCN.PseudolinearCert

/-! # The pseudolinear certificate checker is correct on every bit string -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Split.Cert
open Finset Costed Charge Charge.Bound DenseOut StarOut Insert

section
variable {Y : Type} {L : ℕ} {E : ℕ → ℕ} {t : ℕ → ℕ → ℕ → Bool} {v : ℕ → Y}

/-- Signs of an acyclic order type pass every test. -/
theorem signs_pass (σ : Turns Y) (ac : σ.Acyclic) (hE : ∀ x < L, ∀ y < L, E x = E y ↔ v x = v y)
    (ht : ∀ x < L, ∀ y < L, ∀ z < L, t x y z = σ.side (v x) (v y) (v z)) :
    ∀ p < L, ∀ q < L, ∀ a < L, ∀ b < L, ∀ c < L, testAll E t p q a b c = true := by
  classical
  intro p hp q hq a ha b hb c hc
  have s {x y : ℕ} (hx : x < L) (hy : y < L) : same E x y = decide (v x = v y) := by
    simp only [same, hE x hx y hy]
  unfold testAll testOne testThree testFour testFive
  simp only [s hp hq, s hp ha, s hp hb, s hp hc, s hq ha, s hq hb, s hq hc, s ha hb, s ha hc, s hb hc,
    ht p hp a ha b hb, ht q hq a ha b hb, ht a ha p hp b hb, ht a ha q hq b hb, ht a ha b hb p hp, ht a ha b hb q hq,
    ht q hq p hp a ha, ht p hp q hq a ha, ht q hq a ha p hp, ht p hp q hq b hb, ht p hp q hq c hc, ht p hp b hb c hc,
    ht p hp c hc a ha]
  generalize v p = P, v q = Q, v a = A, v b = B, v c = C
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h : P = Q
    · subst h; exact .inr ⟨rfl, rfl, rfl⟩
    · exact .inl h
  · by_cases h : P = Q ∨ P = A ∨ Q = A
    · exact .inl h
    · simp only [not_or] at h
      have nd : [P,Q,A].Nodup := by simp [h]
      exact .inr ⟨σ.rev _ _ _ nd, σ.cyc _ _ _ nd⟩
  · by_cases h : P = Q ∨ P = A ∨ P = B ∨ Q = A ∨ Q = B ∨ A = B
    · exact .inl h
    · simp only [not_or] at h
      have nd : [P,Q,A,B].Nodup := by simp [h]
      refine .inr ?_
      have f := ac P Q A B nd
      rw [Bool.eq_false_iff]
      intro bad
      simp only [Bool.and_eq_true, beq_iff_eq] at bad
      exact f bad
  · by_cases h : P = Q ∨ P = A ∨ P = B ∨ P = C ∨ Q = A ∨ Q = B ∨ Q = C ∨ A = B ∨ A = C ∨ B = C
    · exact .inl h
    · simp only [not_or] at h
      have nd : [P,Q,A,B,C].Nodup := by simp [h]
      refine .inr ?_
      have g := σ.gp P Q A B C nd
      have n1 : [P,A,B].Nodup := by simp [h]
      have n2 : [P,B,C].Nodup := by simp [h]
      have n3 : [P,C,A].Nodup := by simp [h, Ne.symm h.2.2.2.2.2.2.2.2.1]
      rw [σ.cyc P A B n1, σ.cyc P B C n2, σ.cyc P C A n3] at g
      revert g
      unfold varied
      generalize (σ.side P A B == σ.side P Q C) = x, (σ.side P B C == σ.side P Q A) = y,
        (σ.side P C A == σ.side P Q B) = z
      revert x y z; decide

/-- A table that passes every test is an order type on the used points. -/
theorem pass_signs [Nonempty Y] (hE : ∀ x < L, ∀ y < L, E x = E y ↔ v x = v y)
    (ok : ∀ p < L, ∀ q < L, ∀ a < L, ∀ b < L, ∀ c < L, testAll E t p q a b c = true) :
    ∃ s : Y → Y → Y → Bool, On {y | ∃ x < L, v x = y} s ∧
      ∀ x < L, ∀ y < L, ∀ z < L, t x y z = s (v x) (v y) (v z) := by
  classical
  have one : ∀ p < L, ∀ q < L, ∀ a < L, ∀ b < L, v p = v q →
      t p a b = t q a b ∧ t a p b = t a q b ∧ t a b p = t a b q := by
    intro p hp q hq a ha b hb e
    have k := ok p hp q hq a ha b hb a ha
    unfold testAll testOne at k
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq, same] at k
    exact k.1.resolve_left (not_not.mpr ((hE p hp q hq).mpr e))
  let r (y : Y) : ℕ := if h : ∃ x < L, v x = y then h.choose else 0
  have rs {y : Y} (h : ∃ x < L, v x = y) : r y < L ∧ v (r y) = y := by
    simp only [r, dif_pos h]; exact h.choose_spec
  let s (a b c : Y) : Bool := t (r a) (r b) (r c)
  have val : ∀ x < L, ∀ y < L, ∀ z < L, t x y z = s (v x) (v y) (v z) := by
    intro x hx y hy z hz
    obtain ⟨x1, x2⟩ := rs ⟨x, hx, rfl⟩
    obtain ⟨y1, y2⟩ := rs ⟨y, hy, rfl⟩
    obtain ⟨z1, z2⟩ := rs ⟨z, hz, rfl⟩
    exact ((one x hx _ x1 y hy z hz x2.symm).1.trans (one y hy _ y1 _ x1 z hz y2.symm).2.1).trans
      (one z hz _ z1 _ x1 _ y1 z2.symm).2.2
  refine ⟨s, ⟨?_, ?_, ?_, ?_⟩, val⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _ ⟨a, ha, rfl⟩ pq pa qa
    have k := ok p hp q hq a ha a ha a ha
    unfold testAll testThree at k
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, same, hE p hp q hq, hE p hp a ha,
      hE q hq a ha, pq, pa, qa, false_or] at k
    rw [← val q hq p hp a ha, ← val p hp q hq a ha]; exact k.2.1.1
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _ ⟨a, ha, rfl⟩ pq pa qa
    have k := ok p hp q hq a ha a ha a ha
    unfold testAll testThree at k
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, same, hE p hp q hq, hE p hp a ha,
      hE q hq a ha, pq, pa, qa, false_or] at k
    rw [← val q hq a ha p hp, ← val p hp q hq a ha]; exact k.2.1.2
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ nd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
      and_true] at nd
    obtain ⟨⟨pq, pa, pb, pc⟩, ⟨qa, qb, qc⟩, ⟨ab, ac⟩, bc⟩ := nd
    have k := ok p hp q hq a ha b hb c hc
    unfold testAll testFive at k
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, same, hE p hp q hq, hE p hp a ha,
      hE p hp b hb, hE p hp c hc, hE q hq a ha, hE q hq b hb, hE q hq c hc, hE a ha b hb, hE a ha c hc, hE b hb c hc,
      pq, pa, pb, pc, qa, qb, qc, ab, ac, bc, false_or] at k
    have g := k.2.2.2
    unfold W
    rw [← val p hp a ha b hb, ← val p hp q hq c hc, ← val p hp b hb c hc, ← val p hp q hq a ha, ← val p hp c hc a ha,
      ← val p hp q hq b hb]
    revert g
    unfold varied
    generalize (t p a b == t p q c) = x, (t p b c == t p q a) = y, (t p c a == t p q b) = z
    revert x y z; decide
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ nd bad
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
      and_true] at nd
    obtain ⟨⟨pq, pa, pb⟩, ⟨qa, qb⟩, ab⟩ := nd
    have k := ok p hp q hq a ha b hb a ha
    unfold testAll testFour at k
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, same, hE p hp q hq, hE p hp a ha,
      hE p hp b hb, hE q hq a ha, hE q hq b hb, hE a ha b hb, pq, pa, pb, qa, qb, ab, false_or] at k
    have g := k.2.2.1
    unfold Bad at bad
    rw [← val p hp q hq a ha, ← val p hp q hq b hb, ← val p hp a ha b hb, ← val q hq a ha b hb] at bad
    simp [← bad.1, ← bad.2.1, ← bad.2.2] at g

/-- A crossing test on ends is the crossing of the vertex pairs. -/
theorem hit_cross (σ : Turns Y) (hE : ∀ x < L, ∀ y < L, E x = E y ↔ v x = v y)
    (ht : ∀ x < L, ∀ y < L, ∀ z < L, t x y z = σ.side (v x) (v y) (v z)) {a b c d : ℕ}
    (ha : a < L) (hb : b < L) (hc : c < L) (hd : d < L) :
    hitEnds E t a b c d = true ↔ σ.cross (v a, v b) (v c, v d) := by
  unfold hitEnds Turns.cross Turns.hit discord
  rw [ht c hc d hd a ha, ht c hc d hd b hb, ht a ha b hb c hc, ht a ha b hb d hd]
  simp only [same, hE a ha b hb, hE a ha c hc, hE a ha d hd, hE b hb c hc, hE b hb d hd, hE c hc d hd,
    Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
  tauto
end

/-! ## Graph inputs -/

section
variable {N c : ℕ} {es : List (ℕ × ℕ)} (g : Plain N es)

/-- The vertex at an end. -/
def vert (pos : 0 < N) (es : List (ℕ × ℕ)) (i : ℕ) : Fin N :=
  if h : endAt es i < N then ⟨_, h⟩ else ⟨0, pos⟩

include g in
theorem end_lt {i : ℕ} (hi : i < 2*es.length) : endAt es i < N := by
  have hk : i/2 < es.length := by omega
  have p := end_pair es (i/2) hk
  have l := g.1 _ (List.getElem_mem hk)
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · rw [show i = 2*(i/2) by omega, p.1]; exact l.1
  · rw [show i = 2*(i/2)+1 by omega, p.2]; exact l.2

include g in
theorem vert_val (pos : 0 < N) {i : ℕ} (hi : i < 2*es.length) : (vert pos es i).val = endAt es i := by
  simp only [vert, dif_pos (end_lt g hi)]

include g in
theorem vert_iff (pos : 0 < N) (w : List Bool) : ∀ x < 2*es.length, ∀ y < 2*es.length,
    ends ((N, c, es), w) x = ends ((N, c, es), w) y ↔ vert pos es x = vert pos es y := by
  intro x hx y hy
  rw [← Fin.val_inj, vert_val g pos hx, vert_val g pos hy]
  unfold ends; rfl

theorem hits_score (pos : 0 < N) (w : List Bool) (σ : Turns (Fin N))
    (ht : ∀ x < 2*es.length, ∀ y < 2*es.length, ∀ z < 2*es.length, table3 ((N, c, es), w) x y z =
      σ.side (vert pos es x) (vert pos es y) (vert pos es z)) :
    hits ((N, c, es), w) = 2 * score (table N es g.1) σ.cross := by
  have law := σ.law
  rw [score, twice _ (fun i j => law.symm _ _) (fun i h => (law.disjoint _ _ h).1 rfl), tally]
  unfold hits
  have edge (i : Fin es.length) : table N es g.1 i = (vert pos es (2*i.val), vert pos es (2*i.val+1)) := by
    have e := end_pair es i.val i.isLt
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · rw [vert_val g pos (by omega), e.1]; rfl
    · rw [vert_val g pos (by omega), e.2]; rfl
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range es.length, (hitEnds (ends ((N, c, es), w))
    (table3 ((N, c, es), w)) (2*i) (2*i+1) (2*j) (2*j+1)).toNat) es.length]
  refine sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j => (hitEnds (ends ((N, c, es), w))
    (table3 ((N, c, es), w)) (2*i.val) (2*i.val+1) (2*j) (2*j+1)).toNat) es.length]
  refine sum_congr rfl fun j _ => ?_
  rw [edge i, edge j]
  have h := hit_cross σ (vert_iff (c := c) g pos w) ht (a := 2*i.val) (b := 2*i.val+1) (c := 2*j.val) (d := 2*j.val+1)
    (by omega) (by omega) (by omega) (by omega)
  unfold tick
  by_cases x : σ.cross (vert pos es (2*i.val), vert pos es (2*i.val+1)) (vert pos es (2*j.val), vert pos es (2*j.val+1))
  · rw [if_pos x, h.mpr x]; rfl
  · rw [if_neg x, Bool.eq_false_iff.mpr fun a => x (h.mp a)]; rfl

theorem order_sound (w : List Bool) (ok : orderAll ((N, c, es), w) = true) (le : 2*c ≤ hits ((N, c, es), w)) :
    c ≤ opt abstractOrders (table N es g.1) := by
  classical
  by_cases em : es.length = 0
  · have z : hits ((N, c, es), w) = 0 := by simp [hits, em]
    rw [z] at le; omega
  have l0 := end_lt g (i := 0) (by omega)
  have pos : 0 < N := (Nat.zero_le _).trans_lt l0
  haveI : Nonempty (Fin N) := ⟨⟨0, pos⟩⟩
  obtain ⟨s, G, val⟩ := pass_signs (vert_iff (c := c) g pos w) ((orderAll_iff _).mp ok)
  have ne : vert pos es 0 ≠ vert pos es 1 := by
    intro e
    have e := congrArg Fin.val e
    rw [vert_val g pos (by omega), vert_val g pos (by omega)] at e
    have p := end_pair es 0 (by omega)
    exact g.2.1 _ (List.getElem_mem (show 0 < es.length by omega)) (p.1.symm.trans (e.trans p.2))
  obtain ⟨s', G', ext⟩ := Insert.extend G ⟨0, by omega, rfl⟩ ⟨1, by omega, rfl⟩ ne Finset.univ
  rw [Finset.coe_univ, Set.union_univ] at G'
  obtain ⟨σ, ac, hs⟩ := to_turns G'
  have score := hits_score (c := c) g pos w σ (by
    intro x hx y hy z hz
    rw [hs, ext _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩]
    exact val x hx y hy z hz)
  rw [score] at le
  exact (Nat.le_of_mul_le_mul_left le (by decide)).trans (le_opt abstractOrders _ ⟨σ, ac, trivial, rfl⟩)

/-- All values of a ternary table. -/
def tableBits (L : ℕ) (f : ℕ → ℕ → ℕ → Bool) : List Bool :=
  (List.range (L*L*L)).map fun x => f (x / L / L) (x / L % L) (x % L)

theorem tableBits_get {L : ℕ} (f : ℕ → ℕ → ℕ → Bool) {i j k : ℕ} (hi : i < L) (hj : j < L) (hk : k < L) :
    (tableBits L f).getD ((i*L+j)*L+k) false = f i j k := by
  have cell {x y : ℕ} (hy : y < L) : (x*L+y) / L = x ∧ (x*L+y) % L = y := by
    constructor
    · rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hy, Nat.add_zero]
    · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
  have bound {x y M : ℕ} (hx : x < M) (hy : y < L) : x*L+y < M*L :=
    calc _ < x*L + L := by omega
      _ = (x+1)*L := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hx
  have lt := bound (bound hi hj) hk
  simp [tableBits, List.getD_eq_getElem?_getD, lt, cell hk, cell hj]

theorem order_complete (le : c ≤ opt abstractOrders (table N es g.1)) :
    ∃ w : List Bool, w.length ≤ (2*es.length)*(2*es.length)*(2*es.length) ∧ orderAll ((N, c, es), w) = true ∧
      2*c ≤ hits ((N, c, es), w) := by
  classical
  obtain ⟨_, ⟨σ, ac, -, rfl⟩, e⟩ := attained abstractOrders (table N es g.1)
  by_cases em : es.length = 0
  · have b := ETR.opt_le_choose abstractOrders (table N es g.1)
    have none : choose2 es.length = 0 := by rw [em]; rfl
    rw [Fintype.card_fin, none] at b
    have z : c = 0 := by omega
    exact ⟨[], by simp, (orderAll_iff _).mpr fun p hp => by simp [Len, em] at hp, by simp [z]⟩
  have pos : 0 < N := (Nat.zero_le _).trans_lt (end_lt g (i := 0) (by omega))
  let w := tableBits (2*es.length) fun i j k => σ.side (vert pos es i) (vert pos es j) (vert pos es k)
  have ht : ∀ x < 2*es.length, ∀ y < 2*es.length, ∀ z < 2*es.length, table3 ((N, c, es), w) x y z =
      σ.side (vert pos es x) (vert pos es y) (vert pos es z) := by
    intro x hx y hy z hz
    unfold table3
    exact tableBits_get (fun i j k => σ.side (vert pos es i) (vert pos es j) (vert pos es k)) hx hy hz
  refine ⟨w, by simp [w, tableBits], (orderAll_iff _).mpr (signs_pass σ ac (vert_iff (c := c) g pos w) ht), ?_⟩
  rw [hits_score g pos w σ ht, e]
  exact Nat.mul_le_mul_left 2 le
end

/-- The pseudolinear crossing threshold has polynomial certificates and a
counted checker on bit strings. -/
def pseudolinearVerifier : Verifier (crossLanguage .pseudolinear) (verify orderF hitsC) where
  length := (2*input)*(2*input)*(2*input)
  cost := verifyBound orderF hitsC
  complete := by
    rintro x ⟨N, K, es, h, rfl, le⟩
    obtain ⟨w, l, ok, s⟩ := order_complete (c := K) h le
    have m : 2*es.length ≤ 2*(graphBits N K es).length := Nat.mul_le_mul_left 2 (PlanarOut.count_small (N, K, es))
    exact ⟨w, l.trans (Nat.mul_le_mul (Nat.mul_le_mul m m) m), (verify_iff _ _ _ _).mpr ⟨N, K, es, rfl, h, ok, s⟩⟩
  sound := by
    intro x w ok
    obtain ⟨N, K, es, rfl, h, ok, s⟩ := (verify_iff _ _ _ _).mp ok
    exact ⟨N, K, es, h, rfl, order_sound h w ok s⟩
  cost_le := verify_cost _ _

/-- One polynomial bounds certificate length and declared cost. -/
theorem Verifier.polynomial {L : List Bool → Prop} {V : List Bool → List Bool → Bool × ℕ} (T : Verifier L V) :
    ∃ c d : ℕ, (∀ x, L x ↔ ∃ w : List Bool, w.length ≤ c * (x.length+1)^d ∧ (V x w).1 = true) ∧
      ∀ x w, (V x w).2 ≤ c * (x.length+1)^d := by
  have grow (x : ℕ) : T.length.coeff * (x+1)^T.length.degree ≤
      (T.length.coeff + T.cost.coeff) * (x+1)^(T.length.degree + T.cost.degree) ∧
      T.cost.coeff * (x+1)^T.cost.degree ≤
      (T.length.coeff + T.cost.coeff) * (x+1)^(T.length.degree + T.cost.degree) :=
    ⟨Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right _ _)),
      Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left _ _))⟩
  refine ⟨_, _, fun x => ⟨fun h => ?_, fun ⟨w, _, ok⟩ => T.sound x w ok⟩, fun x w =>
    ((T.cost_le x w).trans (T.cost.le _)).trans (grow x.length).2⟩
  obtain ⟨w, l, ok⟩ := T.complete x h
  exact ⟨w, (l.trans (T.length.le _)).trans (grow x.length).1, ok⟩
end MRCN.Split.Cert
