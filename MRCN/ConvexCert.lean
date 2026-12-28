import MRCN.CertCalc

/-! # Counted certificates for the convex threshold on bit strings

A certificate gives each of the 2m edge ends a row of 2m bits. The number of
ones is the position of that end in the cyclic order. The checker tests that
two ends have equal positions exactly when they are the same vertex, and
counts alternating edge pairs. Isolated vertices are never listed, so the
certificate is polynomial in the bit length of every input. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Split.Cert
open Finset Costed Charge Charge.Bound DenseOut StarOut
open PlanarOut (Data bitSize)

section
variable {α : Type} {P : α → Prop} {sz : α → ℕ} {f g h k : α → ℕ}

def ccwF (x : Calc P sz f) (y : Calc P sz g) (z : Calc P sz h) :
    Flag P sz fun a => ccwRanks (f a) (g a) (h a) :=
  (orF (andF (ltF x y) (ltF y z)) (orF (andF (ltF y z) (ltF z x)) (andF (ltF z x) (ltF x y)))).cast
    fun a _ => by dsimp only; congr 1; simp [ccwRanks]

def crossF (x : Calc P sz f) (y : Calc P sz g) (z : Calc P sz h) (w : Calc P sz k) :
    Flag P sz fun a => crossRanks (f a) (g a) (h a) (k a) :=
  andF (orF (andF (ccwF x y z) (ccwF y x w)) (andF (ccwF y x z) (ccwF x y w)))
    (orF (andF (ccwF z w x) (ccwF w z y)) (andF (ccwF w z x) (ccwF z w y)))
end

/-- Position of end i. -/
def place (p : Case) (i : ℕ) : ℕ :=
  ∑ j ∈ range (2 * p.1.2.2.length), (p.2.getD (i * (2 * p.1.2.2.length) + j) false).toNat

attribute [local irreducible] place

abbrev Ends := Calc.Under All fun p : Case => 2 * p.1.2.2.length
abbrev Edges1 := Calc.Under All fun p : Case => p.1.2.2.length
abbrev Size1 := Calc.Size caseSize

def placeC : Calc Ends Size1 fun p => place p.1 p.2 :=
  Calc.cast (Calc.sum lC.up (b := fun q => (q.1.1.2.getD (q.1.2 * (2 * q.1.1.1.2.2.length) + q.2) false).toNat)
    (bitF (fun q => q.1.1.2) ((lC.idx.up.mul lC.up.up).add lC.up.idx))) fun _ _ => by with_unfolding_all rfl

def firstPlace : Calc Edges1 Size1 fun p => place p.1 (2*p.2) :=
  placeC.pull (Q := Edges1) (sy := Size1) (fun p => (p.1, 2*p.2)) (fun p h => ⟨h.1, by have := h.2; dsimp only at this ⊢; omega⟩)
    fun _ => rfl
def secondPlace : Calc Edges1 Size1 fun p => place p.1 (2*p.2+1) :=
  placeC.pull (Q := Edges1) (sy := Size1) (fun p => (p.1, 2*p.2+1)) (fun p h => ⟨h.1, by have := h.2; dsimp only at this ⊢; omega⟩)
    fun _ => rfl

/-- Equal positions exactly for equal vertices. -/
def fits (p : Case) : Bool :=
  decide (∀ i < 2 * p.1.2.2.length, decide (∀ j < 2 * p.1.2.2.length,
    (decide (endAt p.1.2.2 i = endAt p.1.2.2 j) == decide (place p i = place p j)) = true) = true)

abbrev Ends2 := Calc.Under Ends fun p : Case × ℕ => 2 * p.1.1.2.2.length
abbrev Size2 := Calc.Size Size1

def otherPlace : Calc Ends2 Size2 fun q => place q.1.1 q.2 :=
  placeC.pull (Q := Ends2) (sy := Size2) (fun q => (q.1.1, q.2)) (fun _ h => ⟨h.1.1, h.2⟩) fun _ => rfl

def sameEnds : Flag Ends2 Size2 fun q => decide (endAt q.1.1.1.2.2 q.1.2 = endAt q.1.1.1.2.2 q.2) :=
  sameF (P := Ends2) (sz := Size2) (fun q => q.1.1) (fun _ _ => le_rfl) lC.idx.up lC.up.idx

def samePlaces : Flag Ends2 Size2 fun q => decide (place q.1.1 q.1.2 = place q.1.1 q.2) :=
  eqF placeC.up otherPlace

def agreeF : Flag Ends2 Size2 fun q => decide (endAt q.1.1.1.2.2 q.1.2 = endAt q.1.1.1.2.2 q.2) ==
    decide (place q.1.1 q.1.2 = place q.1.1 q.2) :=
  (notF (xorF sameEnds samePlaces)).cast fun q _ => by dsimp only; congr 1; simp [bne]

def rowF : Flag Ends Size1 fun p => decide (∀ j < 2 * p.1.1.2.2.length,
    (decide (endAt p.1.1.2.2 p.2 = endAt p.1.1.2.2 j) == decide (place p.1 p.2 = place p.1 j)) = true) :=
  allF lC.up agreeF

def fitsF : Flag All caseSize fits := allF lC rowF

def tallyRanks (p : Case) : ℕ := ∑ i ∈ range p.1.2.2.length, ∑ j ∈ range p.1.2.2.length,
  (crossRanks (place p (2*i)) (place p (2*i+1)) (place p (2*j)) (place p (2*j+1))).toNat

abbrev Edges2 := Calc.Under Edges1 fun p : Case × ℕ => p.1.1.2.2.length

def firstOther : Calc Edges2 Size2 fun q => place q.1.1 (2*q.2) :=
  firstPlace.pull (Q := Edges2) (sy := Size2) (fun q => (q.1.1, q.2)) (fun _ h => ⟨h.1.1, h.2⟩) fun _ => rfl
def secondOther : Calc Edges2 Size2 fun q => place q.1.1 (2*q.2+1) :=
  secondPlace.pull (Q := Edges2) (sy := Size2) (fun q => (q.1.1, q.2)) (fun _ h => ⟨h.1.1, h.2⟩) fun _ => rfl

def hitF : Flag Edges2 Size2 fun q => crossRanks (place q.1.1 (2*q.1.2)) (place q.1.1 (2*q.1.2+1))
    (place q.1.1 (2*q.2)) (place q.1.1 (2*q.2+1)) :=
  crossF firstPlace.up secondPlace.up firstOther secondOther

def tallyRow : Calc Edges1 Size1 fun p => ∑ j ∈ range p.1.1.2.2.length,
    (crossRanks (place p.1 (2*p.2)) (place p.1 (2*p.2+1)) (place p.1 (2*j)) (place p.1 (2*j+1))).toNat :=
  Calc.sum mC.up hitF

def tallyC : Calc All caseSize tallyRanks := Calc.sum mC tallyRow

/-! ## Correctness -/

theorem end_pair (es : List (ℕ × ℕ)) (i : ℕ) (h : i < es.length) :
    endAt es (2*i) = es[i].1 ∧ endAt es (2*i+1) = es[i].2 := by
  induction es generalizing i with
  | nil => simp at h
  | cons e es ih =>
    cases i with
    | zero => simp [endAt]
    | succ i =>
      have := ih i (by simpa using h)
      simpa [endAt, Nat.mul_succ, List.getD_eq_getElem?_getD] using this

section
variable {N : ℕ} {c : ℕ} {es : List (ℕ × ℕ)} (g : Plain N es)

/-- The checker's count is twice the score of the drawing with these positions. -/
theorem tally_score (w : List Bool) (r : Fin N → ℕ) (inj : Function.Injective r) {d : Fin N → Pt}
    (cv : curve r d) (agree : ∀ i < 2*es.length, ∀ v : Fin N, endAt es i = v.val → place ((N, c, es), w) i = r v) :
    tallyRanks ((N, c, es), w) = 2 * score (table N es g.1) (geom d) := by
  rw [← ConvexVerifier.score_ranks (table N es g.1) cv inj, OrderVerifier.scan_spec, ← univ_product_univ, sum_product]
  unfold tallyRanks
  have ends (i : Fin es.length) : place ((N, c, es), w) (2*i.val) = r (table N es g.1 i).1 ∧
      place ((N, c, es), w) (2*i.val+1) = r (table N es g.1 i).2 := by
    have e := end_pair es i.val i.isLt
    exact ⟨agree _ (by omega) _ e.1, agree _ (by omega) _ e.2⟩
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range es.length, (crossRanks (place ((N, c, es), w) (2*i))
    (place ((N, c, es), w) (2*i+1)) (place ((N, c, es), w) (2*j)) (place ((N, c, es), w) (2*j+1))).toNat) es.length]
  refine sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j => (crossRanks (place ((N, c, es), w) (2*i.val))
    (place ((N, c, es), w) (2*i.val+1)) (place ((N, c, es), w) (2*j)) (place ((N, c, es), w) (2*j+1))).toNat) es.length]
  refine sum_congr rfl fun j _ => ?_
  rw [(ends i).1, (ends i).2, (ends j).1, (ends j).2]
  cases crossRanks (r (table N es g.1 i).1) (r (table N es g.1 i).2) (r (table N es g.1 j).1) (r (table N es g.1 j).2) <;> rfl

theorem place_le (p : Case) (i : ℕ) : place p i ≤ 2*p.1.2.2.length := by
  unfold place
  refine (sum_le_card_nsmul _ _ 1 fun _ _ => Bool.toNat_le _).trans ?_
  simp

theorem convex_sound (w : List Bool) (ok : fits ((N, c, es), w) = true)
    (le : 2*c ≤ tallyRanks ((N, c, es), w)) : c ≤ opt convex (table N es g.1) := by
  classical
  simp only [fits, decide_eq_true_eq, beq_iff_eq, decide_eq_decide] at ok
  let used (v : Fin N) : Prop := ∃ i < 2*es.length, endAt es i = v.val
  let r (v : Fin N) : ℕ := if h : used v then place ((N, c, es), w) h.choose else 2*es.length + 1 + v.val
  have agree : ∀ i < 2*es.length, ∀ v : Fin N, endAt es i = v.val → place ((N, c, es), w) i = r v := by
    intro i hi v e
    have u : used v := ⟨i, hi, e⟩
    simp only [r, dif_pos u]
    exact (ok i hi _ u.choose_spec.1).mp (e.trans u.choose_spec.2.symm)
  have inj : Function.Injective r := by
    intro a b e
    by_cases ha : used a <;> by_cases hb : used b
    · obtain ⟨i, hi, x⟩ := ha
      obtain ⟨j, hj, y⟩ := hb
      rw [← agree i hi a x, ← agree j hj b y] at e
      exact Fin.ext (x.symm.trans (((ok i hi j hj).mpr e).trans y))
    · simp only [r, dif_pos ha, dif_neg hb] at e
      have := place_le ((N, c, es), w) ha.choose
      dsimp only at this; omega
    · simp only [r, dif_pos hb, dif_neg ha] at e
      have := place_le ((N, c, es), w) hb.choose
      dsimp only at this; omega
    · simp only [r, dif_neg ha, dif_neg hb] at e
      exact Fin.ext (by omega)
  obtain ⟨d, gen, cv⟩ := Fold.realize_order r
  rw [tally_score g w r inj cv agree] at le
  exact (Nat.le_of_mul_le_mul_left le (by decide)).trans (le_opt convex _ ⟨d, ⟨gen, _, inj, cv⟩, rfl⟩)

/-- Rows of counted ones. -/
def rows (L : ℕ) (q : ℕ → ℕ) : List Bool := (List.range (L*L)).map fun p => decide (p % L < q (p / L))

theorem rows_get {L : ℕ} (q : ℕ → ℕ) {i j : ℕ} (hi : i < L) (hj : j < L) :
    (rows L q).getD (i*L+j) false = decide (j < q i) := by
  have lt : i*L + j < L*L := by
    calc _ < i*L + L := by omega
      _ = (i+1)*L := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hi
  have d : (i*L+j) / L = i := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]
  have e : (i*L+j) % L = j := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  simp [rows, List.getD_eq_getElem?_getD, lt, d, e]

theorem place_rows (q : ℕ → ℕ) {i : ℕ} (hi : i < 2*es.length) (hq : q i ≤ 2*es.length) :
    place ((N, c, es), rows (2*es.length) q) i = q i := by
  unfold place
  have e : ∀ j ∈ range (2*es.length), ((rows (2*es.length) q).getD (i*(2*es.length)+j) false).toNat =
      if j < q i then 1 else 0 := by
    intro j hj
    rw [rows_get q hi (mem_range.mp hj)]
    by_cases h : j < q i <;> simp [h]
  dsimp only
  rw [sum_congr rfl e, ← card_filter]
  have f : (range (2*es.length)).filter (fun j => j < q i) = range (q i) := by
    ext j; simp only [mem_filter, mem_range]; omega
  rw [f, card_range]

theorem convex_complete (le : c ≤ opt convex (table N es g.1)) :
    ∃ w : List Bool, w.length ≤ (2*es.length)*(2*es.length) ∧ fits ((N, c, es), w) = true ∧
      2*c ≤ tallyRanks ((N, c, es), w) := by
  classical
  let G := table N es g.1
  obtain ⟨R, adm, e⟩ := attained convex G
  obtain ⟨σ, s⟩ := orderScore_attains G R adm
  let r := extendOrder G σ
  have inj : Function.Injective r := extendOrder_inj G σ
  have lt : ∀ i < 2*es.length, ∃ v : Fin N, v ∈ endpoints G ∧ endAt es i = v.val := by
    intro i hi
    obtain ⟨k, e⟩ : ∃ k, i = 2*k ∨ i = 2*k+1 := ⟨i/2, by omega⟩
    have hk : k < es.length := by omega
    have p := end_pair es k hk
    rcases e with rfl | rfl
    · exact ⟨(G ⟨k, hk⟩).1, by simp [endpoints], p.1⟩
    · exact ⟨(G ⟨k, hk⟩).2, by simp [endpoints], p.2⟩
  let q (i : ℕ) : ℕ := if h : endAt es i < N then r ⟨_, h⟩ else 0
  have qv (i : ℕ) (v : Fin N) (h : endAt es i = v.val) : q i = r v := by
    have l : endAt es i < N := h ▸ v.isLt
    simp only [q, dif_pos l]
    exact congrArg r (Fin.ext h)
  have small (i : ℕ) (hi : i < 2*es.length) : q i ≤ 2*es.length := by
    obtain ⟨v, mem, h⟩ := lt i hi
    rw [qv i v h]
    have b := endpoints_card G
    have t := rank_lt (σ ⟨v, mem⟩)
    rw [Fintype.card_coe] at t
    rw [Fintype.card_fin] at b
    simp only [r, extendOrder, dif_pos mem]
    omega
  have pl (i : ℕ) (hi : i < 2*es.length) : place ((N, c, es), rows (2*es.length) q) i = q i :=
    place_rows q hi (small i hi)
  refine ⟨rows (2*es.length) q, by simp [rows], ?_, ?_⟩
  · simp only [fits, decide_eq_true_eq, beq_iff_eq, decide_eq_decide]
    intro i hi j hj
    obtain ⟨a, -, ha⟩ := lt i hi
    obtain ⟨b, -, hb⟩ := lt j hj
    rw [pl i hi, pl j hj, qv i a ha, qv j b hb, ha, hb, inj.eq_iff, Fin.val_inj]
  · rw [tally_score g _ r inj (parabolic r) fun i hi v h => (pl i hi).trans (qv i v h),
      score_extendOrder G σ, s, e]
    exact Nat.mul_le_mul_left 2 le
end

/-- The convex crossing threshold has polynomial certificates and a counted
checker on bit strings. -/
def convexVerifier : Verifier (crossLanguage .convex) (verify fitsF tallyC) where
  length := (2*input)*(2*input)
  cost := verifyBound fitsF tallyC
  complete := by
    rintro x ⟨N, K, es, h, rfl, le⟩
    obtain ⟨w, l, ok, s⟩ := convex_complete (c := K) h le
    have m : 2*es.length ≤ 2*(graphBits N K es).length := Nat.mul_le_mul_left 2 (PlanarOut.count_small (N, K, es))
    exact ⟨w, l.trans (Nat.mul_le_mul m m), (verify_iff _ _ _ _).mpr ⟨N, K, es, rfl, h, ok, s⟩⟩
  sound := by
    intro x w ok
    obtain ⟨N, K, es, rfl, h, ok, s⟩ := (verify_iff _ _ _ _).mp ok
    exact ⟨N, K, es, h, rfl, convex_sound h w ok s⟩
  cost_le := verify_cost _ _
end MRCN.Split.Cert
