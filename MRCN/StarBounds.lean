import MRCN.StarProgram

/-! # Cubic bounds for the star reduction

`starMap` packages the program as a reduction from threshold MaxCut to the
crossing threshold in each drawing model, with explicit polynomial bounds on
output length and declared cost. -/
set_option autoImplicit false
namespace MRCN.StarOut
open Split Split.InputParser Split.ScorerRuntime DenseOut Incidence.Wiring Incidence.Wiring.Header Charge

/-! ## Bit lengths -/

theorem bits_mono {a b : ℕ} (h : a ≤ b) : a.bits.length ≤ b.bits.length :=
  Arrangement.Serial.bits_length_le _ _ (h.trans_lt (ETR.lt_two_pow_bits b))

theorem bits_mul (a b : ℕ) : (a * b).bits.length ≤ a.bits.length + b.bits.length := by
  apply Arrangement.Serial.bits_length_le
  rw [pow_add]
  exact Nat.mul_lt_mul'' (ETR.lt_two_pow_bits a) (ETR.lt_two_pow_bits b)

theorem bits_add (a b : ℕ) : (a + b).bits.length ≤ a.bits.length + b.bits.length := by
  apply Arrangement.Serial.bits_length_le
  rw [pow_add]
  have x := ETR.lt_two_pow_bits a
  have y := ETR.lt_two_pow_bits b
  generalize 2 ^ a.bits.length = A at *
  generalize 2 ^ b.bits.length = B at *
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt x
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt y
  nlinarith [Nat.zero_le (a*b), Nat.zero_le (a*j), Nat.zero_le (i*b), Nat.zero_le (i*j)]

/-! ## Cost of validation -/

theorem emit_length (fs : List Field) : (emitOrder fs).1.length = 2 * fieldCells fs + 1 := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [fieldCells] at ih
    simp only [emitOrder, fieldCells, field_bits, List.length_cons, List.length_append, List.length_replicate,
      List.map_cons, List.sum_cons, ih]
    ring

theorem emit_cost (fs : List Field) : (emitOrder fs).2 ≤ 6 * fieldCells fs + 1 := by
  induction fs with
  | nil => simp [emitOrder]
  | cons f fs ih =>
    simp only [fieldCells] at ih
    simp only [emitOrder, fieldCells, field_bits, List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem cells_mem {fs : List Field} {f : Field} (h : f ∈ fs) : f.length ≤ fieldCells fs :=
  (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem h)).trans (Nat.le_add_left _ _)

def testBound (V : ℕ) : ℕ :=
  (6*V+1) + 8*(2*V+2) + (V*(V+2)+1) + (V+1) + (V*(10*(V+1)+1)+1) + (V*(V*(32*(V+1)+1)+2)+1)

theorem tests_cost (x : List Bool) (N c : Field) (rest : List Field) {V : ℕ}
    (h : fieldCells (N :: c :: rest) ≤ V) :
    (tests x N c rest).2 ≤ testBound V ∧ ∀ o, (tests x N c rest).1 = some o →
      o.1.length ≤ V ∧ o.2.1.length ≤ V ∧ o.2.2.length ≤ V ∧ ∀ e ∈ o.2.2, Small V e := by
  have len : (N :: c :: rest).length ≤ V := (Nat.le_add_right _ _).trans h
  have mem (f) (hf : f ∈ N :: c :: rest) : f.length ≤ V := (cells_mem hf).trans h
  have w := (emit_cost (N :: c :: rest)).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 h) 1)
  have v := eqFields_cost (emitOrder (N :: c :: rest)).1 x
  rw [emit_length] at v
  have k := every_cost canon (N :: c :: rest) (V+1) fun f hf => (canon_cost f).trans (Nat.succ_le_succ (mem f hf))
  have k' := Nat.mul_le_mul_right (V+1+1) len
  have p := pairUp_cost rest
  simp only [List.length_cons] at len
  unfold tests testBound
  cases hp : (pairUp rest).1 with
  | none =>
    simp only [hp]
    refine ⟨?_, fun o ho => by contradiction⟩
    have : V*(V+1+1) = V*(V+2) := rfl
    omega
  | some es =>
    obtain ⟨e, l⟩ := pairUp_some rest es hp
    have lv : es.length ≤ V := by omega
    have small : ∀ e ∈ es, Small V e := fun f hf => by
      have m := mem_flatten hf
      rw [← e] at m
      exact ⟨mem _ (by simp [m.1]), mem _ (by simp [m.2])⟩
    have a := every_cost (sound N) es _ fun f hf => sound_cost (mem N (by simp)) (small f hf)
    have a' := Nat.mul_le_mul_right (10*(V+1)+1) lv
    have b := freshAll_cost es small
    have b' : es.length * (es.length * (32*(V+1)+1) + 2) ≤ V*(V*(32*(V+1)+1)+2) :=
      Nat.mul_le_mul lv (Nat.add_le_add_right (Nat.mul_le_mul_right _ lv) 2)
    simp only [hp]
    refine ⟨?_, fun o ho => ?_⟩
    · have : V*(V+1+1) = V*(V+2) := rfl
      omega
    · split at ho
      · simp only [Option.some.injEq] at ho
        subst ho
        exact ⟨mem N (by simp), mem c (by simp), lv, small⟩
      · contradiction

theorem checked_cost (x : List Bool) :
    let V := 6*x.length+1
    (checked x).2 ≤ V + testBound V ∧ ∀ o, (checked x).1 = some o →
      o.1.length ≤ V ∧ o.2.1.length ≤ V ∧ o.2.2.length ≤ V ∧ ∀ e ∈ o.2.2, Small V e := by
  intro V
  have r := reader_charge x x
  unfold checked
  dsimp only
  split
  · rename_i N c rest h
    have f := reader_cells x x _ _ h
    have t := tests_cost x N c rest (V := V) (by simp only [List.length_nil] at f; omega)
    exact ⟨Nat.add_le_add r t.1, t.2⟩
  · exact ⟨r.trans (Nat.le_add_right _ _), fun o ho => by contradiction⟩

/-! ## Cost of writing -/

theorem spokes_cost (N : Field) {Y : ℕ} (hN : N.length ≤ Y) (m : ℕ) (ts : List Unit)
    (h : (m + ts.length).bits.length ≤ Y) : (spokesC N m.bits ts).2 ≤ ts.length * (3*Y+2) + 1 := by
  induction ts generalizing m with
  | nil => simp [spokesC]
  | cons u ts ih =>
    have a := (bits_mono (Nat.le_add_right m (u :: ts).length)).trans h
    have b := inc_cost m.bits
    simp only [List.length_cons] at h
    have c := ih (m+1) (by rwa [show m + 1 + ts.length = m + (ts.length + 1) by omega])
    simp only [spokesC, inc_bits, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem sum_cost (c : ℕ) {Y : ℕ} (ts : List Unit) (hc : c.bits.length ≤ Y)
    (h : (ts.length * c).bits.length ≤ Y) : (sumC c.bits ts).2 ≤ ts.length * (2*Y+3) + 1 := by
  induction ts with
  | nil => simp [sumC]
  | cons u ts ih =>
    have small := (bits_mono (Nat.mul_le_mul_right c (Nat.le_succ ts.length))).trans h
    have a := add_cost false c.bits (ts.length * c).bits
    have b := ih small
    simp only [sumC, sum_bits, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem fields_length (xs : List ℕ) {Y : ℕ} (h : ∀ x ∈ xs, x.bits.length ≤ Y) :
    (encodeFields xs).length ≤ xs.length * (2*Y+2) + 1 := by
  rw [encodeFields_eq]
  induction xs with
  | nil => simp [Split.Encoded.Input.vertexFields]
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih fun y hy => h y (by simp [hy])
    simp only [Split.Encoded.Input.vertexFields, Split.Encoded.Input.natField, List.length_cons, List.length_append,
      List.length_replicate, Nat.add_mul, Nat.one_mul]
    omega

/-- The number of leaves, for V bounding the field data. -/
def ticketBound (q V : ℕ) : ℕ := q*(V*V+1)
/-- The width of every output field. -/
def widthBound (q V : ℕ) : ℕ := 3*V+q+3
def outBound (q V : ℕ) : ℕ := (2+2*V+2*ticketBound q V)*(2*widthBound q V+2)+1

theorem out_widths {q V N c t : ℕ} (hN : N.bits.length ≤ V) (hc : c.bits.length ≤ V) (ht : t ≤ ticketBound q V) :
    (N + (1 + t)).bits.length ≤ widthBound q V ∧ (t * c).bits.length ≤ widthBound q V := by
  have big : 1 + t ≤ (q+1)*((V+1)*(V+1)) := by
    unfold ticketBound at ht
    nlinarith
  have a := (bits_mono big).trans ((bits_mul _ _).trans (Nat.add_le_add_left (bits_mul _ _) _))
  have b := Header.bits_length_le (q+1)
  have d := Header.bits_length_le (V+1)
  have e := bits_add N (1+t)
  have f := bits_mul t c
  have g := bits_mono (Nat.le_add_left t 1)
  unfold widthBound
  omega

theorem out_length {q V N c : ℕ} {es : List (ℕ × ℕ)} (h : Plain N es) (hN : N.bits.length ≤ V)
    (hc : c.bits.length ≤ V) (he : es.length ≤ V) (ht : leaves q es ≤ ticketBound q V) :
    (starBits q N c es).length ≤ outBound q V := by
  obtain ⟨a, b⟩ := out_widths hN hc ht
  have small : ∀ x ∈ (N + (1 + leaves q es)) :: (leaves q es * c) :: flat (starList q N es),
      x.bits.length ≤ widthBound q V := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact a
    rcases List.mem_cons.mp hx with rfl | hx
    · exact b
    obtain ⟨e, m, hx⟩ := List.mem_flatMap.mp hx
    have lt := star_lt h.1 e m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact (bits_mono lt.1.le).trans a
    · exact (bits_mono lt.2.le).trans a
  refine (fields_length _ small).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ ?_) 1)
  simp only [List.length_cons, flat_length, starList, List.length_append, spoke_length]
  omega

def costBound (q V : ℕ) : ℕ :=
  (V + testBound V) + (V*(V*(32*(V+1)+2)+2)+1) + ((V*V+1)*(2*q+2)+1) + (V+1) +
    (ticketBound q V*(3*widthBound q V+2)+1) + (ticketBound q V*(2*widthBound q V+3)+1) + (V+1) + 2*V +
    3*outBound q V + 7

theorem no_length : noBits.length = 7 := by
  rw [noBits, graphBits, encodeFields_eq]
  simp [Split.Encoded.Input.vertexFields, Split.Encoded.Input.natField, flat]

theorem flatten_length (es : List Edge) : (flatten es).1.length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [flatten, List.length_cons, ih]; omega

theorem program_bounds (q : ℕ) (x : List Bool) :
    let V := 6*x.length+1
    (program q x).1.length ≤ outBound q V + 7 ∧ (program q x).2 ≤ costBound q V := by
  intro V
  have h := checked_spec x
  obtain ⟨dc, ds⟩ := checked_cost x
  change (checked x).2 ≤ V + testBound V at dc
  cases hd : decode x with
  | none =>
    rw [hd] at h
    simp only [Option.map_none] at h
    simp only [program, h, no_length]
    refine ⟨Nat.le_add_left _ _, ?_⟩
    unfold costBound
    omega
  | some p =>
    obtain ⟨N, c, es⟩ := p
    rw [hd] at h
    simp only [Option.map_some] at h
    obtain ⟨hN, hc, he, small⟩ := ds _ h
    dsimp only at hN hc he small
    change N.bits.length ≤ V at hN
    change c.bits.length ≤ V at hc
    change (es.map spell).length ≤ V at he
    have pl := ((decode_iff x N c es).mp hd).2
    have ll := (looseAll_length (es.map spell)).trans (Nat.mul_le_mul he he)
    have tl : (tickets q (looseAll (es.map spell)).1).1.length = leaves q es := by
      rw [tickets_length, loose_all]; rfl
    have ht : leaves q es ≤ ticketBound q V := by
      rw [← tl, tickets_length]
      exact Nat.mul_le_mul_left q (Nat.succ_le_succ ll)
    obtain ⟨wM, wK⟩ := out_widths hN hc ht
    have hY : V ≤ widthBound q V := by unfold widthBound; omega
    have out := out_length pl hN hc (by simpa using he) ht
    have v := program_value q x
    have tv : translate q x = starBits q N c es := by simp only [translate, hd]
    refine ⟨by rw [v, tv]; exact out.trans (Nat.le_add_right _ _), ?_⟩
    have c1 := (looseAll_cost (es.map spell) small).trans (Nat.add_le_add_right
      (Nat.mul_le_mul he (Nat.add_le_add_right (Nat.mul_le_mul_right (32*(V+1)+2) he) 2)) 1)
    have c2 : (tickets q (looseAll (es.map spell)).1).2 ≤ (V*V+1)*(2*q+2)+1 := by
      refine (gather_cost _ _ (2*q+1) fun _ _ => by simp only [List.length_replicate]; omega).trans ?_
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.succ_le_succ ll)) 1
    have c3 := inc_cost N.bits
    have c4 := spokes_cost N.bits (hN.trans hY) (N+1) (tickets q (looseAll (es.map spell)).1).1
      (by rw [tl, Nat.add_assoc]; exact wM)
    have c5 := sum_cost c (tickets q (looseAll (es.map spell)).1).1 (hc.trans hY) (by rw [tl]; exact wK)
    rw [tl] at c4 c5
    have c4' := Nat.mul_le_mul_right (3*widthBound q V+2) ht
    have c5' := Nat.mul_le_mul_right (2*widthBound q V+3) ht
    have c6 := flatten_cost (es.map spell)
    have c7 := flatten_length (es.map spell)
    have c8 : ∀ w : List Field, (emitOrder w).1 = starBits q N c es → (emitOrder w).2 ≤ 3 * outBound q V := by
      intro w hw
      have a := emit_cost w
      have b := emit_length w
      rw [hw] at b
      omega
    have ew := v.trans tv
    simp only [program, h] at ew ⊢
    have c9 := c8 _ ew
    rw [inc_bits] at c9 ⊢
    unfold costBound
    omega

/-! ## The packaged reduction -/

open Charge.Bound

def cellPoly : Bound := 6*input+1
def ticketPoly (q : ℕ) : Bound := fixed q*(cellPoly*cellPoly+1)
def widthPoly (q : ℕ) : Bound := 3*cellPoly+fixed q+3
def outPoly (q : ℕ) : Bound := (2+2*cellPoly+2*ticketPoly q)*(2*widthPoly q+2)+1
def sizePoly (q : ℕ) : Bound := outPoly q+7
def testPoly : Bound :=
  let V := cellPoly
  (6*V+1) + 8*(2*V+2) + (V*(V+2)+1) + (V+1) + (V*(10*(V+1)+1)+1) + (V*(V*(32*(V+1)+1)+2)+1)
def costPoly (q : ℕ) : Bound :=
  let V := cellPoly
  (V + testPoly) + (V*(V*(32*(V+1)+2)+2)+1) + ((V*V+1)*(2*fixed q+2)+1) + (V+1) +
    (ticketPoly q*(3*widthPoly q+2)+1) + (ticketPoly q*(2*widthPoly q+3)+1) + (V+1) + 2*V + 3*outPoly q + 7

theorem starMap_size (q : ℕ) (x : List Bool) : (program q x).1.length ≤ (sizePoly q).eval x.length :=
  (program_bounds q x).1

theorem starMap_cost (q : ℕ) (x : List Bool) : (program q x).2 ≤ (costPoly q).eval x.length :=
  (program_bounds q x).2

/-- Threshold MaxCut on simple graphs reduces to the crossing threshold in the
convex, straight and pseudolinear models by the same charged map. -/
def starMap {q : ℕ} (hq : 0 < q) (κ : Kind) : Reduction cutLanguage (crossLanguage κ) (program q) where
  size := sizePoly q
  cost := costPoly q
  correct x := by rw [program_value]; exact translate_correct hq κ x
  length_le := starMap_size q
  cost_le := starMap_cost q

private theorem degree_add (a b : Bound) : (a + b).degree = max a.degree b.degree := rfl
private theorem degree_mul (a b : Bound) : (a * b).degree = a.degree + b.degree := rfl
private theorem degree_fixed (n : ℕ) : (fixed n).degree = 0 := rfl
private theorem degree_input : input.degree = 1 := rfl

theorem star_degrees (q : ℕ) : (sizePoly q).degree = 3 ∧ (costPoly q).degree = 3 := by
  constructor <;> simp only [sizePoly, costPoly, outPoly, testPoly, ticketPoly, widthPoly, cellPoly, degree_add,
    degree_mul, degree_fixed, degree_input] <;> decide

/-- Both bounds are cubic in the input length, on every bit list. -/
theorem star_cubic (q : ℕ) (x : List Bool) :
    (program q x).1.length ≤ (sizePoly q).coeff * (x.length+1)^3 ∧
    (program q x).2 ≤ (costPoly q).coeff * (x.length+1)^3 := by
  obtain ⟨a, b⟩ := star_degrees q
  have c := (sizePoly q).le x.length
  have d := (costPoly q).le x.length
  rw [a] at c
  rw [b] at d
  exact ⟨(starMap_size q x).trans c, (starMap_cost q x).trans d⟩

/-- Corollary 3.5 for the charged map. For a fixed gap lo < ρ hi there are a
fixed multiplier and a fixed rational cutoff. The program writes the star
graph, and any ρ-approximate value of any of its three optima decides the
MaxCut promise on the input. -/
theorem program_gap {ρ hi lo : ℝ} (pos : 0 ≤ ρ) (gap : lo < ρ*hi) :
    ∃ (q : ℕ) (b : ℚ), 0 < q ∧ ∀ {N c : ℕ} {es : List (ℕ × ℕ)} (h : Plain N es),
      (program q (graphBits N c es)).1 = starBits q N c es ∧ ∀ (Q : ℕ), 0 < Q → ∀ (κ : Kind) (v : ℝ),
        let z := κ.best (table _ (starList q N es) (star_lt h.1))
        ρ*z ≤ v → v ≤ z →
        (hi*Q ≤ mc (table N es h.1) → (b:ℝ) < v/(leaves q es*(Q:ℝ))) ∧
        ((mc (table N es h.1):ℝ) ≤ lo*Q → v/(leaves q es*(Q:ℝ)) < b) := by
  obtain ⟨q, b, hq, H⟩ := serialized_gap pos gap
  refine ⟨q, b, hq, fun {N c es} h => ⟨?_, H h⟩⟩
  rw [program_value]
  simp only [translate, (decode_iff _ N c es).mpr ⟨rfl, h⟩]

end MRCN.StarOut
