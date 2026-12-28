import MRCN.DenseWriter
import MRCN.StackBinary
import MRCN.StackTape

/-! The unweighted reduction as one finite-control machine on arbitrary bit
lists, with a polynomial clock, and its simulation by a multitape machine.
Hardness of the source language is external. -/
set_option autoImplicit false
namespace MRCN.Machines.Wire.Dense
open Prog Reg Arrangement Arrangement.Sweep.Raw
open DenseOut hiding translate
open Incidence.Wiring hiding translate
open Tapes hiding simulate

/-! Bounds in the input length m. -/

def sideBound (m : ℕ) : ℕ := 2*(m*(m+2)) + 3
def wide (m : ℕ) : ℕ := 9*m + 11
def edgeBound (m : ℕ) : ℕ := m*(sideBound m*sideBound m) + 1 + 2*((m+2)*m)
def sizeBound (m : ℕ) : ℕ := (2*edgeBound m + 2)*(2*wide m + 2) + 1
def costBound (m : ℕ) : ℕ :=
  63*wide m + 104 + (((6*sideBound m + 10)*sideBound m + 18)*m + 6 +
    (5 + (9*m + 3*(m*m) + 10 + ((18*m + 9)*(m+2) + 4))))
def writeTime (m : ℕ) : ℕ := costBound m*(40*(wide m + 1)) + (7*sizeBound m + 3)
def clock (m : ℕ) : ℕ := decoderTime m + (writeTime m + (2*(m + decoderTime m) + 2 + 7))

section
variable {n : ℕ} (D : Diagram n)

theorem width_bound : DenseOut.width n ≤ sideBound (diagramBits D).length := by
  have hn := diagram_lower D
  have hc := count_bits D
  unfold DenseOut.width sideBound
  gcongr

theorem edges_bound : (edges D).length ≤ edgeBound (diagramBits D).length := by
  have hn := diagram_lower D
  have hc := count_bits D
  have hq := width_bound D
  rw [edges, emitted_length]
  unfold edgeBound
  gcongr

theorem cost_bound (m : ℕ) (e : m = (diagramBits D).length) : writeCost (wide m) n ≤ costBound m := by
  have hn := diagram_lower D
  have hc := count_bits D
  have hq := width_bound D
  rw [← e] at hn hc hq
  unfold writeCost costBound
  dsimp only
  gcongr

theorem ceiling_bound : ceiling n < 2^wide (diagramBits D).length := by
  obtain ⟨m, hm⟩ : ∃ m, m = (diagramBits D).length := ⟨_, rfl⟩
  have hc := count_bits D
  have hq := width_bound D
  rw [← side_width] at hq
  rw [← hm] at hc hq ⊢
  have hs : n + n.choose 2 + 1 ≤ m+1 := by unfold count at hc; omega
  have hq' : side n (n.choose 2) ≤ 3*((m+1)*(m+1)) := hq.trans (by unfold sideBound; nlinarith)
  have hp : m+1 ≤ 2^m := Nat.lt_two_pow_self
  calc ceiling n ≤ 16*((m+1)*((3*((m+1)*(m+1))*(3*((m+1)*(m+1))))*(3*((m+1)*(m+1))*(3*((m+1)*(m+1)))))) := by
        unfold ceiling room; gcongr
    _ = 1296*(m+1)^9 := by ring
    _ ≤ 1296*(2^m)^9 := by gcongr
    _ < 2048*(2^m)^9 := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ = 2^wide m := by unfold wide; rw [pow_add, ← pow_mul, Nat.mul_comm m 9]; ring

theorem goal_room (n a : ℕ) (h : poles n a ≤ side n a) : goal n a ≤ room n a := by
  obtain ⟨q, hq⟩ : ∃ q, q = side n a := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = rims n a := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = poles n a := ⟨_, rfl⟩
  have qr : q = 2*r + 3 := by rw [hq, hr]; rfl
  unfold goal room
  dsimp only
  rw [← hq, ← hr, ← hp]
  rw [← hp, ← hq] at h
  obtain ⟨t, ht⟩ : ∃ t, t = q*q := ⟨_, rfl⟩
  have qt : 3*q ≤ t := by rw [ht]; exact Nat.mul_le_mul_right q (by omega)
  have gt : q*r + q ≤ t := by rw [ht, ← Nat.mul_succ]; exact Nat.mul_le_mul_left q (by omega)
  have tt : t ≤ t*t := Nat.le_mul_of_pos_left t (by omega)
  rw [← ht]
  calc n*((q*r + q)*(q*r + q) + t) + 2*(2*(r*(q*r + q))) + a*(t*(2*p + t))
      ≤ n*(t*t + t*t) + 2*(2*(t*t)) + a*(t*(t + t)) := by gcongr <;> omega
    _ ≤ 16*((n + a + 1)*(t*t)) := by nlinarith [Nat.zero_le (n*(t*t)), Nat.zero_le (a*(t*t))]

theorem fields_small : ∀ x ∈ fields D, x < 2^wide (diagramBits D).length := by
  have c := ceiling_bound D
  have o := order_room n _ (poles_side n)
  have g := goal_room n _ (poles_side n)
  rw [order_vertices] at o
  rw [goal_level] at g
  change _ < ceiling n at o
  change _ ≤ ceiling n at g
  intro x hx
  simp only [fields, List.mem_cons, flat, List.mem_flatMap, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | ⟨e, he, rfl | rfl⟩
  · omega
  · omega
  · have := ((edges_plain D).1 e he).1; omega
  · have := ((edges_plain D).1 e he).2; omega

theorem out_length : (outBits D).length ≤ sizeBound (diagramBits D).length := by
  have h := Serial.vertexFields_le _ (fields D) (fields_small D)
  rw [← encodeFields_eq, fields_bits] at h
  have len : (fields D).length = 2*(edges D).length + 2 := by simp [fields, flat_length]
  have e := edges_bound D
  rw [len] at h
  refine h.trans ?_
  unfold sizeBound
  gcongr
end

/-! The machine. -/

def deliver : Machine Unit := writer ;; serial (.inl Reg.E) (.inr 0) (.inr 1) (.inr 2)

theorem deliver_runs {n : ℕ} (D : Diagram n) :
    ∃ s, Runs deliver (enc (checked n (ranks D.initial ++ D.word.map Subtype.val))) () s
      (writeTime (diagramBits D).length) ∧ s (.inr 2) = word (outBits D) := by
  obtain ⟨v, h, e⟩ := writer_does D (ceiling_bound D)
  have g := serial_runs (K := Work Reg) (a := .inl Reg.E) (t := .inr 0) (u := .inr 1) (o := .inr 2) (by decide)
    (fields D).reverse (enc v) (by rw [enc_l, e]) rfl rfl rfl
  rw [List.reverse_reverse, fields_bits] at g
  refine ⟨_, (h.run.andThen g).mono ?_, by simp [word]⟩
  have a := cost_bound D _ rfl
  have b := out_length D
  unfold writeTime unit
  gcongr

def refuse : Machine Unit := say noBits

theorem refuse_runs (s : Stacks (Work Reg) Cell) (h : s (.inr 2) = []) :
    Runs refuse s () (Function.update s (.inr 2) (word noBits)) 7 := by
  refine Runs.to (say_runs _ s) rfl (by rw [h, List.append_nil]; rfl) ?_
  simp [noBits, graphBits, encodeFields_eq, Split.Encoded.Input.vertexFields, Split.Encoded.Input.natField]

def reduction : Machine Unit := decoder.bind fun ok => if ok then deliver else drain ;; refuse

private theorem initial_cells (x : List Bool) : Prog.cells (input x) = x.length := by
  have he (k : Work Reg) : (input x k).length = if k = .inr 2 then x.length else 0 := by
    by_cases h : k = .inr 2
    · subst k; simp [input, word]
    · simp [input, h]
      cases k <;> rfl
  simp [Prog.cells, he]

/-- The machine writes `translate x` for every bit list x. -/
theorem reduction_runs (x : List Bool) :
    ∃ s, Runs reduction (input x) () s (clock x.length) ∧ s (.inr 2) = word (DenseOut.translate x) := by
  obtain ⟨ok, s, g, h, j⟩ := decoder_runs x
  unfold reduction clock
  cases ok with
  | true =>
    obtain ⟨n, d, rfl⟩ := h.mp rfl
    rw [j n d rfl] at g
    obtain ⟨u, k, e⟩ := deliver_runs d
    rw [translate_value]
    exact ⟨u, Runs.mono (Runs.bind g k) (by omega), e⟩
  | false =>
    have no : decodeDiagram x = none := by
      cases he : decodeDiagram x with
      | none => rfl
      | some d =>
        obtain ⟨n, d⟩ := d
        exact absurd (h.mpr ⟨n, d, (decodeDiagram_iff x d).mp he⟩) (by decide)
    have bound := g.storage (decoderTime x.length)
    rw [g.halted, initial_cells] at bound
    have le : (s (.inr 2)).length ≤ Prog.cells s :=
      Finset.single_le_sum (f := fun i => (s i).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    obtain ⟨u, k, e⟩ := drain_runs s
    have t : DenseOut.translate x = noBits := by rw [DenseOut.translate, no]
    rw [t]
    refine ⟨_, Runs.mono (Runs.bind g (k.andThen (refuse_runs u e))) ?_, by simp⟩
    change Prog.cells s ≤ _ at bound
    omega

theorem translate_length (x : List Bool) : (DenseOut.translate x).length ≤ sizeBound x.length := by
  cases hd : decodeDiagram x with
  | none =>
    rw [DenseOut.translate, hd]
    have : noBits.length = 7 := by
      simp [noBits, graphBits, encodeFields_eq, Split.Encoded.Input.vertexFields, Split.Encoded.Input.natField]
    show noBits.length ≤ _
    rw [this]
    unfold sizeBound wide
    nlinarith [Nat.zero_le (edgeBound x.length), Nat.zero_le (edgeBound x.length * x.length)]
  | some p =>
    obtain ⟨n, D⟩ := p
    obtain rfl := (decodeDiagram_iff x D).mp hd
    rw [translate_value]
    exact out_length D

/-! Polynomial bounds. -/

private def sidePoly : Charge.Bound := let m := Charge.Bound.input; 2*(m*(m+2)) + 3
private def edgePoly : Charge.Bound := let m := Charge.Bound.input; m*(sidePoly*sidePoly) + 1 + 2*((m+2)*m)

def sizePoly : Charge.Bound := let m := Charge.Bound.input; (2*edgePoly + 2)*(2*(9*m + 11) + 2) + 1

def clockPoly : Charge.Bound :=
  let m := Charge.Bound.input
  let w := 9*m + 11
  let q := sidePoly
  let dec := 13*m + 14 + (20*(m*m) + 80*m + 50)*(40*(2*m + 4 + 1))
  let cost := 63*w + 104 + (((6*q + 10)*q + 18)*m + 6 + (5 + (9*m + 3*(m*m) + 10 + ((18*m + 9)*(m+2) + 4))))
  dec + ((cost*(40*(w+1)) + (7*sizePoly + 3)) + (2*(m + dec) + 2 + 7))

theorem size_eval (m : ℕ) : sizePoly.eval m = sizeBound m := rfl
theorem clock_eval (m : ℕ) : clockPoly.eval m = clock m := rfl

/-- One multitape machine maps every bit list x to `translate x` within a
polynomial of degree six, and x encodes a stretchable diagram exactly when
the output encodes a simple graph and threshold in MRCN. -/
theorem tape_reduction (x : List Bool) :
    ∃ s : Work Reg → Tape Cell,
      (Tapes.simulate reduction).step^[2 * (clockPoly.coeff * (x.length+1)^6)]
        ((Tapes.simulate reduction).start, load ∘ input x) = (.inr (), s) ∧
      s (.inr 2) = load (word (DenseOut.translate x)) ∧
      (DenseOut.translate x).length ≤ sizePoly.coeff * (x.length+1)^6 ∧
      (stretchLanguage x ↔ plainLanguage (DenseOut.translate x)) := by
  obtain ⟨s, run, out⟩ := reduction_runs x
  exact ⟨load ∘ s, halts _ (run.mono (clockPoly.le x.length)), congrArg load out,
    (translate_length x).trans (sizePoly.le x.length), translate_correct x⟩

end MRCN.Machines.Wire.Dense
