import MRCN.CubicProgram

/-! # The exact cubic reduction

Theorem 1.3 needs two different source problems. The gap program of
`CubicProgram` has a fixed gap parameter k. Here k is the number of source
edges, so the reduction decides the exact cut threshold on simple cubic
graphs, with no gap assumption. The program also checks that its input is
cubic. It is therefore an ordinary many-one reduction, correct on every bit
list, with polynomial output length and polynomial declared cost. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Split.Chain.Lists.Exact
open Finset Band Costed Charge Charge.Bound StarOut DenseOut Incidence.Wiring Split.InputParser Split.ScorerRuntime
open PlanarOut (Data bitSize count_small pairE getD_mem)

/-- The gap parameter of an input: one edge is a gap of 1/k. -/
abbrev scale (a : Data) : ℕ := a.2.2.length

/-! ## Bounds that no longer depend on k -/

def big : Bound := fixed 200*input*input + 5

theorem big_le (a : Data) : (Lists.big (scale a)).eval (bitSize a) ≤ big.eval (bitSize a) := by
  change 200*a.2.2.length*bitSize a + 5 ≤ 200*bitSize a*bitSize a + 5
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (count_small a))) 5

theorem fits {a : Data} (h : Fine a) : Fits (net (scale a) a.1 a.2.2) (big.eval (bitSize a)) :=
  (net_fits h h.2.1).mono (big_le a)

def cCopies : Calc Fine bitSize fun a => 40*scale a := (Calc.num 40).mul cH

def copyE : Emit Fine bitSize fun a => (List.range (40*scale a)).flatMap fun c =>
    (List.range a.2.2.length).flatMap fun i =>
      [c*a.1 + (a.2.2.getD i (0, 0)).1, c*a.1 + (a.2.2.getD i (0, 0)).2] :=
  let off : Calc (Calc.Under Fine fun a => 40*scale a) (Calc.Size bitSize) fun p => p.2*p.1.1 := cCopies.idx.mul cN.up
  let tail : Calc (Calc.Under (Calc.Under Fine fun a => 40*scale a) fun p => p.1.2.2.length) (Calc.Size (Calc.Size bitSize))
      fun q => (q.1.1.2.2.getD q.2 (0, 0)).1 := cTail.pull (Q := Calc.Under (Calc.Under Fine fun a => 40*scale a) fun p => p.1.2.2.length)
        (sy := Calc.Size (Calc.Size bitSize)) (fun q => (q.1.1, q.2)) (fun _ h => ⟨h.1.1, h.2⟩) fun _ => rfl
  let head : Calc (Calc.Under (Calc.Under Fine fun a => 40*scale a) fun p => p.1.2.2.length) (Calc.Size (Calc.Size bitSize))
      fun q => (q.1.1.2.2.getD q.2 (0, 0)).2 := cHead.pull (Q := Calc.Under (Calc.Under Fine fun a => 40*scale a) fun p => p.1.2.2.length)
        (sy := Calc.Size (Calc.Size bitSize)) (fun q => (q.1.1, q.2)) (fun _ h => ⟨h.1.1, h.2⟩) fun _ => rfl
  Emit.each cCopies (b := fun p => (List.range p.1.2.2.length).flatMap fun i =>
      [p.2*p.1.1 + (p.1.2.2.getD i (0, 0)).1, p.2*p.1.1 + (p.1.2.2.getD i (0, 0)).2])
    (Emit.each cH.up (b := fun q => [q.1.2*q.1.1.1 + (q.1.1.2.2.getD q.2 (0, 0)).1, q.1.2*q.1.1.1 + (q.1.1.2.2.getD q.2 (0, 0)).2])
      (pairE (off.up.add tail) (off.up.add head)))

/-- Copy, subdivide the first edge, and connect. -/
def coreC (a : Data) : Net × ℕ :=
  let es := copied (40*scale a) a.1 a.2.2
  let r := runC (es.length - 1) (start (40*scale a*a.1) es)
  (r.1, copyE.cost a + stepC (raw (scale a) a) 0 + es.length + r.2)

theorem coreC_value (a : Data) : (coreC a).1 = net (scale a) a.1 a.2.2 := runC_value _ _

def roundPoly : Bound :=
  let B := big
  let w := Costed.width B
  let s := 2*w+3
  let W := B*s + w + 1
  let F := (B*s + W + B*((B*(4*W+1)+1) + s)) + B*W + B*s + 1
  F + (W + B*(2*w+1) + 12*s) + s + 1
def corePoly : Bound :=
  let B := big
  let w := Costed.width B
  let s := 2*w+3
  copyE.time + ((B*s + w + 1) + B*(2*w+1) + 12*s) + B + (B*roundPoly + 1)

theorem coreC_le {a : Data} (h : Fine a) : (coreC a).2 ≤ corePoly.eval (bitSize a) := by
  have hk : 1 ≤ scale a := h.2.1
  have hw : ∀ x ≤ big.eval (bitSize a), x.bits.length ≤ (Costed.width big).eval (bitSize a) :=
    fun _ hx => width_le big hx
  have b := (budget (k := scale a) a).trans (big_le a)
  have rf := (raw_fits h hk).mono (show _ ≤ big.eval (bitSize a) by omega)
  have len : (copied (40*scale a) a.1 a.2.2).length ≤ big.eval (bitSize a) := rf.count
  have r := runC_le hw ((copied (40*scale a) a.1 a.2.2).length - 1) (by omega) _ _ (start_fits h hk) b
  have r' := r.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ ((Nat.sub_le _ 1).trans len)) 1)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (copyE.time_le a h) (stepC_le hw rf (Nat.zero_le _))) len) r'

/-! ## Output numbers -/

abbrev core (a : Data) : Net := net (scale a) a.1 a.2.2
def cV : Calc Fine bitSize fun a => (core a).n := reg _ big fun _ h => (fits h).verts
def cE : Calc Fine bitSize fun a => (core a).es.length := reg _ big fun _ h => (fits h).count
def cP : Calc Fine bitSize fun a => (core a).p := reg _ big fun _ h => (fits h).p.le.trans (fits h).verts
def cQ : Calc Fine bitSize fun a => (core a).q := reg _ big fun _ h => (fits h).q.le.trans (fits h).verts
def coreE : Emit Fine bitSize fun a => flat (core a).es :=
  regs _ (2*big) big (fun a h => by rw [DenseOut.flat_length]; exact Nat.mul_le_mul_left 2 (fits h).count)
    fun a h x hx => by
      have f := fits h
      obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
      have g := f.ends e he
      have v := f.verts
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega

def cW : Calc Fine bitSize fun a => fW (scale a) a := cCopies.mul cH
def cR : Calc Fine bitSize fun a => fR (scale a) a := ((Calc.num 6).mul cH).mul cW
def cS : Calc Fine bitSize fun a => fR (scale a) a + 1 := cR.add (.num 1)
def cX : Calc Fine bitSize fun a => scale a*a.2.1 - a.2.2.length := (cH.mul cT0).sub cH
def cLow : Calc Fine bitSize fun a => fLow (scale a) a :=
  Calc.sum cH (b := fun p => if scale p.1*(p.2+1) < scale p.1*p.1.2.1 - p.1.2.2.length + 1 then 1 else 0)
    ((cH.up.mul (cH.idx.add (.num 1))).less (cX.up.add (.num 1)) (.num 1) (.num 0))
def cCutoff : Calc Fine bitSize fun a => fCutoff (scale a) a :=
  let t := ((Calc.num 3).mul cS).sub (.num 1)
  let v := (cCopies.mul cLow).add (cE.sub cW)
  let x := ((PlanarOut.pairsC t).add (t.mul v)).add (PlanarOut.pairsC cE)
  ((x.add ((Calc.num 2).mul (cE.add t))).add (.num 1)).add (.num 1)
def cOut : Calc Fine bitSize fun a => fOut (scale a) a := (cH.mul cT0).less cH (.num 0) cCutoff

/-! ## Output edges -/

def bandHeadE : Emit Fine bitSize fun a => bandHead (scale a) a :=
  let m := cV.add cS
  (pairE cV (m.add (.num 1))).append (pairE cV (m.add (.num 2)))

def bandRowE : Emit (Calc.Under Fine fun a => fR (scale a) a) (Calc.Size bitSize) fun p => bandRow (scale p.1) p :=
  let n := cV.up
  let s := cS.up
  let t := cR.idx.add (.num 1)
  let m := n.add s
  let w1 : Calc (Calc.Under Fine fun a => fR (scale a) a) (Calc.Size bitSize) fun p => wrap (fR (scale p.1) p.1 + 1) (p.2+1+1) :=
    (t.add (.num 1)).less s (t.add (.num 1)) ((t.add (.num 1)).sub s)
  let w2 : Calc (Calc.Under Fine fun a => fR (scale a) a) (Calc.Size bitSize) fun p => wrap (fR (scale p.1) p.1 + 1) (p.2+1+2) :=
    (t.add (.num 2)).less s (t.add (.num 2)) ((t.add (.num 2)).sub s)
  (pairE (n.add t) (m.add t)).append ((pairE (n.add t) (m.add w1)).append (pairE (n.add t) (m.add w2)))

def bandE : Emit Fine bitSize fun a => (List.range (fR (scale a) a)).flatMap fun t => bandRow (scale a) (a, t) :=
  Emit.each cR bandRowE

variable (d : ℕ)
def lastE : Emit Fine bitSize fun a => (List.range d).flatMap fun _ => [(core a).q, (core a).n + (fR (scale a) a + 1)] :=
  Emit.each (.num d) (b := fun p => [(core p.1).q, (core p.1).n + (fR (scale p.1) p.1 + 1)])
    (pairE cQ.up (cV.up.add cS.up))

def cFields : Emit Fine bitSize fun a => outFields (scale a) d a :=
  (Emit.one (cV.add ((Calc.num 2).mul cS))).append ((Emit.one cOut).append (coreE.append
    (bandHeadE.append (bandE.append ((pairE cP cV).append (lastE d))))))

/-! ## The degree check -/

section
variable {α : Type} {P : α → Prop} {sz f g : α → ℕ}
/-- One if two numbers are equal and zero otherwise. -/
def same (x : Calc P sz f) (y : Calc P sz g) : Calc P sz fun a => if f a = g a then 1 else 0 :=
  (x.less y (.num 0) (y.less x (.num 0) (.num 1))).cast fun a _ => by split_ifs <;> omega
end

/-- Edge ends at vertex v. -/
def ends (p : Data × ℕ) : ℕ := ∑ i ∈ range p.1.2.2.length,
  ((if (p.1.2.2.getD i (0, 0)).1 = p.2 then 1 else 0) + if (p.1.2.2.getD i (0, 0)).2 = p.2 then 1 else 0)

abbrev AtVertex := Calc.Under Fine fun a => a.1
def cEnds : Calc AtVertex (Calc.Size bitSize) ends :=
  let tail : Calc (Calc.Under AtVertex fun p => p.1.2.2.length) (Calc.Size (Calc.Size bitSize))
      fun q => (q.1.1.2.2.getD q.2 (0, 0)).1 := cTail.pull (Q := Calc.Under AtVertex fun p => p.1.2.2.length)
        (sy := Calc.Size (Calc.Size bitSize)) (fun q => (q.1.1, q.2)) (fun _ h => ⟨h.1.1, h.2⟩) fun _ => rfl
  let head : Calc (Calc.Under AtVertex fun p => p.1.2.2.length) (Calc.Size (Calc.Size bitSize))
      fun q => (q.1.1.2.2.getD q.2 (0, 0)).2 := cHead.pull (Q := Calc.Under AtVertex fun p => p.1.2.2.length)
        (sy := Calc.Size (Calc.Size bitSize)) (fun q => (q.1.1, q.2)) (fun _ h => ⟨h.1.1, h.2⟩) fun _ => rfl
  Calc.sum cH.up (b := fun q => (if (q.1.1.2.2.getD q.2 (0, 0)).1 = q.1.2 then 1 else 0) +
      if (q.1.1.2.2.getD q.2 (0, 0)).2 = q.1.2 then 1 else 0)
    ((same tail cN.idx.up).add (same head cN.idx.up))

/-- Number of vertices of degree three. -/
def good (a : Data) : ℕ := ∑ v ∈ range a.1, if ends (a, v) = 3 then 1 else 0
def cGood : Calc Fine bitSize good := Calc.sum cN (b := fun p => if ends p = 3 then 1 else 0) (same cEnds (.num 3))
/-- One exactly for cubic inputs. -/
def cCubic : Calc Fine bitSize fun a => if good a = a.1 then 1 else 0 := same cGood cN

theorem ends_degree {n : ℕ} {es : List (ℕ × ℕ)} (h : Plain n es) (c : ℕ) (v : Fin n) :
    ends ((n, c, es), v.val) = degree (table n es h.1) v := by
  unfold ends degree
  rw [← Fin.sum_univ_eq_sum_range (fun i => (if (es.getD i (0, 0)).1 = v.val then 1 else 0) +
    if (es.getD i (0, 0)).2 = v.val then 1 else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ne := h.2.1 _ (List.getElem_mem i.isLt)
  have e : es.getD i.val (0, 0) = es[i.val] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt]; rfl
  rw [e]
  by_cases p : es[i.val].1 = v.val <;> by_cases q : es[i.val].2 = v.val
  · exact absurd (p.trans q.symm) ne
  all_goals simp [touches, table, Fin.ext_iff, p, q, tick]

theorem good_iff {n : ℕ} {es : List (ℕ × ℕ)} (h : Plain n es) (c : ℕ) :
    good (n, c, es) = n ↔ ∀ v, degree (table n es h.1) v = 3 := by
  unfold good
  rw [← card_filter]
  constructor
  · intro e v
    have full : (range n).filter (fun v => ends ((n, c, es), v) = 3) = range n :=
      Finset.eq_of_subset_of_card_le (filter_subset _ _) (by rw [e, card_range])
    have m := mem_range.mpr v.isLt
    rw [← full] at m
    rw [← ends_degree h c v]
    exact (mem_filter.mp m).2
  · intro cub
    rw [filter_true_of_mem fun v hv => ?_, card_range]
    exact (ends_degree h c ⟨v, mem_range.mp hv⟩).trans (cub _)

/-! ## The program -/

def program (d : ℕ) : Charge.Map := fun x =>
  let r := checked x
  match r.1 with
  | none => (noBits, r.2 + noBits.length)
  | some (N, c, es) =>
    let g := guard N c es
    let a : Data := (payloadNat N, payloadNat c, es.map unspell)
    if g.1 then
      if good a = a.1 then
        ((emitOrder (outFields (scale a) d a)).1, r.2 + g.2 + cCubic.cost a + (coreC a).2 + (cFields d).total a)
      else (noBits, r.2 + g.2 + cCubic.cost a + noBits.length)
    else (noBits, r.2 + g.2 + noBits.length)

theorem program_cubic {a : Data} (h : Fine a) (cub : ∀ v, degree (table a.1 a.2.2 h.1.1) v = 3) :
    (program d (graphBits a.1 a.2.1 a.2.2)).1 =
      graphBits (outN (scale a) a.1 a.2.2) (outCut (scale a) a.1 a.2.2 a.2.1) (outEdges (scale a) a.1 a.2.2 d) := by
  have e := checked_spec (graphBits a.1 a.2.1 a.2.2)
  rw [(decode_iff _ a.1 a.2.1 a.2.2).mpr ⟨rfl, h.1⟩, Option.map_some] at e
  simp only [program, e, (guard_spec a.1 a.2.1 a.2.2).mpr h.2, if_true, payloadNat_bits, unspell_all]
  rw [if_pos ((good_iff h.1 a.2.1).mpr cub), emitOrder_value, ← encodeFields_eq, ← fields_value h.2.1 h]

theorem program_other {a : Data} (p : Plain a.1 a.2.2)
    (h : ¬(Fine a ∧ ∀ v, degree (table a.1 a.2.2 p.1) v = 3)) :
    (program d (graphBits a.1 a.2.1 a.2.2)).1 = noBits := by
  have e := checked_spec (graphBits a.1 a.2.1 a.2.2)
  rw [(decode_iff _ a.1 a.2.1 a.2.2).mpr ⟨rfl, p⟩, Option.map_some] at e
  simp only [program, e, payloadNat_bits, unspell_all]
  split
  · rename_i g
    rw [if_neg fun t => h ⟨⟨p, (guard_spec a.1 a.2.1 a.2.2).mp g⟩, (good_iff p a.2.1).mp t⟩]
  · rfl

/-- Exact MaxCut on simple cubic graphs with at least one edge. -/
abbrev cutLanguage : List Bool → Prop := cutYes

variable {d}
/-- The reduction is exact on every bit list, for each of the three models and
both output classes. -/
theorem correct (hd : d ≤ 1) (κ : Kind) (x : List Bool) :
    (cutLanguage x → cubicCross κ d (program d x).1) ∧ (crossLanguage κ (program d x).1 → cutLanguage x) := by
  constructor
  · rintro ⟨n, c, es, g, cub, pos, rfl, le⟩
    rw [program_cubic d (a := (n, c, es)) ⟨g, pos, cubic_small g cub, le.trans (mc_small g)⟩ cub]
    obtain ⟨p, l, -, t, r⟩ := cubic_list g cub pos pos c d hd
    refine ⟨_, _, _, p, fun e => ⟨table_simple p, l, t e⟩, fun e => ?_, rfl, (r κ).1 le⟩
    subst e
    exact short_list g cub pos pos p
  · intro t
    cases hx : StarOut.decode x with
    | none =>
      have e := checked_spec x
      rw [hx, Option.map_none] at e
      simp only [program, e] at t
      exact absurd t (no_instance κ)
    | some a =>
      obtain ⟨n, c, es⟩ := a
      obtain ⟨rfl, p⟩ := (decode_iff x n c es).mp hx
      by_cases h : Fine (n, c, es) ∧ ∀ v, degree (table n es p.1) v = 3
      · obtain ⟨f, cub⟩ := h
        refine ⟨n, c, es, p, cub, f.2.1, rfl, ?_⟩
        rw [program_cubic d (a := (n, c, es)) f cub] at t
        obtain ⟨q, -, -, -, r⟩ := cubic_list p cub f.2.1 f.2.1 c d hd
        obtain ⟨N, K, es', q', e, t⟩ := t
        obtain ⟨rfl, rfl, rfl⟩ := graphBits_injective e
        by_contra lt
        refine absurd t (not_le.mpr ((r κ).2 ?_))
        calc es.length * mc (table n es p.1) + es.length = es.length * (mc (table n es p.1) + 1) := by ring
          _ ≤ es.length * c := Nat.mul_le_mul_left _ (not_le.mp lt)
      · rw [program_other d (a := (n, c, es)) p h] at t
        exact absurd t (no_instance κ)

/-! ## Polynomial bounds -/

variable (d)
def sizeBound : Bound := (cFields d).size + 7
def costBound : Bound :=
  (cellPoly + testPoly) + (7*cellPoly + 5) + cCubic.time + corePoly + ((cFields d).time + 3*(cFields d).size) + 7

theorem program_bounds (x : List Bool) :
    (program d x).1.length ≤ (sizeBound d).eval x.length ∧ (program d x).2 ≤ (costBound d).eval x.length := by
  have e := checked_spec x
  obtain ⟨cc, small⟩ := checked_cost x
  change _ ≤ (cellPoly + testPoly).eval x.length at cc
  have sz : (sizeBound d).eval x.length = (cFields d).size.eval x.length + 7 := rfl
  have ct : (costBound d).eval x.length = (cellPoly + testPoly).eval x.length + (7*(6*x.length+1) + 5) +
    cCubic.time.eval x.length + corePoly.eval x.length +
    ((cFields d).time + 3*(cFields d).size).eval x.length + 7 := rfl
  rw [sz, ct]
  cases hd : StarOut.decode x with
  | none =>
    rw [hd, Option.map_none] at e
    simp only [program, e, no_length]
    omega
  | some a =>
    obtain ⟨n, c, es⟩ := a
    rw [hd, Option.map_some] at e
    obtain ⟨hx, p⟩ := (decode_iff x n c es).mp hd
    obtain ⟨hN, hc, he, -⟩ := small _ e
    have g := guard_cost hN hc he
    simp only [program, e]
    split
    · rename_i t
      have f : Fine (n, c, es) := ⟨p, (guard_spec n c es).mp t⟩
      have l : bitSize (n, c, es) = x.length := congrArg List.length hx
      have s0 := cCubic.time_le (n, c, es) f
      have s1 := (cFields d).size_le (n, c, es) f
      have s2 := (cFields d).total_le (n, c, es) f
      have s3 := coreC_le f
      rw [l] at s0 s1 s2 s3
      simp only [payloadNat_bits, unspell_all]
      split
      · rw [emitOrder_value, ← encodeFields_eq]
        exact ⟨by omega, by dsimp only at g ⊢; omega⟩
      · simp only [no_length]
        exact ⟨by omega, by dsimp only at g ⊢; omega⟩
    · simp only [no_length]
      exact ⟨by omega, by dsimp only at g ⊢; omega⟩

/-- The NP-hardness half of Theorem 1.3 on bit lists, from exact MaxCut on
simple cubic graphs. Every input that is not a yes instance is a no instance,
so this is a many-one reduction and not only a promise reduction. -/
def reduction {d : ℕ} (hd : d ≤ 1) (κ : Kind) :
    GapReduction cutLanguage (fun x => ¬cutLanguage x) (cubicCross κ d) (program d) where
  size := sizeBound d
  cost := costBound d
  yes x h := (correct hd κ x).1 h
  no x h t := h ((correct hd κ x).2 (cubic_cross t))
  length_le x := (program_bounds d x).1
  cost_le x := (program_bounds d x).2

/-- Output length and declared cost are polynomial, with no parameter left. -/
theorem polynomial : ∃ c e : ℕ, ∀ x : List Bool,
    (program d x).1.length ≤ c * (x.length+1)^e ∧ (program d x).2 ≤ c * (x.length+1)^e := by
  refine ⟨(sizeBound d).coeff + (costBound d).coeff, (sizeBound d).degree + (costBound d).degree,
    fun x => ⟨?_, ?_⟩⟩
  · exact ((program_bounds d x).1.trans ((sizeBound d).le _)).trans (Nat.mul_le_mul (Nat.le_add_right _ _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right _ _)))
  · exact ((program_bounds d x).2.trans ((costBound d).le _)).trans (Nat.mul_le_mul (Nat.le_add_left _ _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left _ _)))

end MRCN.Split.Chain.Lists.Exact
