import MRCN.ChainCost
import MRCN.ThreeModels

/-! # The charged cubic reduction

`cubicMap` is one counted program on bit lists for Theorem 1.3. It sends a
cubic MaxCut gap to the crossing threshold on connected cubic graphs (d = 1)
or connected 2-degenerate graphs with two vertices of degree two (d = 0), in
each of the three models. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Split.Chain.Lists
open Finset Band Costed Charge Charge.Bound StarOut DenseOut Incidence.Wiring Split.InputParser Split.ScorerRuntime
open PlanarOut (Data bitSize count_small pairE getD_mem flat_map flat_flatMap)

/-- A usable source: simple, nonempty, and with no trivial excess. -/
def Fine (a : Data) : Prop :=
  Plain a.1 a.2.2 ∧ 0 < a.2.2.length ∧ a.1 ≤ 2*a.2.2.length ∧ a.2.1 ≤ a.2.2.length

section
variable {α : Type} {P : α → Prop} {sz : α → ℕ} {f g : α → ℕ}
/-- A stored number that is already known to be small. -/
def reg (f : α → ℕ) (b : Bound) (h : ∀ a, P a → f a ≤ b.eval (sz a)) : Calc P sz f where
  cost a := (f a).bits.length + 1
  val := b
  time := Costed.width b + 1
  val_le := h
  time_le a p := Nat.add_le_add_right (width_le b (h a p)) 1

/-- A stored list of numbers. -/
def regs (f : α → List ℕ) (l b : Bound) (hl : ∀ a, P a → (f a).length ≤ l.eval (sz a))
    (hb : ∀ a, P a → ∀ x ∈ f a, x ≤ b.eval (sz a)) : Emit P sz f where
  cost a := ((f a).map fun x => x.bits.length + 1).sum
  len := l
  val := b
  time := l * (Costed.width b + 1)
  len_le := hl
  val_le := hb
  time_le a p := list_le (hl a p) fun x hx => Nat.add_le_add_right (width_le b (hb a p x hx)) 1

theorem floor_sum {k X L : ℕ} (hk : 1 ≤ k) (h : X ≤ k*L) :
    (∑ i ∈ range L, if k*(i+1) < X+1 then 1 else 0) = X / k := by
  rw [← card_filter]
  have e : (range L).filter (fun i => k*(i+1) < X+1) = range (X/k) := by
    ext i
    have q : X / k ≤ L := (Nat.div_le_div_right h).trans_eq (Nat.mul_div_cancel_left L hk)
    have r := Nat.le_div_iff_mul_le (x := i+1) (y := X) hk
    rw [Nat.mul_comm] at r
    simp only [mem_filter, mem_range]
    omega
  rw [e, card_range]
end

section
variable (k d : ℕ)

def cN : Calc Fine bitSize fun a => a.1 := reg _ (2*input) fun a h => h.2.2.1.trans (Nat.mul_le_mul_left 2 (count_small a))
def cT0 : Calc Fine bitSize fun a => a.2.1 := reg _ input fun a h => h.2.2.2.trans (count_small a)
def cH : Calc Fine bitSize fun a => a.2.2.length := reg _ input fun a _ => count_small a

/-! ## The copies -/

/-- One end of source edge i, by walking the list. -/
def endAt (e : Edge → ℕ) (he : ∀ (a : Data) (c : ℕ), Fine a → c < a.2.2.length → e (a.2.2.getD c (0, 0)) < a.1) :
    Calc (Calc.Under Fine fun a => a.2.2.length) (Calc.Size bitSize) fun p => e (p.1.2.2.getD p.2 (0, 0)) where
  cost p := walk p.2 + (e (p.1.2.2.getD p.2 (0, 0))).bits.length + 1
  val := 2*input
  time := (input * (2 * Costed.width input + 3) + Costed.width input + 1) + Costed.width (2*input) + 1
  val_le p h := (he p.1 p.2 h.1 h.2).le.trans (h.1.2.2.1.trans (Nat.mul_le_mul_left 2 (count_small p.1)))
  time_le p h := Nat.add_le_add_right (Nat.add_le_add
    (walk_le (fun _ hx => width_le input hx) (h.2.le.trans (count_small p.1)))
    (width_le (2*input) ((he p.1 p.2 h.1 h.2).le.trans (h.1.2.2.1.trans (Nat.mul_le_mul_left 2 (count_small p.1)))))) 1

def cTail := endAt Prod.fst fun _ _ h hc => (h.1.1 _ (getD_mem hc)).1
def cHead := endAt Prod.snd fun _ _ h hc => (h.1.1 _ (getD_mem hc)).2

def cCopies : Calc Fine bitSize fun _ => 40*k := .num (40*k)

def copyE : Emit Fine bitSize fun a => (List.range (40*k)).flatMap fun c => (List.range a.2.2.length).flatMap fun i =>
    [c*a.1 + (a.2.2.getD i (0, 0)).1, c*a.1 + (a.2.2.getD i (0, 0)).2] :=
  let off : Calc (Calc.Under Fine fun _ => 40*k) (Calc.Size bitSize) fun p => p.2*p.1.1 := (cCopies k).idx.mul cN.up
  let tail : Calc (Calc.Under (Calc.Under Fine fun _ => 40*k) fun p => p.1.2.2.length) (Calc.Size (Calc.Size bitSize))
      fun q => (q.1.1.2.2.getD q.2 (0, 0)).1 := cTail.pull (Q := Calc.Under (Calc.Under Fine fun _ => 40*k) fun p => p.1.2.2.length)
        (sy := Calc.Size (Calc.Size bitSize)) (fun q => (q.1.1, q.2)) (fun _ h => ⟨h.1.1, h.2⟩) fun _ => rfl
  let head : Calc (Calc.Under (Calc.Under Fine fun _ => 40*k) fun p => p.1.2.2.length) (Calc.Size (Calc.Size bitSize))
      fun q => (q.1.1.2.2.getD q.2 (0, 0)).2 := cHead.pull (Q := Calc.Under (Calc.Under Fine fun _ => 40*k) fun p => p.1.2.2.length)
        (sy := Calc.Size (Calc.Size bitSize)) (fun q => (q.1.1, q.2)) (fun _ h => ⟨h.1.1, h.2⟩) fun _ => rfl
  Emit.each (cCopies k) (b := fun p => (List.range p.1.2.2.length).flatMap fun i =>
      [p.2*p.1.1 + (p.1.2.2.getD i (0, 0)).1, p.2*p.1.1 + (p.1.2.2.getD i (0, 0)).2])
    (Emit.each cH.up (b := fun q => [q.1.2*q.1.1.1 + (q.1.1.2.2.getD q.2 (0, 0)).1, q.1.2*q.1.1.1 + (q.1.1.2.2.getD q.2 (0, 0)).2])
      (pairE (off.up.add tail) (off.up.add head)))

theorem flat_getD (es : List Edge) (F : Edge → Edge) :
    flat (es.map F) = (List.range es.length).flatMap fun i => [(F (es.getD i (0, 0))).1, (F (es.getD i (0, 0))).2] := by
  have e : es.map F = (List.range es.length).map fun i => F (es.getD i (0, 0)) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      have : i < es.length := by simpa using h1
      simp [List.getD_eq_getElem?_getD, this]
  rw [e, flat_map]

theorem copy_value (a : Data) : flat (copied (40*k) a.1 a.2.2) = (List.range (40*k)).flatMap fun c =>
    (List.range a.2.2.length).flatMap fun i =>
      [c*a.1 + (a.2.2.getD i (0, 0)).1, c*a.1 + (a.2.2.getD i (0, 0)).2] := by
  unfold copied
  rw [flat_flatMap]
  exact List.flatMap_congr fun c _ => flat_getD _ _

/-! ## The connected core -/

def raw (a : Data) : Net := ⟨40*k*a.1, copied (40*k) a.1 a.2.2, 0, 0⟩
/-- Copy, subdivide the first edge, and connect. -/
def coreC (a : Data) : Net × ℕ :=
  let r := runC ((copied (40*k) a.1 a.2.2).length - 1) (start (40*k*a.1) (copied (40*k) a.1 a.2.2))
  (r.1, (copyE k).cost a + stepC (raw k a) 0 + (copied (40*k) a.1 a.2.2).length + r.2)

theorem coreC_value (a : Data) : (coreC k a).1 = net k a.1 a.2.2 := runC_value _ _

theorem copied_length (K n : ℕ) (es : List Edge) : (copied K n es).length = K*es.length := by
  simp [copied, List.length_flatMap]

theorem copied_lt {K n : ℕ} {es : List Edge} (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    ∀ e ∈ copied K n es, e.1 < K*n ∧ e.2 < K*n := by
  intro e he
  obtain ⟨c, hc, he⟩ := List.mem_flatMap.mp he
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
  have g := h f hf
  have s : c*n + n ≤ K*n := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n (List.mem_range.mp hc)
  constructor <;> dsimp only <;> omega

/-- A bound for every number and length in the run. -/
def big : Bound := fixed (200*k)*input + 5

variable {k} {a : Data} (h : Fine a)
include h

theorem verts_pos : 0 < a.1 := by
  have := h.1.1 _ (getD_mem h.2.1); omega

theorem raw_fits (hk : 1 ≤ k) : Fits (raw k a) (80*k*bitSize a + 2) := by
  have c := count_small a
  have v := h.2.2.1
  have p : 0 < 40*k*a.1 := Nat.mul_pos (by omega) (verts_pos h)
  refine ⟨?_, ?_, copied_lt h.1.1, p, p⟩
  · have : 40*k*a.1 ≤ 40*k*(2*bitSize a) := Nat.mul_le_mul_left _ (by omega)
    dsimp only [raw]; nlinarith
  · dsimp only [raw]; rw [copied_length]
    have : 40*k*a.2.2.length ≤ 40*k*bitSize a := Nat.mul_le_mul_left _ c
    nlinarith

theorem start_fits (hk : 1 ≤ k) :
    Fits (start (40*k*a.1) (copied (40*k) a.1 a.2.2)) (80*k*bitSize a + 5) := by
  have r := raw_fits h hk
  have g := getD_lt r.ends r.p 0
  have rv := r.verts
  have rc := r.count
  dsimp only [raw] at g rv rc
  refine ⟨by simp only [start]; omega, by simp only [start, List.length_append, List.length_set, List.length_cons, List.length_nil]; omega,
    ?_, by simp only [start]; omega, by simp only [start]; omega⟩
  intro e he
  simp only [start] at he ⊢
  rcases List.mem_append.mp he with he | he
  · rcases List.mem_or_eq_of_mem_set he with he | rfl
    · have := r.ends e he; dsimp only [raw] at this; omega
    · simp only; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp only <;> omega

omit h in
theorem budget (a : Data) : 80*k*bitSize a + 5 + 3*((copied (40*k) a.1 a.2.2).length - 1) ≤ (big k).eval (bitSize a) := by
  have c := Nat.mul_le_mul_left (40*k) (count_small a)
  change _ ≤ 200*k*bitSize a + 5
  rw [copied_length]
  have : 200*k*bitSize a = 80*k*bitSize a + 3*(40*k*bitSize a) := by ring
  omega

theorem net_fits (hk : 1 ≤ k) : Fits (net k a.1 a.2.2) ((big k).eval (bitSize a)) :=
  ((start_fits h hk).run _).mono (budget a)

omit h
variable (k)
def roundPoly : Bound :=
  let B := big k
  let w := Costed.width B
  let s := 2*w+3
  let W := B*s + w + 1
  let F := (B*s + W + B*((B*(4*W+1)+1) + s)) + B*W + B*s + 1
  F + (W + B*(2*w+1) + 12*s) + s + 1
def corePoly : Bound :=
  let B := big k
  let w := Costed.width B
  let s := 2*w+3
  (copyE k).time + ((B*s + w + 1) + B*(2*w+1) + 12*s) + B + (B*roundPoly k + 1)
include h
variable {k}

theorem coreC_le (hk : 1 ≤ k) : (coreC k a).2 ≤ (corePoly k).eval (bitSize a) := by
  have hw : ∀ x ≤ (big k).eval (bitSize a), x.bits.length ≤ (Costed.width (big k)).eval (bitSize a) :=
    fun _ hx => width_le (big k) hx
  have b := budget (k := k) a
  have rf := (raw_fits h hk).mono (show _ ≤ (big k).eval (bitSize a) by omega)
  have len : (copied (40*k) a.1 a.2.2).length ≤ (big k).eval (bitSize a) := rf.count
  have r := runC_le hw ((copied (40*k) a.1 a.2.2).length - 1) (by omega) _ _ (start_fits h hk) b
  have r' := r.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ ((Nat.sub_le _ 1).trans len)) 1)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ((copyE k).time_le a h) (stepC_le hw rf (Nat.zero_le _))) len) r'

omit h

/-! ## Output numbers -/

abbrev Ok (k : ℕ) (a : Data) : Prop := Fine a ∧ 1 ≤ k

def lift {f : Data → ℕ} (x : Calc Fine bitSize f) : Calc (Ok k) bitSize f := x.pull id (fun _ h => h.1) fun _ => rfl

variable (k)
abbrev core' (a : Data) : Net := net k a.1 a.2.2
def cV : Calc (Ok k) bitSize fun a => (core' k a).n := reg _ (big k) fun _ h => (net_fits h.1 h.2).verts
def cE : Calc (Ok k) bitSize fun a => (core' k a).es.length := reg _ (big k) fun _ h => (net_fits h.1 h.2).count
def cP : Calc (Ok k) bitSize fun a => (core' k a).p := reg _ (big k) fun _ h => (net_fits h.1 h.2).p.le.trans (net_fits h.1 h.2).verts
def cQ : Calc (Ok k) bitSize fun a => (core' k a).q := reg _ (big k) fun _ h => (net_fits h.1 h.2).q.le.trans (net_fits h.1 h.2).verts
def coreE : Emit (Ok k) bitSize fun a => flat (core' k a).es :=
  regs _ (2*big k) (big k) (fun a h => by rw [DenseOut.flat_length]; exact Nat.mul_le_mul_left 2 (net_fits h.1 h.2).count)
    fun a h x hx => by
      have f := net_fits h.1 h.2
      obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
      have g := f.ends e he
      have v := f.verts
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega

def fW (a : Data) : ℕ := 40*k*a.2.2.length
def cW : Calc (Ok k) bitSize (fW k) := (Calc.num (40*k)).mul (lift cH)
/-- One less than the size of a fan. -/
def fR (a : Data) : ℕ := 6*k*fW k a
def cR : Calc (Ok k) bitSize (fR k) := (Calc.num (6*k)).mul (cW k)
def cS : Calc (Ok k) bitSize fun a => fR k a + 1 := (cR k).add (.num 1)
def cX : Calc (Ok k) bitSize fun a => k*a.2.1 - a.2.2.length := ((Calc.num k).mul (lift cT0)).sub (lift cH)

def fLow (a : Data) : ℕ := ∑ i ∈ range a.2.2.length, if k*(i+1) < k*a.2.1 - a.2.2.length + 1 then 1 else 0
def cLow : Calc (Ok k) bitSize (fLow k) :=
  Calc.sum (lift cH) (b := fun p => if k*(p.2+1) < k*p.1.2.1 - p.1.2.2.length + 1 then 1 else 0)
    (((Calc.num k).mul ((lift cH).idx.add (.num 1))).less ((cX k).up.add (.num 1)) (.num 1) (.num 0))

def fCutoff (a : Data) : ℕ :=
  let t := 3*(fR k a+1) - 1
  let f := (core' k a).es.length
  let v := 40*k*fLow k a + (f - fW k a)
  Planar.Numbered.pairsOf t + t*v + Planar.Numbered.pairsOf f + 2*(f+t) + 1 + 1
def cCutoff : Calc (Ok k) bitSize (fCutoff k) :=
  let t := ((Calc.num 3).mul (cS k)).sub (.num 1)
  let f := cE k
  let v := ((Calc.num (40*k)).mul (cLow k)).add (f.sub (cW k))
  let x := ((PlanarOut.pairsC t).add (t.mul v)).add (PlanarOut.pairsC f)
  ((x.add ((Calc.num 2).mul (f.add t))).add (.num 1)).add (.num 1)

def fOut (a : Data) : ℕ := if k*a.2.1 < a.2.2.length then 0 else fCutoff k a
def cOut : Calc (Ok k) bitSize (fOut k) :=
  ((Calc.num k).mul (lift cT0)).less (lift cH) (.num 0) (cCutoff k)

/-! ## Output edges -/

def wrap (s x : ℕ) : ℕ := if x < s then x else x - s
def bandHead (a : Data) : List ℕ :=
  let n := (core' k a).n
  let s := fR k a + 1
  [n, n+s+1] ++ [n, n+s+2]
def bandHeadE : Emit (Ok k) bitSize (bandHead k) :=
  let n := cV k
  let m := n.add (cS k)
  (pairE n (m.add (.num 1))).append (pairE n (m.add (.num 2)))

def bandRow (p : Data × ℕ) : List ℕ :=
  let n := (core' k p.1).n
  let s := fR k p.1 + 1
  let t := p.2+1
  [n+t, n+s+t] ++ ([n+t, n+s+wrap s (t+1)] ++ [n+t, n+s+wrap s (t+2)])
def bandRowE : Emit (Calc.Under (Ok k) (fR k)) (Calc.Size bitSize) (bandRow k) :=
  let n := (cV k).up
  let s := (cS k).up
  let t := (cR k).idx.add (.num 1)
  let m := n.add s
  let w1 : Calc (Calc.Under (Ok k) (fR k)) (Calc.Size bitSize) fun p => wrap (fR k p.1 + 1) (p.2+1+1) :=
    (t.add (.num 1)).less s (t.add (.num 1)) ((t.add (.num 1)).sub s)
  let w2 : Calc (Calc.Under (Ok k) (fR k)) (Calc.Size bitSize) fun p => wrap (fR k p.1 + 1) (p.2+1+2) :=
    (t.add (.num 2)).less s (t.add (.num 2)) ((t.add (.num 2)).sub s)
  (pairE (n.add t) (m.add t)).append ((pairE (n.add t) (m.add w1)).append (pairE (n.add t) (m.add w2)))

def bandE : Emit (Ok k) bitSize fun a => (List.range (fR k a)).flatMap fun t => bandRow k (a, t) :=
  Emit.each (cR k) (bandRowE k)

def lastE : Emit (Ok k) bitSize fun a => (List.range d).flatMap fun _ => [(core' k a).q, (core' k a).n + (fR k a + 1)] :=
  Emit.each (.num d) (b := fun p => [(core' k p.1).q, (core' k p.1).n + (fR k p.1 + 1)])
    (pairE (cQ k).up ((cV k).up.add (cS k).up))

def outFields (a : Data) : List ℕ :=
  [(core' k a).n + 2*(fR k a + 1)] ++ ([fOut k a] ++ (flat (core' k a).es ++ (bandHead k a ++
    (((List.range (fR k a)).flatMap fun t => bandRow k (a, t)) ++ ([(core' k a).p, (core' k a).n] ++
      (List.range d).flatMap fun _ => [(core' k a).q, (core' k a).n + (fR k a + 1)])))))

def cFields : Emit (Ok k) bitSize (outFields k d) :=
  (Emit.one ((cV k).add ((Calc.num 2).mul (cS k)))).append ((Emit.one (cOut k)).append ((coreE k).append
    ((bandHeadE k).append ((bandE k).append ((pairE (cP k) (cV k)).append (lastE k d))))))

/-! ## Agreement with the list construction -/

theorem blocks_eq (a : Data) : blocks k (wide k a.2.2) = fR k a + 1 := rfl

theorem wrap_eq {s x : ℕ} (h : x < 2*s) : wrap s x = x % s := by
  unfold wrap
  split
  · rename_i l; exact (Nat.mod_eq_of_lt l).symm
  · rename_i l
    rw [Nat.mod_eq_sub_mod (not_lt.mp l), Nat.mod_eq_of_lt (by omega)]

theorem band_flat (a : Data) (hs : 2 ≤ fR k a) : flat (band (core' k a).n (fR k a + 1)) =
    bandHead k a ++ (List.range (fR k a)).flatMap fun t => bandRow k (a, t) := by
  unfold band
  rw [flat_flatMap, List.range_succ_eq_map (n := fR k a), List.flatMap_cons, List.flatMap_map]
  congr 1
  · have a1 : 1 % (fR k a + 1) = 1 := Nat.mod_eq_of_lt (by omega)
    have a2 : 2 % (fR k a + 1) = 2 := Nat.mod_eq_of_lt (by omega)
    simp [show List.range 3 = [0, 1, 2] from rfl, bandHead, flat, a1, a2]
  · refine List.flatMap_congr fun t ht => ?_
    have ht := List.mem_range.mp ht
    have b0 : (t+1) % (fR k a + 1) = t+1 := Nat.mod_eq_of_lt (by omega)
    have b1 := wrap_eq (s := fR k a + 1) (x := t+1+1) (by omega)
    have b2 := wrap_eq (s := fR k a + 1) (x := t+1+2) (by omega)
    simp only [bandRow, b1, b2]
    simp [show List.range 3 = [0, 1, 2] from rfl, flat, b0]

variable {k d}
theorem low_eq (hk : 1 ≤ k) (h : Fine a) : fLow k a = lowCut k a.2.2 a.2.1 :=
  floor_sum hk ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left k h.2.2.2))

theorem out_eq (hk : 1 ≤ k) (h : Fine a) : fOut k a = outCut k a.1 a.2.2 a.2.1 := by
  unfold fOut outCut
  split
  · rfl
  · unfold fCutoff threshold cutoff Band.width
    rw [low_eq hk h, blocks_eq]
    simp only [Planar.Numbered.pairsOf, choose2]
    rfl

theorem fields_value (hk : 1 ≤ k) (h : Fine a) : encodeFields (outFields k d a) =
    graphBits (outN k a.1 a.2.2) (outCut k a.1 a.2.2 a.2.1) (outEdges k a.1 a.2.2 d) := by
  have r : 2 ≤ fR k a := by
    have : 1 ≤ 40*k*a.2.2.length := Nat.mul_pos (by omega) h.2.1
    have := Nat.mul_le_mul (show 6 ≤ 6*k by omega) this
    unfold fR fW; omega
  unfold graphBits outFields outEdges finish outN
  rw [blocks_eq, ← out_eq hk h, DenseOut.flat_append, DenseOut.flat_append, band_flat k a r]
  have last : flat (List.replicate d ((core' k a).q, (core' k a).n + (fR k a + 1))) =
      (List.range d).flatMap fun _ => [(core' k a).q, (core' k a).n + (fR k a + 1)] := by
    rw [← flat_map, List.map_const']; simp
  rw [DenseOut.flat_cons, last]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

end

/-! ## The program -/

def guard (N c : Field) (es : List StarOut.Edge) : Bool × ℕ :=
  let m := Header.countUp es.length
  let t := StarOut.add false m.1 m.1
  let a := Header.leq true N t.1
  let b := Header.leq true c m.1
  (!es.isEmpty && a.1 && b.1, m.2 + t.2 + a.2 + b.2 + 1)

theorem guard_spec (n c : ℕ) (es : List (ℕ × ℕ)) :
    (guard n.bits c.bits (es.map spell)).1 = true ↔ 0 < es.length ∧ n ≤ 2*es.length ∧ c ≤ es.length := by
  simp only [guard, Header.countUp_bits, List.length_map, StarOut.add_bits, Bool.and_eq_true, Header.leq_iff,
    payloadNat_bits, List.isEmpty_map, Bool.not_eq_true', List.isEmpty_eq_false_iff, ← List.length_pos_iff, and_assoc]
  simp [two_mul]

def program (k d : ℕ) : Charge.Map := fun x =>
  let r := checked x
  match r.1 with
  | none => (noBits, r.2 + noBits.length)
  | some (N, c, es) =>
    let g := guard N c es
    let a : Data := (payloadNat N, payloadNat c, es.map unspell)
    if g.1 then ((emitOrder (outFields k d a)).1, r.2 + g.2 + (coreC k a).2 + (cFields k d).total a)
    else (noBits, r.2 + g.2 + noBits.length)

theorem unspell_all (es : List (ℕ × ℕ)) : (es.map spell).map unspell = es := by
  rw [List.map_map]
  refine (List.map_congr_left fun e _ => ?_).trans (List.map_id es)
  simp [unspell, spell, payloadNat_bits]

theorem program_fine {k d : ℕ} (hk : 1 ≤ k) {a : Data} (h : Fine a) :
    (program k d (graphBits a.1 a.2.1 a.2.2)).1 =
      graphBits (outN k a.1 a.2.2) (outCut k a.1 a.2.2 a.2.1) (outEdges k a.1 a.2.2 d) := by
  have e := checked_spec (graphBits a.1 a.2.1 a.2.2)
  rw [(decode_iff _ a.1 a.2.1 a.2.2).mpr ⟨rfl, h.1⟩, Option.map_some] at e
  simp only [program, e, (guard_spec a.1 a.2.1 a.2.2).mpr h.2, if_true, payloadNat_bits, unspell_all]
  rw [emitOrder_value, ← encodeFields_eq, ← fields_value hk h]

theorem program_other {k d : ℕ} {a : Data} (p : Plain a.1 a.2.2) (h : ¬Fine a) :
    (program k d (graphBits a.1 a.2.1 a.2.2)).1 = noBits := by
  have e := checked_spec (graphBits a.1 a.2.1 a.2.2)
  rw [(decode_iff _ a.1 a.2.1 a.2.2).mpr ⟨rfl, p⟩, Option.map_some] at e
  have g : (guard a.1.bits a.2.1.bits (a.2.2.map spell)).1 ≠ true := fun g =>
    h ⟨p, (guard_spec a.1 a.2.1 a.2.2).mp g⟩
  simp only [program, e, if_neg g]

/-! ## The gap problem -/

def cutYes (x : List Bool) : Prop := ∃ n c es, ∃ h : Plain n es, (∀ v, degree (table n es h.1) v = 3) ∧
  0 < es.length ∧ x = graphBits n c es ∧ c ≤ mc (table n es h.1)
/-- The maximum cut misses c by at least a 1/k fraction of all edges. -/
def cutNo (k : ℕ) (x : List Bool) : Prop := ∃ n c es, ∃ h : Plain n es, (∀ v, degree (table n es h.1) v = 3) ∧
  0 < es.length ∧ x = graphBits n c es ∧ k * mc (table n es h.1) + es.length ≤ k*c
/-- The crossing threshold on the two classes of Theorem 1.3: connected cubic
graphs (d = 1), and connected 2-degenerate graphs with exactly two vertices of
degree two and all others of degree three (d = 0). -/
def cubicCross (κ : Kind) (d : ℕ) (y : List Bool) : Prop := ∃ N K es, ∃ h : Plain N es,
  (d = 1 → ConnectedCubic (table N es h.1)) ∧ (d = 0 → TwoShort (table N es h.1)) ∧
  y = graphBits N K es ∧ K ≤ κ.best (table N es h.1)

/-- The second output has exactly two vertices of degree two. -/
theorem short_list {k n : ℕ} {es : List (ℕ × ℕ)} (g : Plain n es) (cub : ∀ v, degree (table n es g.1) v = 3)
    (pos : 0 < es.length) (hk : 1 ≤ k) (h : Plain (outN k n es) (outEdges k n es 0)) :
    TwoShort (table _ _ h.1) := by
  have hm : 40*k ≤ wide k es := Nat.le_mul_of_pos_right _ pos
  obtain ⟨lt, ⟨M⟩⟩ := out_numbering g.1 pos hk 0 hm
  obtain ⟨a, b, -⟩ := preprocessOn (src (k := k) g.1) (fst0 pos hk) (ord k es)
    (order_mem fun _ => List.mem_finRange _) (by rw [order_length]; simp) (copies_simple _ _ (table_simple g))
    (fun a => (copies_degree _ _ a).trans (cub a.2))
  let A := state g.1 pos hk
  have s := (structure_both A.edges (params hk hm).1 A.p A.q a.simple b a.ends).2
  obtain ⟨x, y, ne, hx, hy, r⟩ := two_short_of_ends Sum.inl_ne_inr s.2.2.1
  have l : linked (table _ _ h.1) := same_linked M s.2.1
  have dx : degree (table _ _ h.1) (M.vertex x) = 2 := (same_degree M x).trans hx
  have dy : degree (table _ _ h.1) (M.vertex y) = 2 := (same_degree M y).trans hy
  have rest : ∀ z, z ≠ M.vertex x → z ≠ M.vertex y → degree (table _ _ h.1) z = 3 := by
    intro z zx zy
    obtain ⟨z, rfl⟩ := M.vertex.surjective z
    exact (same_degree M z).trans (r z (fun e => zx (e ▸ rfl)) fun e => zy (e ▸ rfl))
  refine ⟨table_simple h, l, ⟨_, _, M.vertex.injective.ne ne, dx, dy, rest⟩, degenerate _ l (fun z => ?_) ⟨_, by rw [dx]; decide⟩⟩
  by_cases zx : z = M.vertex x
  · subst zx; omega
  · by_cases zy : z = M.vertex y
    · subst zy; omega
    · exact (rest z zx zy).le

theorem cubic_small {n : ℕ} {es : List (ℕ × ℕ)} (h : Plain n es) (cub : ∀ v, degree (table n es h.1) v = 3) :
    n ≤ 2*es.length := by
  simpa using nodes_bound (table n es h.1) fun v => by rw [cub v]; decide

theorem mc_small {n : ℕ} {es : List (ℕ × ℕ)} (h : Plain n es) : mc (table n es h.1) ≤ es.length := by
  obtain ⟨u, e⟩ := best (table n es h.1)
  rw [← e]; simpa using cut_le (table n es h.1) u

theorem yes_correct {k d : ℕ} (hk : 1 ≤ k) (hd : d ≤ 1) (κ : Kind) {x : List Bool} (h : cutYes x) :
    cubicCross κ d (program k d x).1 := by
  obtain ⟨n, c, es, g, cub, pos, rfl, le⟩ := h
  rw [program_fine hk (a := (n, c, es)) ⟨g, pos, cubic_small g cub, le.trans (mc_small g)⟩]
  obtain ⟨p, l, -, t, r⟩ := cubic_list g cub pos hk c d hd
  refine ⟨_, _, _, p, fun e => ⟨table_simple p, l, t e⟩, fun e => ?_, rfl, (r κ).1 le⟩
  subst e
  exact short_list g cub pos hk p

theorem no_correct {k d : ℕ} (hk : 1 ≤ k) (hd : d ≤ 1) (κ : Kind) {x : List Bool} (h : cutNo k x) :
    ¬crossLanguage κ (program k d x).1 := by
  obtain ⟨n, c, es, g, cub, pos, rfl, le⟩ := h
  by_cases small : c ≤ es.length
  · rw [program_fine hk (a := (n, c, es)) ⟨g, pos, cubic_small g cub, small⟩]
    obtain ⟨p, -, -, -, r⟩ := cubic_list g cub pos hk c d hd
    rintro ⟨N, K, es', q, e, t⟩
    obtain ⟨rfl, rfl, rfl⟩ := graphBits_injective e
    exact absurd t (not_le.mpr ((r κ).2 le))
  · rw [program_other (a := (n, c, es)) g fun h => small h.2.2.2]
    exact no_instance κ

/-! ## Polynomial bounds -/

def sizeBound (k d : ℕ) : Bound := (cFields k d).size + 7
def costBound (k d : ℕ) : Bound :=
  (cellPoly + testPoly) + (7*cellPoly + 5) + corePoly k + ((cFields k d).time + 3*(cFields k d).size) + 7

theorem guard_cost {N c : Field} {es : List StarOut.Edge} {V : ℕ} (hN : N.length ≤ V) (hc : c.length ≤ V)
    (he : es.length ≤ V) : (guard N c es).2 ≤ 7*V + 5 := by
  have m := Header.countUp_charge es.length
  have b := Header.bits_length_le es.length
  have b2 := Header.bits_length_le (es.length + es.length)
  have t := StarOut.add_cost false es.length.bits es.length.bits
  simp only [guard, Header.countUp_bits, Header.leq_charge, StarOut.add_bits]
  simp only [Bool.toNat_false, Nat.add_zero] at *
  omega

theorem program_bounds {k : ℕ} (hk : 1 ≤ k) (d : ℕ) (x : List Bool) :
    (program k d x).1.length ≤ (sizeBound k d).eval x.length ∧
    (program k d x).2 ≤ (costBound k d).eval x.length := by
  have e := checked_spec x
  obtain ⟨cc, small⟩ := checked_cost x
  change _ ≤ (cellPoly + testPoly).eval x.length at cc
  have sz : (sizeBound k d).eval x.length = (cFields k d).size.eval x.length + 7 := rfl
  have ct : (costBound k d).eval x.length = (cellPoly + testPoly).eval x.length + (7*(6*x.length+1) + 5) +
    (corePoly k).eval x.length + ((cFields k d).time + 3*(cFields k d).size).eval x.length + 7 := rfl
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
      have s1 := (cFields k d).size_le (n, c, es) ⟨f, hk⟩
      have s2 := (cFields k d).total_le (n, c, es) ⟨f, hk⟩
      have s3 := coreC_le f hk
      rw [l] at s1 s2 s3
      simp only [payloadNat_bits, unspell_all]
      rw [emitOrder_value, ← encodeFields_eq]
      exact ⟨by omega, by dsimp only at g ⊢; omega⟩
    · simp only [no_length]
      exact ⟨by omega, by dsimp only at g ⊢; omega⟩

/-! ## The packaged reduction -/

/-- A charged reduction from a gap problem to a language. -/
structure GapReduction (Yes No Q : List Bool → Prop) (f : Charge.Map) where
  size : Bound
  cost : Bound
  yes : ∀ x, Yes x → Q (f x).1
  no : ∀ x, No x → ¬Q (f x).1
  length_le : ∀ x, (f x).1.length ≤ size.eval x.length
  cost_le : ∀ x, (f x).2 ≤ cost.eval x.length

theorem cubic_cross {κ : Kind} {d : ℕ} {y : List Bool} (h : cubicCross κ d y) : crossLanguage κ y := by
  obtain ⟨N, K, es, p, -, -, e, le⟩ := h
  exact ⟨N, K, es, p, e, le⟩

/-- Theorem 1.3 on bit lists. One program for each k and d serves the convex,
straight and pseudolinear models. -/
def cubicMap {k d : ℕ} (hk : 1 ≤ k) (hd : d ≤ 1) (κ : Kind) :
    GapReduction cutYes (cutNo k) (cubicCross κ d) (program k d) where
  size := sizeBound k d
  cost := costBound k d
  yes _ h := yes_correct hk hd κ h
  no _ h t := no_correct hk hd κ h (cubic_cross t)
  length_le x := (program_bounds hk d x).1
  cost_le x := (program_bounds hk d x).2

/-- For fixed k, output length and declared cost are polynomial. -/
theorem cubic_polynomial {k : ℕ} (hk : 1 ≤ k) (d : ℕ) : ∃ c e : ℕ, ∀ x : List Bool,
    (program k d x).1.length ≤ c * (x.length+1)^e ∧ (program k d x).2 ≤ c * (x.length+1)^e := by
  refine ⟨(sizeBound k d).coeff + (costBound k d).coeff, (sizeBound k d).degree + (costBound k d).degree,
    fun x => ⟨?_, ?_⟩⟩
  · exact ((program_bounds hk d x).1.trans ((sizeBound k d).le _)).trans (Nat.mul_le_mul (Nat.le_add_right _ _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right _ _)))
  · exact ((program_bounds hk d x).2.trans ((costBound k d).le _)).trans (Nat.mul_le_mul (Nat.le_add_left _ _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left _ _)))

end MRCN.Split.Chain.Lists
