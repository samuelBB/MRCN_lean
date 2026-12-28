import MRCN.CubicProgram
import MRCN.ConvexVerifier

/-! # Counted tests for certificate checkers

Boolean tests as counted 0/1 programs, reading a certificate bit, and
comparing two edge ends of a listed graph. The bounds depend on the input
size only, for certificates of any length. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Split.Cert
open Finset Costed Charge Charge.Bound DenseOut StarOut Chain.Lists Incidence.Wiring Split.InputParser Split.ScorerRuntime
open PlanarOut (Data bitSize count_small)

section
variable {α : Type} {P : α → Prop} {sz : α → ℕ} {f g : α → ℕ} {p q : α → Bool}

/-- A counted Boolean test. -/
abbrev Flag (P : α → Prop) (sz : α → ℕ) (p : α → Bool) := Calc P sz fun a => (p a).toNat

def ltF (x : Calc P sz f) (y : Calc P sz g) : Flag P sz fun a => decide (f a < g a) :=
  (x.less y (.num 1) (.num 0)).cast fun a _ => by by_cases h : f a < g a <;> simp [h]

def andF (x : Flag P sz p) (y : Flag P sz q) : Flag P sz fun a => p a && q a :=
  (x.mul y).cast fun a _ => by dsimp only; cases p a <;> cases q a <;> rfl

def notF (x : Flag P sz p) : Flag P sz fun a => !p a :=
  ((Calc.num 1).sub x).cast fun a _ => by dsimp only; cases p a <;> rfl

def orF (x : Flag P sz p) (y : Flag P sz q) : Flag P sz fun a => p a || q a :=
  (notF (andF (notF x) (notF y))).cast fun a _ => by dsimp only; cases p a <;> cases q a <;> rfl

def eqF (x : Calc P sz f) (y : Calc P sz g) : Flag P sz fun a => decide (f a = g a) :=
  (andF (notF (ltF x y)) (notF (ltF y x))).cast fun a _ => by
    congr 1
    rw [Bool.eq_iff_iff]
    simp
    omega

def xorF (x : Flag P sz p) (y : Flag P sz q) : Flag P sz fun a => p a != q a :=
  (orF (andF x (notF y)) (andF y (notF x))).cast fun a _ => by dsimp only; cases p a <;> cases q a <;> rfl

/-- Read one certificate bit at a computed position. -/
def bitF (w : α → List Bool) (x : Calc P sz f) : Flag P sz fun a => (w a).getD (f a) false where
  cost a := x.cost a + walk (f a) + 1
  val := 1
  time := x.time + (x.val * (2 * Costed.width x.val + 3) + Costed.width x.val + 1) + 1
  val_le _ _ := Bool.toNat_le _
  time_le a h := Nat.add_le_add_right (Nat.add_le_add (x.time_le a h)
    (walk_le (fun _ hx => width_le x.val hx) (x.val_le a h))) 1

/-- No index up to the limit satisfies the test. -/
def noneF {n : α → ℕ} {t : α × ℕ → Bool} (m : Calc P sz n) (x : Flag (Calc.Under P n) (Calc.Size sz) t) :
    Flag P sz fun a => decide (∀ i < n a, t (a, i) = false) :=
  (ltF (Calc.sum m x) (.num 1)).cast fun a _ => by
    congr 1
    rw [decide_eq_decide, Nat.lt_one_iff, sum_eq_zero_iff]
    simp only [mem_range]
    exact forall₂_congr fun i _ => by cases t (a, i) <;> simp

/-- Every index up to the limit satisfies the test. -/
def allF {n : α → ℕ} {t : α × ℕ → Bool} (m : Calc P sz n) (x : Flag (Calc.Under P n) (Calc.Size sz) t) :
    Flag P sz fun a => decide (∀ i < n a, t (a, i) = true) :=
  (noneF m (notF x)).cast fun a _ => by simp
end

/-! ## Certificate inputs -/

abbrev Case := Data × List Bool
abbrev All (_ : Case) : Prop := True
abbrev caseSize (p : Case) : ℕ := bitSize p.1

/-- All edge ends in order. -/
def endAt (es : List (ℕ × ℕ)) (i : ℕ) : ℕ := (flat es).getD i 0

theorem end_bits (a : Data) (i : ℕ) : (endAt a.2.2 i).bits.length ≤ bitSize a := by
  have h (xs : List ℕ) (x : ℕ) (m : x ∈ xs) : x.bits.length ≤ (Incidence.Wiring.encodeFields xs).length := by
    rw [Incidence.Wiring.encodeFields_eq]
    induction xs with
    | nil => simp at m
    | cons y xs ih =>
      simp only [Split.Encoded.Input.vertexFields, Split.Encoded.Input.natField, List.length_cons,
        List.length_append, List.length_replicate]
      rcases List.mem_cons.mp m with rfl | m
      · omega
      · have := ih m; omega
  unfold endAt
  rw [List.getD_eq_getElem?_getD]
  by_cases hi : i < (flat a.2.2).length
  · rw [List.getElem?_eq_getElem hi]
    exact h _ _ (by simp [List.getElem_mem])
  · rw [List.getElem?_eq_none (not_lt.mp hi)]; simp

def mC : Calc All caseSize fun p => p.1.2.2.length := reg _ input fun p _ => count_small p.1
/-- The number of edge ends. -/
def lC : Calc All caseSize fun p => 2 * p.1.2.2.length := (Calc.num 2).mul mC

section
variable {β : Type} {P : β → Prop} {sz : β → ℕ} {f g : β → ℕ}

/-- Compare two edge ends. Only their bits are read. -/
def sameF (c : β → Case) (hs : ∀ b, P b → caseSize (c b) ≤ sz b) (x : Calc P sz f) (y : Calc P sz g) :
    Flag P sz fun b => decide (endAt (c b).1.2.2 (f b) = endAt (c b).1.2.2 (g b)) where
  cost b := x.cost b + y.cost b + (walk (f b) + walk (g b)) +
    ((endAt (c b).1.2.2 (f b)).bits.length + (endAt (c b).1.2.2 (g b)).bits.length + 1)
  val := 1
  time := x.time + y.time + ((x.val * (2 * Costed.width x.val + 3) + Costed.width x.val + 1) +
    (y.val * (2 * Costed.width y.val + 3) + Costed.width y.val + 1)) + (input + input + 1)
  val_le _ _ := Bool.toNat_le _
  time_le b h := by
    refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (x.time_le b h) (y.time_le b h)) (Nat.add_le_add
      (walk_le (fun _ hx => width_le x.val hx) (x.val_le b h))
      (walk_le (fun _ hx => width_le y.val hx) (y.val_le b h)))) ?_
    exact Nat.add_le_add_right (Nat.add_le_add ((end_bits _ _).trans (hs b h)) ((end_bits _ _).trans (hs b h))) 1
end

/-! ## Verifiers on bit strings -/

/-- A counted checker with polynomial certificates. Its cost is polynomial in
the input length for certificates of every length. -/
structure Verifier (L : List Bool → Prop) (V : List Bool → List Bool → Bool × ℕ) where
  length : Bound
  cost : Bound
  complete : ∀ x, L x → ∃ w : List Bool, w.length ≤ length.eval x.length ∧ (V x w).1 = true
  sound : ∀ x w, (V x w).1 = true → L x
  cost_le : ∀ x w, (V x w).2 ≤ cost.eval x.length

/-- Validate the graph, run a counted test, and compare a counted score with
twice the threshold. -/
def verify {t : Case → Bool} {s : Case → ℕ} (T : Flag All caseSize t) (S : Calc All caseSize s)
    (x w : List Bool) : Bool × ℕ :=
  let r := checked x
  match r.1 with
  | none => (false, r.2)
  | some (N, c, es) =>
    let a : Case := ((payloadNat N, payloadNat c, es.map unspell), w)
    let d := StarOut.add false c c
    let l := Header.leq true d.1 (s a).bits
    (t a && l.1, r.2 + T.cost a + S.cost a + d.2 + l.2 + 1)

theorem verify_iff {t : Case → Bool} {s : Case → ℕ} (T : Flag All caseSize t) (S : Calc All caseSize s)
    (x w : List Bool) : (verify T S x w).1 = true ↔ ∃ N c es, x = graphBits N c es ∧ Plain N es ∧
      t ((N, c, es), w) = true ∧ 2*c ≤ s ((N, c, es), w) := by
  have e := checked_spec x
  constructor
  · intro h
    cases hd : StarOut.decode x with
    | none => rw [hd, Option.map_none] at e; simp [verify, e] at h
    | some a =>
      obtain ⟨N, c, es⟩ := a
      rw [hd, Option.map_some] at e
      obtain ⟨hx, p⟩ := (decode_iff x N c es).mp hd
      simp only [verify, e, payloadNat_bits, unspell_all, StarOut.add_bits, Bool.and_eq_true,
        Header.leq_iff, Bool.toNat_false, Nat.add_zero] at h
      exact ⟨N, c, es, hx.symm, p, h.1, by omega⟩
  · rintro ⟨N, c, es, rfl, p, h, le⟩
    rw [(decode_iff _ N c es).mpr ⟨rfl, p⟩, Option.map_some] at e
    simp only [verify, e, payloadNat_bits, unspell_all, StarOut.add_bits, Bool.and_eq_true,
      Header.leq_iff, Bool.toNat_false, Nat.add_zero]
    exact ⟨h, by omega⟩

def verifyBound {t : Case → Bool} {s : Case → ℕ} (T : Flag All caseSize t) (S : Calc All caseSize s) : Bound :=
  (cellPoly + testPoly) + T.time + S.time + (2*cellPoly + 2) + (2*cellPoly + 1 + Costed.width S.val + 1) + 1

theorem verify_cost {t : Case → Bool} {s : Case → ℕ} (T : Flag All caseSize t) (S : Calc All caseSize s)
    (x w : List Bool) : (verify T S x w).2 ≤ (verifyBound T S).eval x.length := by
  have e := checked_spec x
  obtain ⟨cc, small⟩ := checked_cost x
  change _ ≤ (cellPoly + testPoly).eval x.length at cc
  have total : (verifyBound T S).eval x.length = (cellPoly + testPoly).eval x.length + T.time.eval x.length +
    S.time.eval x.length + (2*(6*x.length+1) + 2) + (2*(6*x.length+1) + 1 + (Costed.width S.val).eval x.length + 1) + 1 := rfl
  rw [total]
  cases hd : StarOut.decode x with
  | none => rw [hd, Option.map_none] at e; simp only [verify, e]; omega
  | some a =>
    obtain ⟨N, c, es⟩ := a
    rw [hd, Option.map_some] at e
    obtain ⟨hx, p⟩ := (decode_iff x N c es).mp hd
    obtain ⟨-, hc, -, -⟩ := small _ e
    dsimp only at hc
    have l : bitSize (N, c, es) = x.length := congrArg List.length hx
    have t1 := T.time_le ((N, c, es), w) trivial
    have t2 := S.time_le ((N, c, es), w) trivial
    have t3 := S.wide ((N, c, es), w) trivial
    have d := StarOut.add_cost false c.bits c.bits
    have b := bits_add c c
    dsimp only [caseSize] at t1 t2 t3
    rw [l] at t1 t2 t3
    simp only [verify, e, payloadNat_bits, unspell_all, StarOut.add_bits, Header.leq_charge,
      Bool.toNat_false, Nat.add_zero]
    omega
end MRCN.Split.Cert
