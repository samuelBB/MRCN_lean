import MRCN.PointInsertion

/-! # Counted certificates for the pseudolinear threshold on bit strings

A certificate is a table of signs for triples of edge ends. The checker runs
once over all five-tuples of ends, tests that the table depends only on the
vertices and satisfies the order type axioms, and counts crossing pairs. A
table on the used vertices extends to all vertices by `Insert.extend`. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Split.Cert
open Finset Costed Charge Charge.Bound DenseOut StarOut Chain.Lists
open PlanarOut (Data bitSize)

/-! ## The tests -/

section
variable (E : ℕ → ℕ) (t : ℕ → ℕ → ℕ → Bool)
abbrev same (x y : ℕ) : Bool := decide (E x = E y)
def testOne (p q a b : ℕ) : Bool :=
  !same E p q || ((t p a b == t q a b) && ((t a p b == t a q b) && (t a b p == t a b q)))
def testThree (p q a : ℕ) : Bool :=
  (same E p q || (same E p a || same E q a)) || ((t q p a == !t p q a) && (t q a p == t p q a))
def testFour (p q a b : ℕ) : Bool :=
  (same E p q || (same E p a || (same E p b || (same E q a || (same E q b || same E a b))))) ||
    !((t p q a == !t p q b) && ((t p q a == t p a b) && (t p q a == !t q a b)))
def testFive (p q a b c : ℕ) : Bool :=
  (same E p q || (same E p a || (same E p b || (same E p c || (same E q a || (same E q b || (same E q c ||
    (same E a b || (same E a c || same E b c))))))))) ||
    !(((t p a b == t p q c) == (t p b c == t p q a)) && ((t p b c == t p q a) == (t p c a == t p q b)))
def testAll (p q a b c : ℕ) : Bool :=
  testOne E t p q a b && (testThree E t p q a && (testFour E t p q a b && testFive E t p q a b c))
def hitEnds (a b c d : ℕ) : Bool :=
  !(same E a b || (same E a c || (same E a d || (same E b c || (same E b d || same E c d))))) &&
    ((t c d a != t c d b) && (t a b c != t a b d))
end

def ends (p : Case) (i : ℕ) : ℕ := endAt p.1.2.2 i
def table3 (p : Case) (i j k : ℕ) : Bool :=
  p.2.getD ((i * (2 * p.1.2.2.length) + j) * (2 * p.1.2.2.length) + k) false

section
variable {β : Type} {P : β → Prop} {sz : β → ℕ} {f g h k l : β → ℕ} {p q : β → Bool}

def eqvF (x : Flag P sz p) (y : Flag P sz q) : Flag P sz fun a => p a == q a :=
  (notF (xorF x y)).cast fun a _ => by dsimp only; cases p a <;> cases q a <;> rfl

variable (c : β → Case) (hs : ∀ b, P b → caseSize (c b) ≤ sz b)
include hs

def lenF : Calc P sz fun b => 2 * (c b).1.2.2.length :=
  reg _ (2*input) fun b hb => Nat.mul_le_mul_left 2 ((PlanarOut.count_small (c b).1).trans (hs b hb))

def tableF (x : Calc P sz f) (y : Calc P sz g) (z : Calc P sz h) : Flag P sz fun b => table3 (c b) (f b) (g b) (h b) :=
  bitF (fun b => (c b).2) ((((x.mul (lenF c hs)).add y).mul (lenF c hs)).add z)

def endsF (x : Calc P sz f) (y : Calc P sz g) : Flag P sz fun b => same (ends (c b)) (f b) (g b) := sameF c hs x y

attribute [local irreducible] table3 ends

variable (x : Calc P sz f) (y : Calc P sz g) (z : Calc P sz h) (u : Calc P sz k) (v : Calc P sz l)

def oneF : Flag P sz fun b => testOne (ends (c b)) (table3 (c b)) (f b) (g b) (h b) (k b) :=
  let T {f g h : β → ℕ} (x : Calc P sz f) (y : Calc P sz g) (z : Calc P sz h) := tableF c hs x y z
  orF (notF (endsF c hs x y)) (andF (eqvF (T x z u) (T y z u)) (andF (eqvF (T z x u) (T z y u)) (eqvF (T z u x) (T z u y))))

def threeF : Flag P sz fun b => testThree (ends (c b)) (table3 (c b)) (f b) (g b) (h b) :=
  let T {f g h : β → ℕ} (x : Calc P sz f) (y : Calc P sz g) (z : Calc P sz h) := tableF c hs x y z
  let E {f g : β → ℕ} (x : Calc P sz f) (y : Calc P sz g) := endsF c hs x y
  orF (orF (E x y) (orF (E x z) (E y z))) (andF (eqvF (T y x z) (notF (T x y z))) (eqvF (T y z x) (T x y z)))

def fourF : Flag P sz fun b => testFour (ends (c b)) (table3 (c b)) (f b) (g b) (h b) (k b) :=
  let T {f g h : β → ℕ} (x : Calc P sz f) (y : Calc P sz g) (z : Calc P sz h) := tableF c hs x y z
  let E {f g : β → ℕ} (x : Calc P sz f) (y : Calc P sz g) := endsF c hs x y
  orF (orF (E x y) (orF (E x z) (orF (E x u) (orF (E y z) (orF (E y u) (E z u))))))
    (notF (andF (eqvF (T x y z) (notF (T x y u))) (andF (eqvF (T x y z) (T x z u)) (eqvF (T x y z) (notF (T y z u))))))

def fiveF : Flag P sz fun b => testFive (ends (c b)) (table3 (c b)) (f b) (g b) (h b) (k b) (l b) :=
  let T {f g h : β → ℕ} (x : Calc P sz f) (y : Calc P sz g) (z : Calc P sz h) := tableF c hs x y z
  let E {f g : β → ℕ} (x : Calc P sz f) (y : Calc P sz g) := endsF c hs x y
  let A := eqvF (T x z u) (T x y v)
  let B := eqvF (T x u v) (T x y z)
  let C := eqvF (T x v z) (T x y u)
  orF (orF (E x y) (orF (E x z) (orF (E x u) (orF (E x v) (orF (E y z) (orF (E y u) (orF (E y v)
    (orF (E z u) (orF (E z v) (E u v)))))))))) (notF (andF (eqvF A B) (eqvF B C)))

def testF : Flag P sz fun b => testAll (ends (c b)) (table3 (c b)) (f b) (g b) (h b) (k b) (l b) :=
  andF (oneF c hs x y z u) (andF (threeF c hs x y z) (andF (fourF c hs x y z u) (fiveF c hs x y z u v)))

def hitF4 : Flag P sz fun b => hitEnds (ends (c b)) (table3 (c b)) (f b) (g b) (h b) (k b) :=
  let T {f g h : β → ℕ} (x : Calc P sz f) (y : Calc P sz g) (z : Calc P sz h) := tableF c hs x y z
  let E {f g : β → ℕ} (x : Calc P sz f) (y : Calc P sz g) := endsF c hs x y
  andF (notF (orF (E x y) (orF (E x z) (orF (E x u) (orF (E y z) (orF (E y u) (E z u)))))))
    (andF (xorF (T z u x) (T z u y)) (xorF (T x y z) (T x y u)))
end

attribute [local irreducible] table3 ends testAll hitEnds

/-! ## The loops -/

abbrev Len (p : Case) : ℕ := 2 * p.1.2.2.length
abbrev P1 := Calc.Under All Len
abbrev P2 := Calc.Under P1 fun p => Len p.1
abbrev P3 := Calc.Under P2 fun p => Len p.1.1
abbrev P4 := Calc.Under P3 fun p => Len p.1.1.1
abbrev P5 := Calc.Under P4 fun p => Len p.1.1.1.1
abbrev S1 := Calc.Size caseSize
abbrev S2 := Calc.Size S1
abbrev S3 := Calc.Size S2
abbrev S4 := Calc.Size S3
abbrev S5 := Calc.Size S4

def body5 : Flag P5 S5 fun x => testAll (ends x.1.1.1.1.1) (table3 x.1.1.1.1.1) x.1.1.1.1.2 x.1.1.1.2 x.1.1.2 x.1.2 x.2 :=
  testF (P := P5) (sz := S5) (fun x => x.1.1.1.1.1) (fun _ _ => le_rfl) lC.idx.up.up.up.up lC.up.idx.up.up.up
    lC.up.up.idx.up.up lC.up.up.up.idx.up lC.up.up.up.up.idx

def order4 (x : (((Case × ℕ) × ℕ) × ℕ) × ℕ) : Bool := decide (∀ c < Len x.1.1.1.1,
  testAll (ends x.1.1.1.1) (table3 x.1.1.1.1) x.1.1.1.2 x.1.1.2 x.1.2 x.2 c = true)
def order3 (x : ((Case × ℕ) × ℕ) × ℕ) : Bool := decide (∀ b < Len x.1.1.1, order4 (x, b) = true)
def order2 (x : (Case × ℕ) × ℕ) : Bool := decide (∀ a < Len x.1.1, order3 (x, a) = true)
def order1 (x : Case × ℕ) : Bool := decide (∀ q < Len x.1, order2 (x, q) = true)
def orderAll (x : Case) : Bool := decide (∀ p < Len x, order1 (x, p) = true)

def order4F : Flag P4 S4 order4 := allF lC.up.up.up.up body5
def order3F : Flag P3 S3 order3 := allF lC.up.up.up order4F
def order2F : Flag P2 S2 order2 := allF lC.up.up order3F
def order1F : Flag P1 S1 order1 := allF lC.up order2F
def orderF : Flag All caseSize orderAll := allF lC order1F

theorem orderAll_iff (x : Case) : orderAll x = true ↔ ∀ p < Len x, ∀ q < Len x, ∀ a < Len x, ∀ b < Len x, ∀ c < Len x,
    testAll (ends x) (table3 x) p q a b c = true := by
  simp only [orderAll, order1, order2, order3, order4, decide_eq_true_eq]

def hits (x : Case) : ℕ := ∑ i ∈ range x.1.2.2.length, ∑ j ∈ range x.1.2.2.length,
  (hitEnds (ends x) (table3 x) (2*i) (2*i+1) (2*j) (2*j+1)).toNat

def hitBody : Flag Edges2 Size2 fun q =>
    hitEnds (ends q.1.1) (table3 q.1.1) (2*q.1.2) (2*q.1.2+1) (2*q.2) (2*q.2+1) :=
  let i := (Calc.num 2).mul mC.idx.up
  let j := (Calc.num 2).mul mC.up.idx
  hitF4 (P := Edges2) (sz := Size2) (fun q => q.1.1) (fun _ _ => le_rfl) i (i.add (.num 1)) j (j.add (.num 1))

def hitRow : Calc Edges1 Size1 fun p => ∑ j ∈ range p.1.1.2.2.length,
    (hitEnds (ends p.1) (table3 p.1) (2*p.2) (2*p.2+1) (2*j) (2*j+1)).toNat := Calc.sum mC.up hitBody

def hitsC : Calc All caseSize hits := Calc.sum mC hitRow
end MRCN.Split.Cert
