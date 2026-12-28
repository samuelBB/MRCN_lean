import MRCN.WireProfile
import MRCN.CrossRadial

/-! # A finite height table for a uniform XCross configuration
The n vertex columns have two extra columns for the tails. There is one
row per ordered pair, including diagonal pairs. Heights are compared only
within a column. Equal heights are allowed for concurrent wires.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace MRCN.Split.Pseudolinear.Wire
abbrev Row (n : ℕ) := Pair (Fin n)
abbrev Slot (n : ℕ) := Fin n ⊕ (Row n × Fin (n+2))
abbrev Table (n : ℕ) := Slot n → ℕ
variable {n : ℕ} (T : Table n)

def col (a : Fin n) := T (.inl a)
def ht (e : Row n) (i : ℕ) := T (.inr (e,⟨min i (n+1),by omega⟩))
def atVertex (e : Row n) (a : Fin n) := ht T e (col T a)
def y (a : Fin n) := atVertex T (a,a) a

def Valid : Prop :=
  (∀ a, 0 < col T a ∧ col T a ≤ n) ∧
  (∀ a b, col T a = col T b → a = b) ∧
  (∀ e, ∀ i < n+2, ht T (Prod.swap e) i = ht T e i) ∧
  (∀ e, atVertex T e e.1 = y T e.1) ∧
  (∀ a b c, [a,b,c].Nodup → atVertex T (a,b) c ≠ y T c) ∧
  (∀ e f, profile (n+1) (ht T e) (ht T f))

instance : Decidable (Valid T) := by
  unfold Valid
  infer_instance

def splits (e f : Row n) :=
  (atVertex T e f.1 < y T f.1 ∧ y T f.2 < atVertex T e f.2) ∨
  (y T f.1 < atVertex T e f.1 ∧ atVertex T e f.2 < y T f.2)

instance (e f : Row n) : Decidable (splits T e f) := by
  unfold splits
  infer_instance

def hit (e f : Row n) : Bool :=
  decide ([e.1,e.2,f.1,f.2].Nodup ∧ splits T e f ∧ splits T f e)

noncomputable section

def Matches (M : XCross (Fin n)) :=
  ∀ e a, (atVertex T e a < y T a ↔ M.fn e (M.pt a).1 < (M.pt a).2) ∧
    (y T a < atVertex T e a ↔ (M.pt a).2 < M.fn e (M.pt a).1)

variable {T} {M : XCross (Fin n)}

theorem Matches.opposite (h : Matches T M) (e f : Row n) :
    splits T e f ↔ M.chart.opposite e f := by
  change splits T e f ↔ ((M.pt f.1).2 - M.fn e (M.pt f.1).1) *
    ((M.pt f.2).2 - M.fn e (M.pt f.2).1) < 0
  rw [splits,mul_neg_iff,sub_pos,sub_neg,sub_pos,sub_neg,
    (h e f.1).1,(h e f.1).2,(h e f.2).1,(h e f.2).2]

theorem Matches.test (h : Matches T M) (e f : Row n) :
    hit T e f = true ↔ M.chart.crosses e f := by
  rw [hit,decide_eq_true_eq,h.opposite,h.opposite]
  have nodup : [e.1,e.2,f.1,f.2].Nodup ↔ separate e f ∧ e.1 ≠ e.2 ∧ f.1 ≠ f.2 := by
    simp [separate]
    tauto
  rw [nodup]
  exact ⟨fun ⟨⟨s,l,r⟩,w⟩ => (M.chart.crosses_iff_opposite e f l r s).mpr w,
    fun z => ⟨⟨z.1,z.2.1,z.2.2.1⟩,(M.chart.crosses_iff_opposite e f z.2.1 z.2.2.1 z.1).mp z⟩⟩

variable (T) (v : Valid T)

def build : XCross (Fin n) where
  pt a := (col T a,y T a)
  x_inj _ _ eq := v.2.1 _ _ (Nat.cast_injective (R:=ℝ) eq)
  fn e := interp (n+1) (ht T e)
  swap e := congr_interp (v.2.2.1 e)
  through e := by
    change interp (n+1) (ht T e) (col T e.1) = (y T e.1 : ℝ)
    rw [sample _ ((v.1 _).2.trans (Nat.le_succ _))]
    exact congrArg Nat.cast (v.2.2.2.1 e)
  cross e f := interpolate (v.2.2.2.2.2 e f)

theorem evaluates (e : Row n) (a : Fin n) :
    (build T v).fn e ((build T v).pt a).1 = (atVertex T e a : ℝ) :=
  sample _ ((v.1 a).2.trans (Nat.le_succ _))

theorem build_matches : Matches T (build T v) := by
  intro e a
  rw [evaluates]
  exact ⟨Nat.cast_lt.symm,Nat.cast_lt.symm⟩

theorem uniform : (build T v).chart.Uniform := by
  intro a b c nd
  rw [XCross.side_raw,evaluates,sub_ne_zero]
  exact (Nat.cast_injective (R:=ℝ)).ne (Ne.symm (v.2.2.2.2.1 a b c nd))

end
end MRCN.Split.Pseudolinear.Wire
