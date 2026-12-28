import MRCN.FieldArith

/-! # Numerical programs with automatic polynomial bounds

`Calc P sz f` is a counted program that computes the number f a for inputs a
with P a. Its charges are those of the bit-field routines on canonical
spellings. The combinators carry value and time bounds that are polynomial in
the size sz a. `Emit` is the same for programs that list numbers. A loop body
is evaluated anew for every index, and nothing is cached. -/
set_option autoImplicit false
namespace MRCN.Costed
open Finset Charge Charge.Bound Split.ScorerRuntime Incidence.Wiring.Header StarOut

theorem bits_pow (a k : ℕ) : (a^k).bits.length ≤ k * a.bits.length + 1 := by
  apply Arrangement.Serial.bits_length_le
  have h := Nat.pow_le_pow_left (ETR.lt_two_pow_bits a).le k
  rw [← pow_mul, Nat.mul_comm] at h
  exact h.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

/-- A linear bound on the number of bits of a polynomially bounded number. -/
def width (b : Bound) : Bound := fixed b.coeff + (fixed b.degree * (input+1) + 1)

theorem width_le (b : Bound) {x n : ℕ} (h : x ≤ b.eval n) : x.bits.length ≤ (width b).eval n := by
  have a := (bits_mono (h.trans (b.le n))).trans (bits_mul _ _)
  have p := bits_pow (n+1) b.degree
  have c := Incidence.Wiring.Header.bits_length_le b.coeff
  have d := Nat.mul_le_mul_left b.degree (Incidence.Wiring.Header.bits_length_le (n+1))
  change _ ≤ b.coeff + (b.degree * (n+1) + 1)
  omega

structure Calc {α : Type} (P : α → Prop) (sz : α → ℕ) (f : α → ℕ) where
  cost : α → ℕ
  val : Bound
  time : Bound
  val_le : ∀ a, P a → f a ≤ val.eval (sz a)
  time_le : ∀ a, P a → cost a ≤ time.eval (sz a)

namespace Calc
variable {α : Type} {P : α → Prop} {sz : α → ℕ} {f g u v : α → ℕ}

theorem wide (x : Calc P sz f) (a : α) (h : P a) : (f a).bits.length ≤ (width x.val).eval (sz a) :=
  width_le _ (x.val_le a h)

/-- Replace the function by an equal one. The program is unchanged. -/
def cast (x : Calc P sz f) (e : ∀ a, P a → f a = g a) : Calc P sz g :=
  ⟨x.cost, x.val, x.time, fun a h => (e a h).ge.trans (x.val_le a h), x.time_le⟩

def pull {β : Type} {Q : β → Prop} {sy : β → ℕ} (x : Calc P sz f) (m : β → α) (hp : ∀ b, Q b → P (m b))
    (hs : ∀ b, sz (m b) = sy b) : Calc Q sy fun b => f (m b) :=
  ⟨fun b => x.cost (m b), x.val, x.time, fun b h => hs b ▸ x.val_le _ (hp b h), fun b h => hs b ▸ x.time_le _ (hp b h)⟩

def num (c : ℕ) : Calc P sz fun _ => c :=
  ⟨fun _ => c.bits.length + 1, fixed c, fixed (c.bits.length + 1), fun _ _ => le_rfl, fun _ _ => le_rfl⟩

def add (x : Calc P sz f) (y : Calc P sz g) : Calc P sz fun a => f a + g a where
  cost a := x.cost a + y.cost a + (StarOut.add false (f a).bits (g a).bits).2
  val := x.val + y.val
  time := x.time + y.time + (width x.val + width y.val + 2)
  val_le a h := Nat.add_le_add (x.val_le a h) (y.val_le a h)
  time_le a h := Nat.add_le_add (Nat.add_le_add (x.time_le a h) (y.time_le a h))
    ((add_cost _ _ _).trans (Nat.add_le_add_right (Nat.add_le_add (x.wide a h) (y.wide a h)) 2))

def mul (x : Calc P sz f) (y : Calc P sz g) : Calc P sz fun a => f a * g a where
  cost a := x.cost a + y.cost a + (FieldArith.mul (f a).bits (g a).bits).2
  val := x.val * y.val
  time := x.time + y.time + (width x.val * (width x.val + 2 * width y.val + 5) + 1)
  val_le a h := Nat.mul_le_mul (x.val_le a h) (y.val_le a h)
  time_le a h := Nat.add_le_add (Nat.add_le_add (x.time_le a h) (y.time_le a h))
    ((FieldArith.mul_cost _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul (x.wide a h)
      (Nat.add_le_add_right (Nat.add_le_add (x.wide a h) (Nat.mul_le_mul_left 2 (y.wide a h))) 5)) 1))

/-- Truncated subtraction. -/
def sub (x : Calc P sz f) (y : Calc P sz g) : Calc P sz fun a => f a - g a where
  cost a := x.cost a + y.cost a + (FieldArith.sub (f a).bits (g a).bits).2
  val := x.val
  time := x.time + y.time + (3 * width x.val + width y.val + 4)
  val_le a h := (Nat.sub_le _ _).trans (x.val_le a h)
  time_le a h := Nat.add_le_add (Nat.add_le_add (x.time_le a h) (y.time_le a h))
    ((FieldArith.sub_cost _ _).trans (Nat.add_le_add_right
      (Nat.add_le_add (Nat.mul_le_mul_left 3 (x.wide a h)) (y.wide a h)) 4))

def half (x : Calc P sz f) : Calc P sz fun a => f a / 2 where
  cost a := x.cost a + 1
  val := x.val
  time := x.time + 1
  val_le a h := (Nat.div_le_self _ _).trans (x.val_le a h)
  time_le a h := Nat.add_le_add_right (x.time_le a h) 1

/-- Both branches are evaluated before the comparison. -/
def less (x : Calc P sz f) (y : Calc P sz g) (s : Calc P sz u) (t : Calc P sz v) :
    Calc P sz fun a => if f a < g a then u a else v a where
  cost a := x.cost a + y.cost a + (s.cost a + t.cost a) + (leq false (f a).bits (g a).bits).2
  val := s.val + t.val
  time := x.time + y.time + (s.time + t.time) + (width x.val + width y.val + 1)
  val_le a h := by
    change _ ≤ s.val.eval _ + t.val.eval _
    split
    · exact (s.val_le a h).trans (Nat.le_add_right _ _)
    · exact (t.val_le a h).trans (Nat.le_add_left _ _)
  time_le a h := by
    refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (x.time_le a h) (y.time_le a h))
      (Nat.add_le_add (s.time_le a h) (t.time_le a h))) ?_
    have p := x.wide a h
    have q := y.wide a h
    rw [leq_charge]
    change _ ≤ (width x.val).eval _ + (width y.val).eval _ + 1
    omega

/-- Loop control: test the index against the limit, then increment it. -/
def step (i n : ℕ) : ℕ := (leq false i.bits n.bits).2 + (inc i.bits).2 + 1

theorem step_le {i n w : ℕ} (hi : i ≤ n) (h : n.bits.length ≤ w) : step i n ≤ 2*w + 3 := by
  have a := inc_cost i.bits
  have b := (bits_mono hi).trans h
  unfold step
  rw [leq_charge]
  omega

abbrev Under (P : α → Prop) (n : α → ℕ) (p : α × ℕ) : Prop := P p.1 ∧ p.2 < n p.1
abbrev Size (sz : α → ℕ) (p : α × ℕ) : ℕ := sz p.1

/-- The loop index. -/
def idx (n : Calc P sz f) : Calc (Under P f) (Size sz) fun p => p.2 where
  cost p := p.2.bits.length + 1
  val := n.val
  time := width n.val + 1
  val_le _ h := h.2.le.trans (n.val_le _ h.1)
  time_le _ h := Nat.add_le_add_right ((bits_mono h.2.le).trans (n.wide _ h.1)) 1

/-- Use an outer value inside a loop. -/
def up {n : α → ℕ} (x : Calc P sz f) : Calc (Under P n) (Size sz) fun p => f p.1 :=
  x.pull Prod.fst (fun _ h => h.1) fun _ => rfl

theorem range_le {n B : ℕ} {t : ℕ → ℕ} {b : ℕ} (hn : n ≤ B) (h : ∀ i < n, t i ≤ b) :
    ∑ i ∈ range n, t i ≤ B * b := by
  refine (sum_le_card_nsmul _ _ b fun i hi => h i (mem_range.mp hi)).trans ?_
  rw [card_range, smul_eq_mul]
  exact Nat.mul_le_mul_right b hn

def sum {b : α × ℕ → ℕ} (n : Calc P sz f) (x : Calc (Under P f) (Size sz) b) :
    Calc P sz fun a => ∑ i ∈ range (f a), b (a, i) where
  cost a := n.cost a + ∑ i ∈ range (f a), (x.cost (a, i) + step i (f a) +
    (StarOut.add false (∑ j ∈ range i, b (a, j)).bits (b (a, i)).bits).2) + step (f a) (f a)
  val := n.val * x.val
  time := n.time + n.val * (x.time + (2 * width n.val + 3) + (width (n.val * x.val) + width x.val + 2)) +
    (2 * width n.val + 3)
  val_le a h := range_le (n.val_le a h) fun i hi => x.val_le (a, i) ⟨h, hi⟩
  time_le a h := by
    refine Nat.add_le_add (Nat.add_le_add (n.time_le a h) (range_le (n.val_le a h) fun i hi => ?_))
      (step_le le_rfl (n.wide a h))
    refine Nat.add_le_add (Nat.add_le_add (x.time_le (a, i) ⟨h, hi⟩) (step_le hi.le (n.wide a h))) ?_
    refine (add_cost _ _ _).trans (Nat.add_le_add_right (Nat.add_le_add ?_ (x.wide (a, i) ⟨h, hi⟩)) 2)
    exact width_le _ (range_le (hi.le.trans (n.val_le a h)) fun j hj => x.val_le (a, j) ⟨h, hj.trans hi⟩)
end Calc

/-! ## Lists of numbers -/

structure Emit {α : Type} (P : α → Prop) (sz : α → ℕ) (f : α → List ℕ) where
  cost : α → ℕ
  len : Bound
  val : Bound
  time : Bound
  len_le : ∀ a, P a → (f a).length ≤ len.eval (sz a)
  val_le : ∀ a, P a → ∀ x ∈ f a, x ≤ val.eval (sz a)
  time_le : ∀ a, P a → cost a ≤ time.eval (sz a)

namespace Emit
variable {α : Type} {P : α → Prop} {sz : α → ℕ} {f g : α → List ℕ}

def cast (x : Emit P sz f) (e : ∀ a, P a → f a = g a) : Emit P sz g :=
  ⟨x.cost, x.len, x.val, x.time, fun a h => e a h ▸ x.len_le a h, fun a h => e a h ▸ x.val_le a h, x.time_le⟩

def one {n : α → ℕ} (x : Calc P sz n) : Emit P sz fun a => [n a] where
  cost a := x.cost a + 1
  len := 1
  val := x.val
  time := x.time + 1
  len_le _ _ := le_rfl
  val_le a h y hy := by rw [List.mem_singleton.mp hy]; exact x.val_le a h
  time_le a h := Nat.add_le_add_right (x.time_le a h) 1

/-- Concatenation, with a charge for copying the first list. -/
def append (x : Emit P sz f) (y : Emit P sz g) : Emit P sz fun a => f a ++ g a where
  cost a := x.cost a + y.cost a + (f a).length + 1
  len := x.len + y.len
  val := x.val + y.val
  time := x.time + y.time + x.len + 1
  len_le a h := by rw [List.length_append]; exact Nat.add_le_add (x.len_le a h) (y.len_le a h)
  val_le a h z hz := by
    rcases List.mem_append.mp hz with hz | hz
    · exact (x.val_le a h z hz).trans (Nat.le_add_right _ _)
    · exact (y.val_le a h z hz).trans (Nat.le_add_left _ _)
  time_le a h := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (x.time_le a h) (y.time_le a h)) (x.len_le a h)) 1

theorem flat_length {n : ℕ} (t : ℕ → List ℕ) :
    ((List.range n).flatMap t).length = ∑ i ∈ range n, (t i).length := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih, sum_range_succ]; simp

/-- Concatenate the lists of all indices, with a charge for copying each. -/
def each {n : α → ℕ} {b : α × ℕ → List ℕ} (m : Calc P sz n) (x : Emit (Calc.Under P n) (Calc.Size sz) b) :
    Emit P sz fun a => (List.range (n a)).flatMap fun i => b (a, i) where
  cost a := m.cost a + ∑ i ∈ range (n a), (x.cost (a, i) + Calc.step i (n a) + (b (a, i)).length) +
    Calc.step (n a) (n a)
  len := m.val * x.len
  val := x.val
  time := m.time + m.val * (x.time + (2 * width m.val + 3) + x.len) + (2 * width m.val + 3)
  len_le a h := by
    rw [flat_length]
    exact Calc.range_le (m.val_le a h) fun i hi => x.len_le (a, i) ⟨h, hi⟩
  val_le a h z hz := by
    obtain ⟨i, hi, hz⟩ := List.mem_flatMap.mp hz
    exact x.val_le (a, i) ⟨h, List.mem_range.mp hi⟩ z hz
  time_le a h := by
    refine Nat.add_le_add (Nat.add_le_add (m.time_le a h) (Calc.range_le (m.val_le a h) fun i hi => ?_))
      (Calc.step_le le_rfl (m.wide a h))
    exact Nat.add_le_add (Nat.add_le_add (x.time_le (a, i) ⟨h, hi⟩) (Calc.step_le hi.le (m.wide a h)))
      (x.len_le (a, i) ⟨h, hi⟩)

/-- Length of the written bit list. -/
def size (x : Emit P sz f) : Bound := x.len * (2 * width x.val + 2) + 1

theorem size_le (x : Emit P sz f) (a : α) (h : P a) :
    (Incidence.Wiring.encodeFields (f a)).length ≤ x.size.eval (sz a) :=
  (fields_length _ fun y hy => width_le _ (x.val_le a h y hy)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (x.len_le a h)) 1)

/-- Computing the list and writing its bits. -/
def total (x : Emit P sz f) (a : α) : ℕ := x.cost a + (emitOrder (f a)).2

theorem total_le (x : Emit P sz f) (a : α) (h : P a) :
    x.total a ≤ (x.time + 3 * x.size).eval (sz a) := by
  refine Nat.add_le_add (x.time_le a h) ((emitOrder_bound _).trans (Nat.mul_le_mul_left 3 ?_))
  rw [emitOrder_value, ← Incidence.Wiring.encodeFields_eq]
  exact x.size_le a h
end Emit

end MRCN.Costed
