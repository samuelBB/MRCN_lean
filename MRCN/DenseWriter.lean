import MRCN.DenseLoops

/-! The dense writer from the registers that the decoder leaves on a valid
diagram. The output register ends with the fields of `DenseOut.outBits` in
push order: vertex count, threshold and the two ends of every edge. -/
set_option autoImplicit false
namespace MRCN.Machines.Wire.Dense
open Prog Reg DenseOut Arrangement Arrangement.Sweep.Raw Incidence.Wiring

variable {w : ℕ}

def writer : Machine Unit := header ;; core ;; pole ;; lay ;; readers

/-- Operations of the writer for n wires. -/
def writeCost (w n : ℕ) : ℕ :=
  let q := DenseOut.width n
  let p := count n + 2
  63*w + 104 + (((6*q + 10)*q + 18)*n + 6 + (5 + (9*n + 3*(count n * n) + 10 + ((18*n + 9)*p + 4))))

/-- A number larger than every value the writer handles. -/
def ceiling (n : ℕ) : ℕ := room n (n.choose 2)

theorem poles_side (n : ℕ) : poles n (n.choose 2) ≤ side n (n.choose 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · decide
  · have := Nat.le_mul_of_pos_left (poles n (n.choose 2)) h
    unfold side rims
    omega

theorem order_room (n a : ℕ) (h : poles n a ≤ side n a) : order n a + n < room n a := by
  obtain ⟨q, hq⟩ : ∃ q, q = side n a := ⟨_, rfl⟩
  have q3 : 3 ≤ q := by rw [hq]; unfold side; omega
  unfold order room
  rw [← hq] at h ⊢
  have a1 : q ≤ q*q := Nat.le_mul_of_pos_left q (by omega)
  have a2 : q*q ≤ (q*q)*(q*q) := Nat.le_mul_of_pos_left _ (by nlinarith)
  have a3 := Nat.mul_le_mul_left n (a1.trans a2)
  have a4 : n ≤ n*((q*q)*(q*q)) := Nat.le_mul_of_pos_right n (by nlinarith)
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  omega

/-- The fields of the output record. -/
def fields {n : ℕ} (D : Diagram n) : List ℕ := vertices n :: ETR.level n :: flat (edges D)

theorem fields_bits {n : ℕ} (D : Diagram n) : encodeFields (fields D) = outBits D := rfl

theorem writer_does {n : ℕ} (D : Diagram n) (hw : ceiling n < 2^w) :
    ∃ v, Does w writer (checked n (ranks D.initial ++ D.word.map Subtype.val)) () v (writeCost w n) ∧
      v Reg.E = (fields D).reverse := by
  obtain ⟨a, ha⟩ : ∃ a, a = n.choose 2 := ⟨_, rfl⟩
  have small := poles_side n
  have ro := order_room n _ small
  have p0 := poles_count n
  have q0 := side_width n
  have o0 := order_vertices n
  have g0 := goal_level n
  unfold ceiling at hw
  rw [← ha] at small ro p0 q0 o0 g0 hw
  let rows := (tableL D).1
  let l := digits rows
  have rn := table_rows D
  have rl : rows.length = count n := tableL_length D
  have ll : l.length = count n * n := by
    show (rows.flatten.map Bool.toNat).length = _
    rw [List.length_map, flatten_len n rows rn, rl]
  have one : ∀ x ∈ signs n rows, x ≤ 1 := by
    intro x hx
    simp only [signs, List.mem_append, List.mem_map, List.mem_replicate] at hx
    rcases hx with ⟨b, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · cases b <;> decide
    · decide
    · decide
  have sl : (signs n rows).length = poles n a * n := by rw [signs_length n rows rn, rl, p0]
  have ho : poles n a + 2*n*side n a < 2^w := by
    have : order n a = poles n a + 2*n*side n a := by unfold order; ring
    omega
  have q1 : 1 ≤ side n a := by unfold side; omega
  have hn : n + 1 < 2^w := by
    have : 3 ≤ poles n a := by unfold poles; omega
    omega
  have hp : poles n a < 2^w := by omega
  let c0 : Desk := { n := n, a := a, b := l.reverse }
  have start : checked n (ranks D.initial ++ D.word.map Subtype.val) = c0.regs := by
    funext k
    cases k <;> first
      | rfl
      | exact congrArg (fun L => (digits L).reverse) (tableRows_eq D)
      | exact congrArg (fun x => [x]) ha.symm
  let e0 := [goal n a, order n a]
  let c1 : Desk := ready n a l.reverse e0
  let e1 := pushed (coreEdges n (poles n a) (side n a)) e0
  let e2 := pushed [(poles n a - 1, poles n a - 2)] e1
  let e3 := pushed (readerEdges n (poles n a) (side n a) fun t => (signs n rows).getD t 0) e2
  have s1 : Does w header c0.regs () c1.regs (63*w + 104) := header_does n a l.reverse small hw
  have s2 : Does w core c1.regs () { c1 with e := e1 }.regs (((6*side n a + 10)*side n a + 18)*n + 6) :=
    core_does c1 e0 (Nat.lt_of_succ_lt hn) ho
  have s3 : Does w pole { c1 with e := e1 }.regs () { c1 with e := e2 }.regs 5 := pole_does c1 e1 hp
  have s4 : Does w lay { c1 with e := e2 }.regs () { c1 with d := signs n rows, b := [], e := e2 }.regs (9*n + 3*l.length + 10) :=
    lay_does { c1 with e := e2 } l hn fun x hx => by
      have := one x (List.mem_append_left _ hx)
      omega
  have s5 : Does w readers { c1 with d := signs n rows, b := [], e := e2 }.regs () { c1 with b := [], e := e3 }.regs
      ((18*n + 9)*poles n a + 4) :=
    readers_does { c1 with b := [] } (signs n rows) e2 sl one q1 (Nat.lt_of_succ_lt hn) ho
  refine ⟨{ c1 with b := [], e := e3 }.regs, ?_, ?_⟩
  · rw [start]
    refine (s1.andThen (s2.andThen (s3.andThen (s4.andThen s5)))).to rfl rfl ?_
    rw [ll, p0, q0]
    exact le_rfl
  · show e3 = _
    have : e3 = pushed (edges D) e0 := by
      show pushed _ (pushed _ (pushed _ e0)) = _
      rw [← pushed_append, ← pushed_append, p0, q0]
      simp [edges, emitted, rows]
    rw [this, fields, ← o0, ← g0]
    simp [pushed, e0]

end MRCN.Machines.Wire.Dense
