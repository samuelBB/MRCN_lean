import MRCN.FairBits
import MRCN.SmallSearch
set_option autoImplicit false
namespace MRCN.Split.BitScorer

open FairBits

/-- Interpret a fixed-width word with its least significant cell first. -/
def value : (w : ℕ) → Word w → ℕ
  | 0, _ => 0
  | w+1, x => x.1.val + 2 * value w x.2

def encode : (w : ℕ) → ℕ → Word w
  | 0, _ => ()
  | w+1, x => (⟨x % 2,Nat.mod_lt _ (by decide)⟩,encode w (x/2))

theorem value_encode (w x : ℕ) (h : x < 2^w) : value w (encode w x) = x := by
  induction w generalizing x with
  | zero => simp [value]; omega
  | succ w ih =>
    have p : x/2 < 2^w := by rw [pow_succ] at h; omega
    change x%2 + 2*value w (encode w (x/2)) = x
    rw [ih _ p]
    omega

structure Comparison where
  lt : Bool
  eq : Bool
  cost : ℕ

/-- One layer reads two bit cells and updates the less/equal flags.
Charge eight steps for the pair of reads and the Boolean work. -/
def compareCells : (w : ℕ) → Word w → Word w → Comparison
  | 0, _, _ => ⟨false,true,0⟩
  | w+1, a, b =>
    let hi := compareCells w a.2 b.2
    ⟨hi.lt || (hi.eq && decide (a.1.val < b.1.val)),
     hi.eq && decide (a.1.val = b.1.val),hi.cost+8⟩

theorem compare_spec (w : ℕ) (a b : Word w) :
    ((compareCells w a b).lt = true ↔ value w a < value w b) ∧
      ((compareCells w a b).eq = true ↔ value w a = value w b) := by
  induction w with
  | zero => simp [compareCells,value]
  | succ w ih =>
    have h := ih a.2 b.2
    have ha := a.1.isLt
    have hb := b.1.isLt
    simp only [compareCells,value,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,h.1,h.2]
    constructor <;> omega

theorem compare_cost (w : ℕ) (a b : Word w) : (compareCells w a b).cost = 8*w := by
  induction w with
  | zero => rfl
  | succ w ih => change (compareCells w a.2 b.2).cost+8 = _; rw [ih]; omega

abbrev Pulse := Bool × ℕ

def testedLT {w : ℕ} (a b : Word w) : Pulse :=
  ((compareCells w a b).lt,(compareCells w a b).cost)

def both (a b : Pulse) : Pulse := (a.1 && b.1,a.2+b.2+1)
def either (a b : Pulse) : Pulse := (a.1 || b.1,a.2+b.2+1)

def orient {w : ℕ} (a b c : Word w) : Pulse :=
  either (both (testedLT a b) (testedLT b c))
    (either (both (testedLT b c) (testedLT c a)) (both (testedLT c a) (testedLT a b)))

def crosses {w : ℕ} (a b c d : Word w) : Pulse :=
  both (either (both (orient a b c) (orient b a d)) (both (orient b a c) (orient a b d)))
    (either (both (orient c d a) (orient d c b)) (both (orient d c a) (orient c d b)))

theorem orient_value {w : ℕ} (a b c : Word w) :
    (orient a b c).1 = ccwRanks (value w a) (value w b) (value w c) := by
  apply Bool.eq_iff_iff.mpr
  simp only [orient,either,both,testedLT,ccwRanks,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,(compare_spec _ _ _).1]

theorem crosses_value {w : ℕ} (a b c d : Word w) :
    (crosses a b c d).1 = crossRanks (value w a) (value w b) (value w c) (value w d) := by
  simp only [crosses,both,either,orient_value,crossRanks]

theorem crosses_cost {w : ℕ} (a b c d : Word w) : (crosses a b c d).2 = 384*w+47 := by
  simp only [crosses,orient,testedLT,both,either,compare_cost]
  omega

def inc : (w : ℕ) → Word w → Word w × ℕ
  | 0, x => (x,0)
  | w+1, x => if x.1.val = 0 then ((1,x.2),1) else
      let tail := inc w x.2
      ((0,tail.1),tail.2+1)

theorem inc_value (w : ℕ) (x : Word w) (h : value w x + 1 < 2^w) :
    value w (inc w x).1 = value w x + 1 := by
  induction w with
  | zero => simp [value] at h
  | succ w ih =>
    have r := x.1.isLt
    by_cases b : x.1.val = 0
    · simp [inc,value,b]
      omega
    · have z : value w x.2 + 1 < 2^w := by
        simp only [value,pow_succ] at h
        omega
      simp [inc,value,b,ih _ z]
      omega

theorem inc_cost (w : ℕ) (x : Word w) : (inc w x).2 ≤ w := by
  induction w with
  | zero => exact Nat.le_refl _
  | succ w ih =>
    by_cases h : x.1.val = 0
    · simp [inc,h]
    · simpa [inc,h] using ih x.2

def counter (k : ℕ) : List Pulse → Word k × ℕ
  | [] => (encode k 0,k)
  | b :: bs =>
    let tail := counter k bs
    let next := if b.1 then inc k tail.1 else (tail.1,0)
    (next.1,tail.2+b.2+next.2+1)

theorem counter_value (k : ℕ) (xs : List Pulse) (h : xs.length < 2^k) :
    value k (counter k xs).1 = (xs.map fun p => p.1.toNat).sum := by
  induction xs with
  | nil => exact value_encode _ _ (by positivity)
  | cons b bs ih =>
    have z : bs.length < 2^k := by simp only [List.length_cons] at h; omega
    have bound (ys : List Pulse) : (ys.map fun p => p.1.toNat).sum ≤ ys.length := by
      induction ys with
      | nil => simp
      | cons x xs e =>
        simp only [List.map_cons,List.sum_cons,List.length_cons]
        have t : x.1.toNat ≤ 1 := by cases x.1 <;> decide
        omega
    have q := bound bs
    have pre : value k (counter k bs).1 + 1 < 2^k := by
      rw [ih z]
      simpa only [List.length_cons] using (show (bs.map fun p => p.1.toNat).sum + 1 < 2^k by
        simp only [List.length_cons] at h
        omega)
    cases hb : b.1 <;> simp [counter,hb,inc_value _ _ pre,ih z,Nat.add_comm]

theorem counter_cost (k B : ℕ) (xs : List Pulse) (h : ∀ x ∈ xs, x.2 ≤ B) :
    (counter k xs).2 ≤ k + xs.length*(B+k+1) := by
  induction xs with
  | nil => simp [counter]
  | cons b bs ih =>
    have t := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have z := h b (List.mem_cons_self)
    have c := inc_cost k (counter k bs).1
    cases hb : b.1 <;> simp [counter,hb,Nat.add_mul] <;> omega

def pulses {w : ℕ} (xs : List (Word w × Word w)) : List Pulse :=
  xs.flatMap fun e => xs.map fun f => crosses e.1 e.2 f.1 f.2

theorem pulses_length {w : ℕ} (xs : List (Word w × Word w)) :
    (pulses xs).length = xs.length^2 := by
  simp [pulses,List.length_flatMap,pow_two]

def scored {w : ℕ} (k : ℕ) (xs : List (Word w × Word w)) := counter k (pulses xs)

theorem scored_value {w : ℕ} (k : ℕ) (xs : List (Word w × Word w)) (h : xs.length^2 < 2^k) :
    value k (scored k xs).1 / 2 =
      ((SmallSearch.crossingFlags (xs.map fun e => (value w e.1,value w e.2))).map Bool.toNat).sum / 2 := by
  rw [scored,counter_value _ _ (by rwa [pulses_length])]
  simp only [pulses,SmallSearch.crossingFlags,List.map_flatMap,List.map_map,
    List.flatMap_map,Function.comp_def,crosses_value]

theorem scored_cost {w : ℕ} (k : ℕ) (xs : List (Word w × Word w)) :
    (scored k xs).2 ≤ k + xs.length^2*(384*w+47+k+1) := by
  rw [← pulses_length]
  apply counter_cost
  intro p hp
  obtain ⟨e,_,he⟩ := List.mem_flatMap.mp hp
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp he
  rw [crosses_cost]

end MRCN.Split.BitScorer
