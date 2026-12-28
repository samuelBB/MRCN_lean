import MRCN.IncidenceSize

/-! Stretchability reduction, given the recovery hypothesis, to the numbered, degree-18 weighted graph.
The bounds concern binary representation lengths and the declared list-operation
model. They do not include a bit-machine implementation of arithmetic. -/
set_option autoImplicit false
namespace MRCN.Incidence.Wiring
open Arrangement Arrangement.Sweep Arrangement.Sweep.Raw
open Compute

variable {n : ℕ}

/-- In addition to tableL's charge, allow four visits/emissions per snapshot
and per sign (indexing, mapping, concatenating and counting), plus ranks. -/
def prepareBudget (d : Input) :=
  d.lines + 4 * (d.witnesses + d.signs.length) + 1

/-- Share the table and the charged compiler result. -/
def reduce (D : Diagram n) : Output × ℕ :=
  let (rows,cost) := tableL D
  let d : Input := ⟨n,rows.length,entries rows⟩
  let (out,steps) := compileCharged d
  (out,cost + prepareBudget d + steps)

theorem reduce_eq (D : Diagram n) :
    reduce D = (compile (source D),(tableL D).2 + prepareBudget (source D) + steps (source D)) := by
  change ((compileCharged (source D)).1,
    (tableL D).2 + prepareBudget (source D) + (compileCharged (source D)).2) = _
  rw [compileCharged_spec]

theorem bounded (D : Diagram n) : (reduce D).1.Bounded := by
  rw [reduce_eq]
  exact (compile_reduction _ (source_wf D) (source_unique D)).1

theorem attains_iff_source (D : Diagram n) :
    (reduce D).1.Attains ↔ (source D).Realizable := by
  rw [reduce_eq]
  exact (compile_reduction _ (source_wf D) (source_unique D)).2

theorem forward (D : Diagram n) (h : ETR.Stretchable D) : (reduce D).1.Attains :=
  (attains_iff_source D).mpr (source_of_stretchable D h)

theorem correct (D : Diagram n) (rec : Recovers D (marked n)) :
    ETR.Stretchable D ↔ (reduce D).1.Attains :=
  ⟨forward D,fun h => stretchable_of_source D rec ((attains_iff_source D).mp h)⟩

theorem volume_le (D : Diagram n) (k : ℕ) (h : n < 2^k) :
    volume (source D) + 1 < 2^(3*k+2) := by
  have w : (source D).witnesses = count n := tableL_length D
  rw [volume,source_length,w]
  change count n + n + count n * n + 1 < _
  have hn : n+1 ≤ 2^k := h
  have hc : count n ≤ (2^k)^2 := (ETR.count_le n).trans (Nat.pow_le_pow_left hn 2)
  have hp : 0 < (2:ℕ)^k := by positivity
  calc
    _ = (count n+1)*(n+1) := by ring
    _ ≤ ((2^k)^2+1)*2^k := by gcongr
    _ < 4*(2^k)^3 := by nlinarith [Nat.pow_le_pow_right hp (show 1 ≤ 3 by decide)]
    _ = _ := by rw [pow_add,mul_comm 3 k,pow_mul]; ring

/-- Common polynomial bounds. m bounds the wire count, k its binary width. -/
def cellsBound (m : ℕ) := (m+1)^2
def signsBound (m : ℕ) := cellsBound m * m
def diagramBound (m k : ℕ) := cellsBound m * (2*k+2) + 1
def inputBound (m k : ℕ) := (signsBound m * 3+2)*(2*(3*k+2)+2)+1
def outputBound (m k : ℕ) := (504*(m+signsBound m)*3+2)*(2*fieldWidth (3*k+2)+2)+1

def workBound (m : ℕ) :=
  let t := m + signsBound m
  2*m*cellsBound m + (m+4*(cellsBound m+signsBound m)+1) +
    (4*t*(4*t*(4*t+4)+3)+30*(cellsBound m+855*t+1))

theorem bit_bounds (D : Diagram n) (m k : ℕ) (hn : n ≤ m) (hk : n < 2^k) :
    (diagramBits D).length ≤ diagramBound m k ∧
    (sourceBits (source D)).length ≤ inputBound m k ∧
    (outputBits (reduce D).1).length ≤ outputBound m k := by
  have hc : count n ≤ cellsBound m := (ETR.count_le n).trans (by unfold cellsBound; gcongr)
  have hs : (source D).signs.length ≤ signsBound m := by
    rw [source_length,signsBound]
    gcongr
  have hv := volume_le D k hk
  have hb := bounded D
  rw [reduce_eq] at hb ⊢
  refine ⟨(diagram_upper D k hk).trans ?_,(source_size _ (source_wf D) _ hv).trans ?_,
    (output_size (source D) hb (3*k+2) (by omega)).trans ?_⟩
  · unfold diagramBound
    gcongr
  · unfold inputBound
    gcongr
  · unfold outputBound
    have hl : (source D).lines ≤ m := hn
    gcongr

theorem work_le (D : Diagram n) (m : ℕ) (hn : n ≤ m) : (reduce D).2 ≤ workBound m := by
  have hc : count n ≤ cellsBound m := (ETR.count_le n).trans (by unfold cellsBound; gcongr)
  have hs : (source D).signs.length ≤ signsBound m := by
    rw [source_length,signsBound]
    gcongr
  have hw : (source D).witnesses ≤ cellsBound m := (tableL_length D).le.trans hc
  have hl : (source D).lines ≤ m := hn
  rw [reduce_eq]
  refine (Nat.add_le_add (Nat.add_le_add (tableL_cost D).2 (le_refl _)) (steps_le (source D))).trans ?_
  unfold prepareBudget workBound
  dsimp only
  gcongr

/-- All resource bounds here are polynomials evaluated at the actual diagram
bit length. Only the reverse geometric implication requires recovery. -/
theorem reduction (D : Diagram n) (rec : Recovers D (marked n)) :
    let m := (diagramBits D).length
    (reduce D).1.Bounded ∧ (ETR.Stretchable D ↔ (reduce D).1.Attains) ∧
    (sourceBits (source D)).length ≤ inputBound m m ∧
    (outputBits (reduce D).1).length ≤ outputBound m m ∧
    (reduce D).2 ≤ workBound m := by
  have hn := diagram_lower D
  have hk := hn.trans_lt Nat.lt_two_pow_self
  obtain ⟨_,a,b⟩ := bit_bounds D _ _ hn hk
  exact ⟨bounded D,correct D rec,a,b,work_le D _ hn⟩

end MRCN.Incidence.Wiring
