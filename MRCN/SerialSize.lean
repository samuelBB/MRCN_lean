import MRCN.SerialRaw

/-!
# Bit size of the encoded graph

A number below `2^k` has at most `k` binary digits (`bits_length_le`), so its
self-delimiting field has at most `2k+1` bits. An encoded input whose vertex
labels and edge ends are all below `2^k` has size at most
`V(2k+2) + E(4k+3) + 2` (`size_le`). For a raw diagram every label is below
the vertex count `N` (`input_lt`), so with any `k` satisfying `N ≤ 2^k`
the encoded graph has size at most `N(2k+2) + E(4k+3) + 2` (`input_size`),
with `N` and `E` the exact counts of `input_counts`.
-/

set_option autoImplicit false
noncomputable section
namespace MRCN.Arrangement.Serial
open Finset Sweep Sweep.Raw Split.Encoded

theorem bits_length_le : ∀ (k x : ℕ), x < 2 ^ k → x.bits.length ≤ k
  | 0, x, h => by
    have : x = 0 := by simpa using h
    simp [this, Nat.zero_bits]
  | k + 1, x, h => by
    have hq : x / 2 < 2 ^ k := by rw [pow_succ] at h; omega
    have ih := bits_length_le k (x / 2) hq
    rcases Nat.mod_two_eq_zero_or_one x with h2 | h2
    · by_cases q0 : x / 2 = 0
      · have : x = 0 := by omega
        simp [this, Nat.zero_bits]
      · have hx : x = 2 * (x / 2) := by omega
        rw [hx, Nat.bit0_bits _ q0, List.length_cons]
        omega
    · have hx : x = 2 * (x / 2) + 1 := by omega
      rw [hx, Nat.bit1_bits, List.length_cons]
      omega

theorem natField_length_le {k x : ℕ} (h : x < 2 ^ k) : (Input.natField x).length ≤ 2 * k + 1 := by
  have := bits_length_le k x h
  simp only [Input.natField, List.length_append, List.length_replicate, List.length_cons]
  omega

theorem vertexFields_le (k : ℕ) :
    ∀ xs : List ℕ, (∀ x ∈ xs, x < 2 ^ k) → (Input.vertexFields xs).length ≤ xs.length * (2 * k + 2) + 1
  | [], _ => by simp [Input.vertexFields]
  | x :: xs, h => by
    have hx := natField_length_le (h x (by simp))
    have ih := vertexFields_le k xs (fun y hy => h y (by simp [hy]))
    simp only [Input.vertexFields, List.length_cons, List.length_append]
    rw [Nat.succ_mul]
    omega

theorem edgeFields_le (k : ℕ) :
    ∀ es : List (ℕ × ℕ), (∀ e ∈ es, e.1 < 2 ^ k ∧ e.2 < 2 ^ k) →
      (Input.edgeFields es).length ≤ es.length * (4 * k + 3) + 1
  | [], _ => by simp [Input.edgeFields]
  | e :: es, h => by
    obtain ⟨h1, h2⟩ := h e (by simp)
    have a := natField_length_le h1
    have b := natField_length_le h2
    have ih := edgeFields_le k es (fun f hf => h f (by simp [hf]))
    simp only [Input.edgeFields, List.length_cons, List.length_append]
    rw [Nat.succ_mul]
    omega

/-- Size of an encoded input whose labels are all below `2^k`. -/
theorem size_le (g : Input) (k : ℕ) (hv : ∀ x ∈ g.vertices, x < 2 ^ k)
    (he : ∀ e ∈ g.edges, e.1 < 2 ^ k ∧ e.2 < 2 ^ k) :
    g.size ≤ g.vertices.length * (2 * k + 2) + g.edges.length * (4 * k + 3) + 2 := by
  have a := vertexFields_le k g.vertices hv
  have b := edgeFields_le k g.edges he
  simp only [Input.size, Input.bits, List.length_append]
  omega

variable {n : ℕ}

/-- Every vertex label and edge end of a raw diagram's input is below its
vertex count. -/
theorem input_lt (D : Diagram n) :
    (∀ x ∈ (input D).vertices, x < (input D).vertices.length) ∧
      ∀ e ∈ (input D).edges, e.1 < (input D).vertices.length ∧ e.2 < (input D).vertices.length := by
  have hN : (input D).vertices.length = count n + 2 + n * 2 * (width (Fin n) (Cell n) + 2) := by
    show (List.range _).length = _
    rw [List.length_range]
  refine ⟨fun x hx => ?_, fun e he => ?_⟩
  · rw [hN]
    exact List.mem_range.1 hx
  · obtain ⟨ℓ, rfl⟩ := ((input_spec D fun _ => true).2.1 e).1 he
    rw [hN]
    exact ⟨vnum_lt _ _ _ _ _, vnum_lt _ _ _ _ _⟩

/-- Bit size of a raw diagram's encoded graph, for any `k` with `N ≤ 2^k`. -/
theorem input_size (D : Diagram n) (k : ℕ)
    (hk : count n + 2 + n * 2 * (2 * (n * (count n + 2)) + 3) ≤ 2 ^ k) :
    (input D).size ≤
      (count n + 2 + n * 2 * (2 * (n * (count n + 2)) + 3)) * (2 * k + 2) +
        (n * (2 * (n * (count n + 2)) + 3) ^ 2 + (n * ((count n + 2) * 2) + 1)) * (4 * k + 3) + 2 := by
  obtain ⟨hv, he⟩ := input_counts D
  obtain ⟨lv, le⟩ := input_lt D
  rw [← hv, ← he]
  rw [hv] at lv le
  exact size_le _ k (fun x hx => (lv x hx).trans_le hk)
    (fun e h => ⟨((le e h).1).trans_le hk, ((le e h).2).trans_le hk⟩)

end MRCN.Arrangement.Serial
