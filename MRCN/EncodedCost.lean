import MRCN.SmallSearch
import MRCN.PermutationSampler
import Mathlib.Data.Nat.Bits
set_option autoImplicit false
namespace MRCN.Split.Encoded

/-- The vertex list is explicit, so the output may list isolated vertices. -/
structure Input where
  vertices : List ℕ
  edges : List (ℕ × ℕ)

namespace Input

def natField (x : ℕ) : List Bool := List.replicate x.bits.length true ++ false :: x.bits

def vertexFields : List ℕ → List Bool
  | [] => [false]
  | x :: xs => true :: (natField x ++ vertexFields xs)

def edgeFields : List (ℕ × ℕ) → List Bool
  | [] => [false]
  | e :: es => true :: (natField e.1 ++ natField e.2 ++ edgeFields es)

def bits (g : Input) : List Bool := vertexFields g.vertices ++ edgeFields g.edges
def size (g : Input) : ℕ := g.bits.length

theorem vertexFields_length (xs : List ℕ) : xs.length ≤ (vertexFields xs).length := by
  induction xs with
  | nil => simp [vertexFields]
  | cons x xs ih =>
    simp only [vertexFields,List.length_cons,List.length_append]
    omega

private theorem edgeFields_length (es : List (ℕ × ℕ)) : es.length ≤ (edgeFields es).length := by
  induction es with
  | nil => simp [edgeFields]
  | cons e es ih =>
    simp only [edgeFields,List.length_cons,List.length_append]
    omega

theorem counts_le_size (g : Input) : g.vertices.length ≤ g.size ∧ g.edges.length ≤ g.size := by
  simp only [size,bits,List.length_append]
  exact ⟨(vertexFields_length _).trans (Nat.le_add_right _ _),
    (edgeFields_length _).trans (Nat.le_add_left _ _)⟩

private theorem vertexFields_size (xs : List ℕ) :
    (vertexFields xs).length = (xs.map fun x => (natField x).length + 1).sum + 1 := by
  induction xs with
  | nil => simp [vertexFields]
  | cons x xs ih =>
    simp only [vertexFields,List.length_cons,List.length_append,List.map_cons,List.sum_cons]
    omega

theorem vertex_label_size (g : Input) (x : ℕ) (hx : x ∈ g.vertices) : x.bits.length ≤ g.size := by
  suffices bound : ∀ xs : List ℕ, x ∈ xs → x.bits.length ≤ (vertexFields xs).length by
    exact (bound _ hx).trans (by simp [size, bits])
  intro xs
  induction xs with
  | nil => simp
  | cons y ys ih =>
    intro mem
    simp only [vertexFields, natField, List.length_cons, List.length_append, List.length_replicate]
    rcases List.mem_cons.mp mem with rfl | h
    · omega
    · have b := ih h
      omega

theorem order_output_size (g : Input) (order : List ℕ) (perm : order.Perm g.vertices) :
    (vertexFields order).length ≤ g.size := by
  have h := perm.map (fun x => (natField x).length + 1)
  rw [vertexFields_size,h.sum_eq,← vertexFields_size]
  simp only [size,bits,List.length_append]
  exact Nat.le_add_right _ _

theorem output_size (g : Input) (nd : g.vertices.Nodup)
    (covers : ∀ x ∈ SmallSearch.vertexList g.edges, x ∈ g.vertices) :
    (vertexFields (SmallSearch.appendIsolates g.edges g.vertices)).length ≤ g.size :=
  g.order_output_size _ (SmallSearch.appendIsolates_perm g.edges g.vertices nd covers)

def restrict (g : Input) (keep : (ℕ × ℕ) → Bool) : Input :=
  ⟨g.vertices,g.edges.filter keep⟩

theorem restrict_size (g : Input) (keep : (ℕ × ℕ) → Bool) : (g.restrict keep).size ≤ g.size := by
  have h (es : List (ℕ × ℕ)) : (edgeFields (es.filter keep)).length ≤ (edgeFields es).length := by
    induction es with
    | nil => simp [edgeFields]
    | cons e es ih =>
      cases k : keep e <;> simp only [List.filter_cons,k,Bool.false_eq_true,if_false,if_true,
        edgeFields,List.length_cons,List.length_append] <;> omega
  simp only [size,bits,restrict,List.length_append]
  exact Nat.add_le_add_left (h _) _

def hubQuery (g : Input) (x : ℕ) : Input :=
  g.restrict fun e => e.1 != x && e.2 != x

def supportQuery (g : Input) (e : ℕ × ℕ) : Input :=
  g.restrict fun f => (f.1 != e.1 && f.1 != e.2) && (f.2 != e.1 && f.2 != e.2)

def queries (g : Input) : List Input :=
  g.vertices.map (hubQuery g) ++ g.edges.map (supportQuery g)

theorem queries_length (g : Input) : g.queries.length = g.vertices.length + g.edges.length := by
  simp [queries]

theorem query_size {g q : Input} (h : q ∈ g.queries) : q.size ≤ g.size := by
  rcases List.mem_append.mp h with a|a
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp a
    exact restrict_size _ _
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp a
    exact restrict_size _ _

theorem oracle_work (g : Input) {cost : ℕ → ℕ} (mono : Monotone cost) :
    (g.queries.map fun q => cost q.size).sum ≤
      (g.vertices.length + g.edges.length) * cost g.size := by
  rw [← queries_length]
  have bound (qs : List Input) (h : ∀ q ∈ qs, q.size ≤ g.size) :
      (qs.map fun q => cost q.size).sum ≤ qs.length * cost g.size := by
    induction qs with
    | nil => simp
    | cons q qs ih =>
      have one := mono (h q (by simp))
      have rest := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
      omega
  exact bound g.queries (fun _ h => query_size h)

theorem total_query_bits (g : Input) :
    (g.queries.map size).sum ≤ (g.vertices.length + g.edges.length) * g.size :=
  oracle_work g (cost:=id) monotone_id

/-- Unit charges for label preprocessing, endpoint rank lookup, pair tests,
comparisons of candidate scores and final output, excluding order generation. -/
def smallSteps (cap n m : ℕ) :=
  (n + 2*m + 1)^2 + (2*cap).factorial * (1 + 5*m^2) + n*(2*m+1)

/-- Unit charges for graph preparation, shuffle evaluation, forming query lists,
ranking and scoring candidates, and choosing and writing the order. -/
def largeSteps (n m : ℕ) :=
  (n+2*m+1)^2 + n^2 + n + (n+m)*m + (n+m+2)*(n+m^2+1)

theorem small_pair_steps (cap : ℕ) (g : Input) (h : g.edges.length ≤ cap) :
    ((SmallSearch.orders g.edges).map fun order =>
      (SmallSearch.crossingFlags (SmallSearch.rankEdges g.edges order)).length).sum ≤
      smallSteps cap g.vertices.length g.edges.length := by
  apply (SmallSearch.pair_work_under_cap g.edges h).trans
  unfold smallSteps
  have h₁ : g.edges.length^2 ≤ 1+5*g.edges.length^2 := by omega
  have h₂ := Nat.mul_le_mul_left (2*cap).factorial h₁
  omega

theorem large_pair_steps (g : Input) :
    Fintype.card ((Bool ⊕ (Fin g.vertices.length ⊕ Fin g.edges.length)) ×
        (Fin g.edges.length × Fin g.edges.length)) ≤ largeSteps g.vertices.length g.edges.length := by
  simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]
  unfold largeSteps
  have h := Nat.mul_le_mul_left (g.vertices.length + g.edges.length + 2)
    (show g.edges.length^2 ≤ g.vertices.length+g.edges.length^2+1 by omega)
  rw [← pow_two,show 2+(g.vertices.length+g.edges.length) =
    g.vertices.length+g.edges.length+2 by omega]
  omega

theorem largeSteps_le (g : Input) :
    largeSteps g.vertices.length g.edges.length ≤ 32 * (g.size+1)^3 := by
  obtain ⟨hn,hm⟩ := counts_le_size g
  calc
    _ ≤ largeSteps g.size g.size := by unfold largeSteps; gcongr
    _ ≤ _ := by
      unfold largeSteps
      nlinarith only [Nat.zero_le g.size,Nat.zero_le (g.size^2),Nat.zero_le (g.size^3)]

theorem smallSteps_le (cap : ℕ) (g : Input) :
    smallSteps cap g.vertices.length g.edges.length ≤
      (16 + 6*(2*cap).factorial) * (g.size+1)^2 := by
  obtain ⟨hn,hm⟩ := counts_le_size g
  calc
    _ ≤ smallSteps cap g.size g.size := by unfold smallSteps; gcongr
    _ ≤ _ := by
      unfold smallSteps
      nlinarith only [Nat.zero_le g.size,Nat.zero_le (g.size^2),
        Nat.zero_le ((2*cap).factorial),Nat.zero_le ((2*cap).factorial * g.size),
        Nat.zero_le ((2*cap).factorial * g.size^2)]

/-- Charge an ordinary primitive at its input-wide ceiling, charge each actual
cut query at its encoded length, and separate bounded random draws and the
bounded permutation generator. -/
def charged (cap : ℕ) (ordinary oracle draw generate : ℕ → ℕ) (g : Input) : ℕ :=
  if g.edges.length < cap then
    smallSteps cap g.vertices.length g.edges.length * ordinary g.size + generate g.size
  else
    largeSteps g.vertices.length g.edges.length * ordinary g.size +
      (g.queries.map fun q => oracle q.size).sum + g.vertices.length * draw g.size

theorem charged_poly (cap C k : ℕ) (ordinary oracle draw generate : ℕ → ℕ)
    (mono : Monotone oracle)
    (hOrd : ∀ l, ordinary l ≤ C*(l+1)^k)
    (hOracle : ∀ l, oracle l ≤ C*(l+1)^k)
    (hDraw : ∀ l, draw l ≤ C*(l+1)^k)
    (hGenerate : ∀ l, generate l ≤ C*(l+1)^k) (g : Input) :
    charged cap ordinary oracle draw generate g ≤
      (36 + 6*(2*cap).factorial)*C*(g.size+1)^(k+3) := by
  let L := g.size + 1
  have pos : 1 ≤ L := Nat.succ_pos _
  have hp (a b : ℕ) (h : a ≤ b) : L^a ≤ L^b := Nat.pow_le_pow_right pos h
  have u : 1 ≤ L^2 := hp 0 2 (by decide)
  have v : L ≤ L^3 := by simpa using hp 1 3 (by decide)
  have hn : g.vertices.length ≤ L := (counts_le_size g).1.trans (Nat.le_succ _)
  have hm : g.edges.length ≤ L := (counts_le_size g).2.trans (Nat.le_succ _)
  unfold charged
  split
  · calc
      _ ≤ (16 + 6*(2*cap).factorial)*L^2*(C*L^k) + C*L^k := by
        exact Nat.add_le_add (Nat.mul_le_mul (smallSteps_le cap g) (hOrd _)) (hGenerate _)
      _ ≤ (17+6*(2*cap).factorial)*C*L^(k+2) := by
        rw [pow_add]
        nlinarith only [Nat.mul_le_mul_left (C*L^k) u]
      _ ≤ _ := by
        apply Nat.mul_le_mul
        · apply Nat.mul_le_mul_right
          omega
        · exact hp _ _ (by omega)
  · calc
      _ ≤ 32*L^3*(C*L^k) + (2*L)*(C*L^k) + L*(C*L^k) := by
        apply Nat.add_le_add
        · apply Nat.add_le_add
          · exact Nat.mul_le_mul (largeSteps_le g) (hOrd _)
          · exact (oracle_work g mono).trans
              (Nat.mul_le_mul (by omega) (hOracle _))
        · exact Nat.mul_le_mul hn (hDraw _)
      _ ≤ 35*C*L^(k+3) := by
        rw [pow_add]
        nlinarith only [Nat.mul_le_mul_left (C*L^k) v]
      _ ≤ _ := by gcongr; omega

end Input
end MRCN.Split.Encoded
