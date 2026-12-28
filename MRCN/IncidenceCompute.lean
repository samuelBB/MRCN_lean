import MRCN.WeightedBounded
import MRCN.SerialCost
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.Order.BigOperators.Group.List

/-! An executable list presentation of the bounded-incidence construction.
    Orders within a fiber are chosen by input position. Costs count visits
    and emissions in a unit-step list model. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
namespace MRCN.Incidence.Compute

structure Input where
  lines : ℕ
  witnesses : ℕ
  signs : List (ℕ × ℕ × Bool)

abbrev Sign := ℕ × Bool
abbrev Test := ℕ × ℕ × ℕ × ℕ

def baseCount (D : Input) := D.witnesses + 4 * D.lines
def support (D : Input) (i j : ℕ) := D.witnesses + 4 * i + j
def tests (D : Input) : List Test :=
  (List.range D.lines).map (fun i => (support D i 0, support D i 1, support D i 2, support D i 3)) ++
  D.signs.map (fun (i,v,b) => (support D i 0, support D i 1, v, support D i (if b then 3 else 2)))

def Test.points : Test → List ℕ
  | (a,b,c,d) => [a,b,c,d]

def uses (D : Input) : List ℕ := (tests D).flatMap Test.points

theorem test_count (D : Input) : (tests D).length = D.lines + D.signs.length := by
  simp [tests]

theorem use_count (D : Input) : (uses D).length = 4*(tests D).length := by
  have sz (t : Test) : (Test.points t).length = 4 := by rcases t with ⟨a,b,c,d⟩; rfl
  rw [uses,List.length_flatMap]
  simp [sz,List.map_const',Nat.mul_comm]

/-- A scan of the use list produces the indices of exactly one base point. -/
def fiber (xs : List ℕ) (x : ℕ) : List ℕ :=
  ((List.range xs.length).filter (fun i => xs[i]? == some x))

theorem mem_fiber (xs : List ℕ) (x i : ℕ) :
    i ∈ fiber xs x ↔ xs[i]? = some x := by
  simp only [fiber,List.mem_filter,List.mem_range,beq_iff_eq]
  exact ⟨And.right,fun h => ⟨(List.getElem?_eq_some_iff.mp h).choose,h⟩⟩

theorem fiber_nodup (xs : List ℕ) (x : ℕ) : (fiber xs x).Nodup :=
  List.Nodup.filter _ List.nodup_range

def rank (xs : List ℕ) (x i : ℕ) := (fiber xs x).idxOf i

theorem rank_valid (xs : List ℕ) {x i : ℕ} (h : xs[i]? = some x) :
    rank xs x i < (fiber xs x).length ∧ (fiber xs x)[rank xs x i]? = some i := by
  have mem := (mem_fiber xs x i).mpr h
  exact ⟨List.idxOf_lt_length_iff.mpr mem,List.getElem?_idxOf mem⟩

theorem select_rank (xs : List ℕ) (x : ℕ) (k : Fin (fiber xs x).length) :
    rank xs x (fiber xs x)[k.val] = k.val :=
  List.idxOf_getElem (fiber_nodup xs x) k.val k.isLt

/-- The ordered neighbors of a use, keeping global use IDs in the rows. -/
def neighbors (xs : List ℕ) (x i : ℕ) : Bool × Option ℕ :=
  let ids := fiber xs x
  let k := ids.idxOf i
  (k == 0, ids[k+1]?)

def corner (B u kind j : ℕ) := B + 9*u + 3*kind + j

def triple (B u kind : ℕ) (sign : ℕ → Bool) : List Sign :=
  (List.range 3).map (fun j => (corner B u kind j,sign j))

def copyRowsFrom (B x i : ℕ) (adj : Bool × Option ℕ) : List (List Sign) :=
  let (first,next) := adj
  (List.range 3).map fun r =>
    (if first then [(x,false)] else triple B i 0 (fun _ => false)) ++
    (next.toList.flatMap fun u => triple B u 0 (fun j => r != j)) ++
    triple B i 1 (fun j => r != j) ++ triple B i 2 (fun j => r == j)

def copyRows (B : ℕ) (xs : List ℕ) (x i : ℕ) : List (List Sign) :=
  copyRowsFrom B x i (neighbors xs x i)

/-- With bit zero positive, exclude the all-equal mask and the AB/CD split. -/
def masks : List ℕ := [1,5,7,9,11,13]

def testRows (B t : ℕ) : List (List Sign) :=
  masks.map fun code => (List.range 4).flatMap fun k =>
    triple B (4*t+k) 1 (fun _ => code.testBit k)

theorem copy_count (B : ℕ) (xs : List ℕ) (x i : ℕ) : (copyRows B xs x i).length = 3 := by
  simp [copyRows,copyRowsFrom]

theorem test_rows_count (B t : ℕ) : (testRows B t).length = 6 := by rfl

def table (D : Input) : List (List Sign) :=
  let B := baseCount D
  let xs := uses D
  (xs.zipIdx.flatMap fun (x,i) => copyRows B xs x i) ++
    ((List.range (tests D).length).flatMap (testRows B))

theorem table_count (D : Input) : (table D).length = 18*(tests D).length := by
  simp [table,List.length_flatMap,copy_count,test_rows_count,List.map_const',use_count,Nat.mul_comm]
  omega

private theorem copy_width (B : ℕ) (xs : List ℕ) (x i : ℕ) (r : List Sign)
    (mem : r ∈ copyRows B xs x i) : r.length ≤ 12 := by
  unfold copyRows copyRowsFrom at mem
  split at mem
  rename_i _ first next _
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
  cases first <;> cases next <;> simp [triple]

theorem table_width (D : Input) (r : List Sign) (mem : r ∈ table D) : r.length ≤ 12 := by
  rcases List.mem_append.mp mem with h|h
  · obtain ⟨⟨x,i⟩,_,e⟩ := List.mem_flatMap.mp h
    exact copy_width _ _ _ _ r e
  · obtain ⟨t,_,e⟩ := List.mem_flatMap.mp h
    obtain ⟨mask,_,rfl⟩ := List.mem_map.mp e
    simp [triple,List.length_flatMap,List.map_const']


open Arrangement.Serial (getC getC_eq)

/-- Visit the candidate use positions, charging the list lookup at each one. -/
def fiberScan (xs : List ℕ) (x : ℕ) : List ℕ → List ℕ × ℕ
  | [] => ([],0)
  | i :: rest =>
    let (found,steps) := getC xs i
    let (ids,tailSteps) := fiberScan xs x rest
    (if found == some x then i :: ids else ids, steps + 2 + tailSteps)

theorem fiberScan_spec (xs : List ℕ) (x : ℕ) (candidates : List ℕ) :
    (fiberScan xs x candidates).1 = candidates.filter (fun i => xs[i]? == some x) := by
  induction candidates with
  | nil => rfl
  | cons i rest ih =>
    simp only [fiberScan, (getC_eq xs i).1, ih, List.filter_cons]

theorem fiberScan_steps (xs : List ℕ) (x : ℕ) (candidates : List ℕ)
    (within : ∀ i ∈ candidates, i < xs.length) :
    (fiberScan xs x candidates).2 ≤ candidates.length * (xs.length+2) := by
  induction candidates with
  | nil => simp [fiberScan]
  | cons i rest ih =>
    have hi := within i List.mem_cons_self
    have z := (getC_eq xs i).2
    have tail := ih (fun j hj => within j (List.mem_cons_of_mem _ hj))
    simp only [fiberScan,List.length_cons,Nat.add_mul,one_mul]
    omega

def rankScan (u : ℕ) : List ℕ → ℕ × ℕ
  | [] => (0,0)
  | i :: rest =>
    if i = u then (0,1) else
      let (pos,steps) := rankScan u rest
      (pos+1,steps+1)

theorem rankScan_spec (u : ℕ) (ids : List ℕ) :
    (rankScan u ids).1 = ids.idxOf u ∧ (rankScan u ids).2 ≤ ids.length := by
  induction ids with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons i rest ih =>
    by_cases h : i = u
    · subst i
      simp [rankScan]
    · simp [rankScan,h,ih.1,ih.2]

def neighborsWithCost (xs : List ℕ) (x i : ℕ) : (Bool × Option ℕ) × ℕ :=
  let (ids,scan) := fiberScan xs x (List.range xs.length)
  let (k,search) := rankScan i ids
  let (next,lookup) := getC ids (k+1)
  ((k == 0,next),scan+search+lookup+1)

theorem neighbors_spec (xs : List ℕ) (x i : ℕ) :
    (neighborsWithCost xs x i).1 = neighbors xs x i ∧
    (neighborsWithCost xs x i).2 ≤ xs.length*(xs.length+4)+3 := by
  let ids := List.filter (fun j => xs[j]? == some x) (List.range xs.length)
  let k := ids.idxOf i
  have e : (fiberScan xs x (List.range xs.length)).1 = ids := fiberScan_spec _ _ _
  have hm := (fiberScan_steps xs x (List.range xs.length) (fun _ => List.mem_range.mp))
  rw [List.length_range] at hm
  have len : ids.length ≤ xs.length :=
    (List.length_filter_le _ _).trans_eq List.length_range
  have seek := rankScan_spec i ids
  have atNext := (getC_eq ids (k+1))
  have hk : k ≤ ids.length := List.idxOf_le_length
  constructor
  · simp only [neighborsWithCost,e,seek.1,atNext.1,neighbors,fiber,ids,k]
  · change (fiberScan xs x (List.range xs.length)).2 + _ + _ + 1 ≤ _
    rw [e,seek.1]
    change _ + (rankScan i ids).2 + (getC ids (k+1)).2 + 1 ≤ _
    rw [show xs.length+4 = xs.length+2+2 by omega,Nat.mul_add,Nat.mul_comm xs.length 2]
    omega

abbrev Edge := ℕ × ℕ × ℕ

def rowEdges (B w i : ℕ) (r : List Sign) : List Edge :=
  let c := B+4*i
  let q := r.length+1
  [(c,c+1,w),(c+2,c+3,1),(c,c+2,q),(c,c+3,q)] ++
    (r.flatMap fun (v,sgn) => [(v,c,1),(v,c+(if sgn then 3 else 2),1)])

theorem rowEdges_length (B w i : ℕ) (r : List Sign) :
    (rowEdges B w i r).length = 4+2*r.length := by
  simp [rowEdges,List.length_flatMap,List.map_const',Nat.mul_comm]
  omega

def weightSum (rows : List (List Sign)) := (rows.map List.length).sum
def coreWeight (rows : List (List Sign)) := (4*weightSum rows + 3*rows.length)^2 + 1

def graphEdges (B : ℕ) (rows : List (List Sign)) : List Edge :=
  let w := coreWeight rows
  rows.zipIdx.flatMap (fun (r,i) => rowEdges B w i r)

theorem graphEdges_length (B : ℕ) (rows : List (List Sign)) :
    (graphEdges B rows).length = 4*rows.length + 2*weightSum rows := by
  simp only [graphEdges,List.length_flatMap,rowEdges_length,weightSum]
  induction rows generalizing B with
  | nil => rfl
  | cons r rows ih =>
    simp only at ih ⊢
    have h (k : ℕ) : ((rows.zipIdx k).map (fun ri => 4+2*ri.1.length)).sum =
        4*rows.length+2*(rows.map List.length).sum := by
      clear ih
      induction rows generalizing k with
      | nil => simp
      | cons a rest ind => simp [List.zipIdx,ind,Nat.mul_add]; omega
    simp [List.zipIdx,h,Nat.mul_add]
    omega

def twiceThreshold (m s w : ℕ) : ℕ :=
  m*(m-1)*w^2 + 2*w*(s+m+(m-1)*(3*s+2*m))

structure Output where
  vertices : ℕ
  edges : List Edge
  twiceCutoff : ℕ

def emit (D : Input) (rs : List (List Sign)) : Output :=
  let B := baseCount D + 9*(uses D).length
  ⟨B+4*rs.length, graphEdges B rs, twiceThreshold rs.length (weightSum rs) (coreWeight rs)⟩

def compile (D : Input) : Output := emit D (table D)

theorem vertex_count (D : Input) :
    (compile D).vertices = D.witnesses + 4*D.lines + 108*(D.lines+D.signs.length) := by
  simp [compile,emit,baseCount,use_count,table_count,test_count]
  omega

theorem table_signs_le (D : Input) : weightSum (table D) ≤ 12*(table D).length := by
  unfold weightSum
  have z := List.sum_le_card_nsmul ((table D).map List.length) 12 (by
    intro n hn
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hn
    exact table_width D r hr)
  simpa [smul_eq_mul,Nat.mul_comm] using z

theorem edge_count_le (D : Input) :
    (compile D).edges.length ≤ 504*(D.lines+D.signs.length) := by
  have hs := table_signs_le D
  rw [table_count,test_count] at hs
  simp only [compile,emit,graphEdges_length,table_count,test_count]
  omega

def scanSteps (D : Input) : ℕ :=
  ((uses D).zipIdx.map fun (x,i) => (neighborsWithCost (uses D) x i).2).sum

theorem scanSteps_le (D : Input) :
    scanSteps D ≤ (uses D).length*((uses D).length*((uses D).length+4)+3) := by
  unfold scanSteps
  have h := List.sum_le_card_nsmul
    ((uses D).zipIdx.map fun (x,i) => (neighborsWithCost (uses D) x i).2)
    ((uses D).length*((uses D).length+4)+3) (by
    intro n hn
    obtain ⟨⟨x,i⟩,_,rfl⟩ := List.mem_map.mp hn
    exact (neighbors_spec _ _ _).2)
  simpa only [List.length_map,List.length_zipIdx,smul_eq_mul,Nat.mul_comm] using h

/-- Count input and use visits, charged neighbor searches, row and sign
emissions, and output vertices and weighted edges. The constant covers
fixed work per visit, including the arithmetic on indices and weights. -/
def emissionBudget (D : Input) (rs : List (List Sign)) (out : Output) : ℕ :=
  30*((tests D).length + (uses D).length +
    rs.length + weightSum rs + out.vertices + out.edges.length + 1)

def steps (D : Input) : ℕ := scanSteps D + emissionBudget D (table D) (compile D)

/-- Share each charged neighbor scan between its three copy rows and its
contribution to the counter. -/
def chargedTable (D : Input) : List (List Sign) × ℕ :=
  let B := baseCount D
  let xs := uses D
  let blocks := xs.zipIdx.map fun (x,i) =>
    let (adj,cost) := neighborsWithCost xs x i
    (copyRowsFrom B x i adj,cost)
  (blocks.flatMap Prod.fst ++ (List.range (tests D).length).flatMap (testRows B),
    (blocks.map Prod.snd).sum)

theorem chargedTable_spec (D : Input) : chargedTable D = (table D,scanSteps D) := by
  unfold chargedTable table scanSteps
  simp only [List.flatMap_map,List.map_map]
  congr 1
  · congr 1
    apply List.flatMap_congr
    rintro ⟨x,i⟩ _
    change copyRowsFrom (baseCount D) x i (neighborsWithCost (uses D) x i).1 = _
    rw [(neighbors_spec _ _ _).1]
    rfl

def compileCharged (D : Input) : Output × ℕ :=
  let (rs,cost) := chargedTable D
  let out := emit D rs
  (out,cost+emissionBudget D rs out)

theorem compileCharged_spec (D : Input) : compileCharged D = (compile D,steps D) := by
  unfold compileCharged
  rw [chargedTable_spec]
  rfl

theorem steps_le (D : Input) :
    let t := D.lines+D.signs.length
    steps D ≤ 4*t*(4*t*(4*t+4)+3) + 30*(D.witnesses+855*t+1) := by
  have hs := scanSteps_le D
  rw [use_count,test_count] at hs
  have hsigns := table_signs_le D
  rw [table_count,test_count] at hsigns
  have hedges := edge_count_le D
  simp only [steps,emissionBudget,test_count,use_count,table_count,vertex_count]
  omega

/-- A computable numbering of each fiber, with no choice over finite types. -/
def fiberNumber (xs : List ℕ) (x : ℕ) :
    {i : ℕ // xs[i]? = some x} ≃ Fin (fiber xs x).length where
  toFun u := ⟨rank xs x u, (rank_valid xs u.property).1⟩
  invFun k := ⟨(fiber xs x)[k.val],
    (mem_fiber xs x _).mp (List.getElem_mem _)⟩
  left_inv u := by
    apply Subtype.ext
    have h := (rank_valid xs u.property).2
    rw [List.getElem?_eq_getElem (rank_valid xs u.property).1] at h
    exact Option.some.inj h
  right_inv k := Fin.ext (select_rank xs x k)

variable {I V : Type}

/-- The natural-number endpoint encoding for the four weighted graph vertex kinds. -/
def vertexNumber (B : ℕ) (rn : I → ℕ) (vn : V → ℕ) : Weighted.Node I V → ℕ
  | .inl v => vn v
  | .inr (r,.inl false) => B+4*rn r
  | .inr (r,.inl true) => B+4*rn r+1
  | .inr (r,.inr false) => B+4*rn r+2
  | .inr (r,.inr true) => B+4*rn r+3

def rowLabels (W : I → Row V) (i : I) (readers : List ↥(W i).R) :
    List (Weighted.Label W) :=
  [.inl i,.inr ⟨i,.inl (.inl ())⟩,.inr ⟨i,.inl (.inr false)⟩,.inr ⟨i,.inl (.inr true)⟩] ++
    (readers.flatMap fun v => [.inr ⟨i,.inr (v,false)⟩,.inr ⟨i,.inr (v,true)⟩])

/-- Given the enumeration of the readers, the emitted row consists of precisely
the weighted gadget's edges, with the same endpoints and weights. -/
theorem row_encoding (B w : ℕ) (rn : I → ℕ) (vn : V → ℕ)
    (W : I → Row V) (i : I) (readers : List ↥(W i).R)
    (size : readers.length = (W i).R.card) :
    rowEdges B w (rn i) (readers.map fun v => (vn v.val,(W i).pos v.val)) =
      (rowLabels W i readers).map (fun e =>
        (vertexNumber B rn vn (Weighted.graph W e).1,vertexNumber B rn vn (Weighted.graph W e).2,
         Weighted.weights W (fun _ => w) e)) := by
  simp only [rowEdges,rowLabels,List.length_map,size,List.map_append,List.map_cons,List.map_nil,
    List.map_flatMap,List.flatMap_map,Weighted.graph,Weighted.weights,
    Weighted.hubs,Weighted.aux,Weighted.rate,Sum.elim_inl,Sum.elim_inr,vertexNumber]
  congr 1
  apply List.flatMap_congr
  intro v _
  cases (W i).pos v.val <;> rfl

open scoped Classical
open Finset
variable [Fintype I]

private theorem off_diagonal (f : I → ℝ) :
    (∑ i, ∑ j, if i = j then 0 else f j) = ((Fintype.card I - 1 : ℕ):ℝ) * ∑ j, f j := by
  rw [sum_comm, mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  have eq : (univ.filter fun i : I => i ≠ j) = univ.erase j := by ext i; simp
  have t := sum_filter (s:=(univ : Finset I)) (p:=fun i => i ≠ j) (f:=fun _ => f j)
  rw [eq,sum_const,card_erase_of_mem (mem_univ j),card_univ,nsmul_eq_mul] at t
  rw [t]
  exact sum_congr rfl fun i _ => by by_cases e : i = j <;> simp [e]

/-- The formula emitted with the graph is twice the weighted reference
threshold. It uses row and sign counts and works also for an empty table. -/
theorem threshold_encoding (W : I → Row V) (w : ℕ) :
    (twiceThreshold (Fintype.card I) (∑ i, (W i).R.card) w : ℝ) =
      2*Weighted.reference W (fun _ => w) := by
  have off := off_diagonal (fun _ : I => (w:ℝ)*w)
  have core := show 2*Weighted.top (fun _ : I => w) =
      ((Fintype.card I - 1 : ℕ):ℝ)*((Fintype.card I:ℝ)*w*w) by
    unfold Weighted.top
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),off]
    simp only [sum_const,card_univ,nsmul_eq_mul]
    ring
  have diagonal : (∑ i, ∑ j, if i = j then Weighted.inner (W j) else 0) =
      ∑ j, Weighted.inner (W j) := by
    rw [sum_comm]
    simp
  have a : (∑ i, ∑ j, Weighted.allowance W i j) =
      (∑ j, Weighted.inner (W j)) + ((Fintype.card I - 1 : ℕ):ℝ)*∑ j, Weighted.outer (W j) := by
    have split (i j : I) : Weighted.allowance W i j =
        (if i = j then Weighted.inner (W j) else 0) +
          (if i = j then 0 else Weighted.outer (W j)) := by
      by_cases e : i = j <;> simp [Weighted.allowance,e]
    simp only [split,sum_add_distrib,diagonal,off_diagonal]
  unfold twiceThreshold Weighted.reference
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sum, ← mul_sum]
  simp only [mul_add,core,a,Weighted.inner,Weighted.outer,sum_add_distrib,sum_const,
    card_univ,nsmul_eq_mul,← mul_sum]
  ring


theorem masks_spec : ∀ s : Fin 4 → Bool,
    (∃ code : Fin 16, code.val ∈ masks ∧ ∀ k : Fin 4, code.val.testBit k.val = s k) ↔
      s 0 = true ∧ ¬ Excl s := by decide +kernel

def Input.WellFormed (D : Input) : Prop :=
  ∀ i v s, (i,v,s) ∈ D.signs → i < D.lines ∧ v < D.witnesses

private theorem base_label_lt (D : Input) (h : D.WellFormed) (x : ℕ) (hx : x ∈ uses D) :
    x < baseCount D := by
  obtain ⟨t,ht,hx⟩ := List.mem_flatMap.mp hx
  have support_lt {i j : ℕ} (hi : i < D.lines) (hj : j < 4) : support D i j < baseCount D := by
    unfold support baseCount
    omega
  rcases List.mem_append.mp ht with ht|ht
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
    have he := List.mem_range.mp hi
    simp only [Test.points,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact support_lt he (by decide)
  · obtain ⟨⟨i,v,b⟩,hi,rfl⟩ := List.mem_map.mp ht
    have ⟨il,vl⟩ := h i v b hi
    simp only [Test.points,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact support_lt il (by decide)
    · exact support_lt il (by decide)
    · unfold baseCount
      omega
    · exact support_lt il (by cases b <;> decide)

private theorem triple_bounded {B u M kind : ℕ} (hu : u < M) (hk : kind < 3)
    (s : ℕ → Bool) (v : Sign) (hv : v ∈ triple B u kind s) : v.1 < B+9*M := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
  have hj := List.mem_range.mp hj
  unfold corner
  omega

private theorem zip_bounds {α : Type} {xs : List α} {x : α} {i : ℕ} (h : (x,i) ∈ xs.zipIdx) :
    i < xs.length ∧ x ∈ xs := by
  have e := List.mk_mem_zipIdx_iff_getElem?.mp h
  obtain ⟨hi,ex⟩ := List.getElem?_eq_some_iff.mp e
  exact ⟨hi,ex ▸ List.getElem_mem hi⟩

private theorem next_bounded {xs : List ℕ} {x i u : ℕ}
    (h : (neighbors xs x i).2 = some u) : u < xs.length := by
  have e : (fiber xs x)[(fiber xs x).idxOf i + 1]? = some u := h
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp e
  have t := (mem_fiber xs x _).mp (List.getElem_mem hi)
  exact (List.getElem?_eq_some_iff.mp t).choose

theorem sign_labels_bounded (D : Input) (wf : D.WellFormed) (r : List Sign) (hr : r ∈ table D)
    (v : Sign) (hv : v ∈ r) : v.1 < baseCount D + 9*(uses D).length := by
  rcases List.mem_append.mp hr with hr|hr
  · obtain ⟨⟨x,i⟩,hi,e⟩ := List.mem_flatMap.mp hr
    obtain ⟨ii,ix⟩ := zip_bounds hi
    change r ∈ copyRows (baseCount D) (uses D) x i at e
    unfold copyRows copyRowsFrom at e
    split at e
    rename_i _ first next ne
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp e
    simp only [List.mem_append] at hv
    rcases hv with ((h|h)|h)|h
    · cases first
      · exact triple_bounded ii (by decide) _ v h
      · have ve : v = (x,false) := by simpa using h
        subst v
        exact (base_label_lt D wf x ix).trans_le (Nat.le_add_right _ _)
    · obtain ⟨u,hu,hv⟩ := List.mem_flatMap.mp h
      have eu : next = some u := by simpa [Option.mem_toList] using hu
      have en : (neighbors (uses D) x i).2 = some u := by rw [ne,eu]
      exact triple_bounded (next_bounded en) (by decide) _ v hv
    · exact triple_bounded ii (by decide) _ v h
    · exact triple_bounded ii (by decide) _ v h
  · obtain ⟨i,hi,e⟩ := List.mem_flatMap.mp hr
    obtain ⟨code,_,rfl⟩ := List.mem_map.mp e
    obtain ⟨k,hk,h⟩ := List.mem_flatMap.mp hv
    have ki := List.mem_range.mp hk
    have ii := List.mem_range.mp hi
    refine triple_bounded (kind:=1) ?_ (by decide) _ v h
    rw [use_count]
    omega

theorem endpoints_bounded (D : Input) (wf : D.WellFormed) (e : Edge) (he : e ∈ (compile D).edges) :
    e.1 < (compile D).vertices ∧ e.2.1 < (compile D).vertices := by
  let B := baseCount D + 9*(uses D).length
  obtain ⟨⟨r,i⟩,hi,he⟩ := List.mem_flatMap.mp he
  have ⟨ir,hr⟩ := zip_bounds hi
  change e ∈ rowEdges B (coreWeight (table D)) i r at he
  change e.1 < B+4*(table D).length ∧ e.2.1 < B+4*(table D).length
  rcases List.mem_append.mp he with he|he
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact ⟨by dsimp; omega,by dsimp; omega⟩
  · obtain ⟨⟨v,b⟩,hv,he⟩ := List.mem_flatMap.mp he
    have low : v < B := sign_labels_bounded D wf r hr (v,b) hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl
    · exact ⟨by dsimp; omega,by dsimp; omega⟩
    · cases b <;> exact ⟨by dsimp; omega,by dsimp; omega⟩

end MRCN.Incidence.Compute
