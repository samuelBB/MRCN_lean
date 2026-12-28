import MRCN.PermutationRuntime

set_option autoImplicit false
namespace MRCN.Split.PermutationOrder

open FairBits BitScorer PermutationRuntime

/-- Decode a small position to a unary count. The copies are priced by the
lengths of the two tally spines. -/
def position : (w : ℕ) → Word w → ℕ × ℕ
  | 0, _ => (0,1)
  | w+1, x =>
    let t := position w x.2
    (x.1.val + 2*t.1, t.2+2*t.1+3)

theorem position_value (w : ℕ) (x : Word w) :
    (position w x).1 = value w x := by
  induction w with
  | zero => rfl
  | succ w ih => simp [position,value,ih]

theorem position_cost (w : ℕ) (x : Word w) :
    (position w x).2 ≤ 1+w*(value w x+3) := by
  induction w with
  | zero => simp [position]
  | succ w ih =>
    have e := ih x.2
    have m := Nat.mul_le_mul_left w (show value w x.2+3 ≤ value (w+1) x+3 by rw [value]; omega)
    simp only [position,position_value,Nat.add_mul,Nat.one_mul]
    have q := Nat.le_add_left (2*value w x.2) x.1.val
    change (position w x.2).2 + 2*value w x.2+3 ≤
      1+(w*(value (w+1) x+3)+(value (w+1) x+3))
    simp only [value] at m ⊢
    omega

/-- Replace a position, returning the removed label. -/
def replace {α : Type} (x : α) : ℕ → List α → Option (α × List α) × ℕ
  | _, [] => (none,1)
  | 0, y :: ys => (some (y,x :: ys),2)
  | k+1, y :: ys =>
    let t := replace x k ys
    (t.1.map fun (old,tail) => (old,y :: tail),t.2+2)

theorem replace_value {α : Type} (x : α) (xs : List α) (k : ℕ) (h : k < xs.length) :
    (replace x k xs).1 = some (xs[k],xs.set k x) := by
  induction xs generalizing k with
  | nil => simp at h
  | cons y ys ih =>
    cases k with
    | zero => rfl
    | succ k => simp [replace, ih k (by simpa using h)]

theorem replace_cost {α : Type} (x : α) (xs : List α) (k : ℕ) :
    (replace x k xs).2 ≤ 2*(k+1) := by
  induction k generalizing xs with
  | zero => cases xs <;> simp [replace]
  | succ k ih =>
    cases xs with
    | nil => simp [replace]; omega
    | cons y ys => have b := ih ys; simp [replace]; omega

def swapHead {α : Type} : ℕ → List α → List α × ℕ
  | _, [] => ([],1)
  | 0, x :: xs => (x :: xs,1)
  | k+1, x :: xs =>
    let t := replace x k xs
    ((t.1.map fun (y,ys) => y :: ys).getD (x :: xs), t.2+2)

theorem swapHead_cost {α : Type} (xs : List α) (k : ℕ) : (swapHead k xs).2 ≤ 2*(k+1)+2 := by
  cases xs with
  | nil => cases k <;> simp [swapHead]
  | cons x xs =>
    cases k with
    | zero => simp [swapHead]
    | succ k => have b := replace_cost x xs k; simp [swapHead]; omega

private theorem swapHead_formula {α : Type} (xs : List α) (i : Fin xs.length) :
    (swapHead i.val xs).1 =
      List.ofFn (fun j : Fin xs.length => xs.get (Equiv.swap ⟨0, Nat.zero_lt_of_lt i.isLt⟩ i j)) := by
  cases xs with
  | nil => exact Fin.elim0 i
  | cons x xs =>
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [swapHead]
    · change (swapHead (k.val+1) (x :: xs)).1 = _
      rw [swapHead, replace_value x xs k.val k.isLt]
      simp only [Option.map_some,Option.getD_some,List.ofFn_succ]
      change _ = (x :: xs).get (Equiv.swap (0 : Fin (xs.length+1)) k.succ 0) :: _
      rw [Equiv.swap_apply_left]
      simp only [List.get_eq_getElem]
      congr 1
      apply List.ext_getElem
      · simp
      · intro j hj hl
        simp only [List.length_set] at hj
        rw [List.getElem_ofFn]
        by_cases e : j = k.val
        · subst j
          simp [Equiv.swap_apply_right]
        · rw [List.getElem_set_ne (Ne.symm e)]
          let j' : Fin xs.length := ⟨j,hj⟩
          have hzero : j'.succ ≠ 0 :=
            fun h => by simpa using congrArg Fin.val h
          have hk : j'.succ ≠ k.succ :=
            fun h => e (Nat.succ.inj (congrArg Fin.val h))
          change xs[j] = (x :: xs).get (Equiv.swap (0 : Fin (xs.length+1)) k.succ j'.succ)
          rw [Equiv.swap_apply_of_ne_of_ne hzero hk]
          rfl

/-- Apply the mixed-radix swaps from the smaller suffix back to the full list. -/
def assemble {α : Type} (w : ℕ) : List α → List (Word w) → List α × ℕ
  | [], _ => ([],1)
  | x :: xs, [] => (x :: xs,1)
  | x :: xs, d :: ds =>
    let tail := assemble w xs ds
    let index := position w d
    let result := swapHead index.1 (x :: tail.1)
    (result.1, tail.2+index.2+result.2+2)

private theorem inverse_step (n : ℕ) (c : ShuffleChoices (n+1)) (i : Fin (n+1)) :
    (shuffleEquiv (n+1) c).symm (Equiv.swap 0 c.1 i) =
      Fin.cases 0 (fun j => ((shuffleEquiv n c.2).symm j).succ) i := by
  apply (shuffleEquiv (n+1) c).injective
  rw [Equiv.apply_symm_apply]
  refine Fin.cases ?_ (fun j => ?_) i
  · change Equiv.swap 0 c.1 0 = Equiv.Perm.decomposeFin.symm (c.1,shuffleEquiv n c.2) 0
    simp
  · change Equiv.swap 0 c.1 j.succ = Equiv.Perm.decomposeFin.symm (c.1,shuffleEquiv n c.2)
      ((shuffleEquiv n c.2).symm j).succ
    simp [Equiv.Perm.decomposeFin_symm_apply_succ]

theorem assemble_value {α : Type} (w n : ℕ) (v : Fin n → α) (ds : List (Word w))
    (c : ShuffleChoices n) (h : ds.map (value w) = choiceDigits n c) :
    (assemble w (List.ofFn v) ds).1 =
      List.ofFn (fun i => v ((shuffleEquiv n c).symm i)) := by
  induction n generalizing ds with
  | zero => simp [assemble]
  | succ n ih =>
    cases ds with
    | nil => simp [choiceDigits] at h
    | cons d ds =>
      have digit : value w d = c.1.val := by simpa [choiceDigits] using (List.cons.inj h).1
      have tail : ds.map (value w) = choiceDigits n c.2 := (List.cons.inj h).2
      rw [List.ofFn_succ]
      simp only [assemble,position_value,digit,ih (fun j => v j.succ) ds c.2 tail]
      let u : Fin (n+1) → α := Fin.cases (v 0) (fun j => v (((shuffleEquiv n c.2).symm j).succ))
      have e : v 0 :: List.ofFn (fun j => v (((shuffleEquiv n c.2).symm j).succ)) = List.ofFn u := by
        simp [List.ofFn_succ,u]
      rw [e]
      have sw := swapHead_formula (List.ofFn u) (Fin.cast (List.length_ofFn.symm) c.1)
      change (swapHead c.1.val (List.ofFn u)).1 = _ at sw
      rw [sw]
      let e : (List.ofFn u).length = n+1 := List.length_ofFn
      rw [List.ofFn_congr e]
      apply congrArg List.ofFn
      funext i
      let f := finCongr e
      simp only [List.get_ofFn]
      change u (f (Equiv.swap ⟨0,_⟩ (f.symm c.1) (f.symm i))) = _
      rw [← f.injective.swap_apply, f.apply_symm_apply, f.apply_symm_apply]
      have hz : f ⟨0,by simp⟩ = 0 := rfl
      rw [hz]
      have hp := inverse_step n c (Equiv.swap 0 c.1 i)
      rw [Equiv.swap_apply_self] at hp
      calc
        u (Equiv.swap 0 c.1 i) = v (Fin.cases 0
            (fun j => ((shuffleEquiv n c.2).symm j).succ) (Equiv.swap 0 c.1 i)) := by
          generalize Equiv.swap 0 c.1 i = j
          cases j using Fin.cases <;> rfl
        _ = _ := congrArg v hp.symm

theorem assemble_cost {α : Type} (w : ℕ) (xs : List α) (ds : List (Word w)) (N : ℕ)
    (h : ∀ d ∈ ds, value w d ≤ N) :
    (assemble w xs ds).2 ≤ 1+xs.length*(w*(N+3)+2*N+7) := by
  induction xs generalizing ds with
  | nil => simp [assemble]
  | cons x xs ih =>
    cases ds with
    | nil => simp [assemble]
    | cons d ds =>
      have hd := h d List.mem_cons_self
      have rest := ih ds (fun z hz => h z (List.mem_cons_of_mem _ hz))
      have a := position_cost w d
      have swap := swapHead_cost (x :: (assemble w xs ds).1) (position w d).1
      have b := Nat.mul_le_mul_left w (show value w d+3 ≤ N+3 by omega)
      rw [position_value] at swap
      simp only [assemble,position_value,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega

/-- A rejected tape leaves the base in its original order. On acceptance the
rank digits drive the same swaps as the existing permutation equivalence. -/
def sampleOrder {α : Type} (base : List α) (s : ℕ) (bits : Word s) : List α × ℕ :=
  let draw := drawDigits base.length s bits
  match draw.1 with
  | none => (base,draw.2+1)
  | some ds =>
    let result := assemble (s+2) base ds
    (result.1,draw.2+result.2+1)

def tapePermutation (n s : ℕ) (bits : Word s) : Equiv.Perm (Fin n) :=
  ((FairBits.decode (2^s) n.factorial (wordIndex s bits)).map
    (fun i => shuffleEquiv n (choiceIndex n i))).getD (Equiv.refl _)

theorem sampleOrder_value {α : Type} (n : ℕ) (v : Fin n → α) (s : ℕ) (bits : Word s)
    (room : n.factorial ≤ 2^s) :
    (sampleOrder (List.ofFn v) s bits).1 =
      List.ofFn (fun i => v ((tapePermutation n s bits).symm i)) := by
  have h := drawDigits_value n s bits room
  simp only [sampleOrder,List.length_ofFn,tapePermutation]
  cases e : FairBits.decode (2^s) n.factorial (wordIndex s bits) with
  | none =>
    have t : (drawDigits n s bits).1 = none := by simpa [e, Option.map_eq_none_iff] using h
    simp [t]
  | some i =>
    cases u : (drawDigits n s bits).1 with
    | none => simp [u,e] at h
    | some ds =>
      have e := assemble_value (s+2) n v ds (choiceIndex n i) (by simpa [e,u] using h)
      simpa [u] using e

theorem choiceDigits_bound (n : ℕ) (c : ShuffleChoices n) :
    ∀ d ∈ choiceDigits n c, d ≤ n := by
  induction n with
  | zero => simp [choiceDigits]
  | succ n ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl | h
    · exact (Nat.le_of_lt_succ c.1.isLt).trans (Nat.le_succ n)
    · exact (ih c.2 d h).trans (Nat.le_succ _)

def orderBound (n s : ℕ) :=
  let w := s+2
  (n+1)^2*(10*w+4)+60*w^2+(n+1)*((n+1)^2*(10*w+4)+w+1+w*(17*w+4)+3) +
    n*(w*(n+3)+2*n+7)+3

theorem sampleOrder_cost {α : Type} (base : List α) (s : ℕ) (bits : Word s)
    (room : base.length.factorial ≤ 2^s) :
    (sampleOrder base s bits).2 ≤ orderBound base.length s := by
  let n := base.length
  have cost := drawDigits_cost n s bits
  have h := drawDigits_value n s bits room
  unfold sampleOrder orderBound
  dsimp only
  cases e : FairBits.decode (2^s) n.factorial (wordIndex s bits) with
  | none =>
    have t : (drawDigits n s bits).1 = none := by simpa [e,Option.map_eq_none_iff] using h
    rw [show (drawDigits base.length s bits).1 = none from t]
    dsimp [n] at cost ⊢
    omega
  | some i =>
    cases u : (drawDigits n s bits).1 with
    | none => simp [u,e] at h
    | some ds =>
      have hm : ds.map (value (s+2)) = choiceDigits n (choiceIndex n i) := by simpa [e,u] using h
      have ca := assemble_cost (s+2) base ds n (fun d hd => choiceDigits_bound n _ _
        (hm ▸ List.mem_map_of_mem hd))
      dsimp [n] at cost ca ⊢
      omega

/-- Request exactly one word of the computed width. The draw function is the
primitive fair-bit source. Charge one step per requested bit. -/
def cappedOrder {α : Type} (base : List α) (draw : (s : ℕ) → Word s) : List α × ℕ :=
  let q := samplerWidth base.length
  let order := sampleOrder base q.1 (draw q.1)
  (order.1, q.2 + q.1 + order.2 + 1)

set_option maxHeartbeats 800000 in
theorem cappedOrder_value {α : Type} (n : ℕ) (v : Fin n → α) (draw : (s : ℕ) → Word s) :
    (cappedOrder (List.ofFn v) draw).1 =
      List.ofFn (fun i => v ((tapePermutation n (FairBits.width n.factorial)
        (draw (FairBits.width n.factorial))).symm i)) := by
  unfold cappedOrder
  dsimp only
  rw [List.length_ofFn,samplerWidth_value]
  have enough := width_enough n.factorial
  have room : n.factorial ≤ 2^(FairBits.width n.factorial) := by omega
  exact sampleOrder_value n v (FairBits.width n.factorial) (draw _) room

theorem cappedOrder_cost {α : Type} (base : List α) (draw : (s : ℕ) → Word s) :
    (cappedOrder base draw).2 ≤
      let n := base.length
      (n+1)^2*(10*factorialWidth n+4)+2*factorialWidth n+16 +
        (n^2+16) + orderBound n (n^2+16) + 1 := by
  let n := base.length
  let s := FairBits.width n.factorial
  have h := perm_width n
  have widen : orderBound n s ≤ orderBound n (n^2+16) := by
    have hs : s ≤ n^2+16 := h
    dsimp [orderBound]
    gcongr
  have enough := width_enough n.factorial
  have room : base.length.factorial ≤ 2^s := by change n.factorial ≤ 2^s; change 10000*n.factorial ≤ 2^s at enough; omega
  have cost := sampleOrder_cost base s (draw s) room
  have widthCost := samplerWidth_cost n
  unfold cappedOrder
  dsimp only
  rw [samplerWidth_value]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add widthCost h) (cost.trans widen)) 1

end MRCN.Split.PermutationOrder
