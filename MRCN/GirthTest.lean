import MRCN.GirthCheck
import MRCN.GirthTape
import MRCN.ConnectedTape

/-! # The iterations of `GirthCheck` as numerical plans

`peelPlan` deletes vertices of low degree and `walkPlan` looks for short
cycles. Each keeps its marks in list 2, a list of zeros and ones whose length
is at most the square of the input length, and leaves its answer in list 4 or 5. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Num
open Finset (range)
open Charge DenseOut Split.Cert
open Exp
open scoped Classical

/-! ## Repeated assignments -/

/-- The list consists of zeros and ones and is at most quadratic. -/
def Short (c : Emit) : Prop := ∀ D : Store, (c.out D []).length ≤ (D 0).length*(D 0).length ∧ ∀ x ∈ c.out D [], x ≤ 1

theorem Plan.Good.repeat {k : Exp} {c : Emit} (h : Short c) : (Plan.iter k (.set 2 c)).Good := by
  refine ⟨.input*.input + .input + 1, fun n M hM => ?_⟩
  simp only [Bd.add, Bd.mul, Bd.input, Bd.one]
  have f0 := hM.mono (show n ≤ n*n+n+1 by omega)
  have key (i : ℕ) : Fits (n*n+n+1) ((Plan.set 2 c).run^[i] M) ∧ (Plan.set 2 c).run^[i] M 0 = M 0 := by
    induction i with
    | zero => exact ⟨f0, rfl⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨a, b⟩ := h ((Plan.set 2 c).run^[i] M)
      refine ⟨ih.1.set ?_ fun x hx => (b x hx).trans_lt (Nat.one_lt_two_pow (by omega)), (Function.update_of_ne (by decide) _ _).trans ih.2⟩
      rw [ih.2] at a
      have := (hM 0).1
      have := Nat.mul_le_mul this this
      omega
  exact ⟨⟨f0, fun i _ => (key i).1⟩, (key _).1⟩

/-- An invariant of a repeated assignment to list 2. -/
theorem repeat_run {c : Emit} (I : ℕ → List ℕ → Prop) (M : Store) (h0 : I 0 (M 2))
    (step : ∀ t D, D 0 = M 0 → I t (D 2) → I (t+1) (c.out D [])) (k : ℕ) :
    ∃ l, I k l ∧ (Plan.set 2 c).run^[k] M = Function.update M 2 l := by
  induction k with
  | zero => exact ⟨M 2, h0, (Function.update_eq_self _ _).symm⟩
  | succ k ih =>
    obtain ⟨l, a, b⟩ := ih
    rw [Function.iterate_succ_apply', b]
    exact ⟨_, step k _ (Function.update_of_ne (by decide) _ _) (by rwa [Function.update_self]), Function.update_idem _ _ _⟩

/-! ## Values of tests -/

section
variable {M : Store} {s : List ℕ} {a b n : Exp}
theorem no_val : (no a).val M s = if a.Tr M s then 0 else 1 := by
  by_cases h : a.val M s = 0 <;> simp [no, val, Tr, h]
theorem either_val : (either a b).val M s = if a.Tr M s ∨ b.Tr M s then 1 else 0 := by
  rw [either, no_val, tr_and, tr_no, tr_no]
  by_cases h : a.Tr M s <;> by_cases g : b.Tr M s <;> simp [h, g]
theorem tr_either : (either a b).Tr M s ↔ a.Tr M s ∨ b.Tr M s := by
  rw [either, tr_no, tr_and, tr_no, tr_no]; tauto
/-- Some value of variable 0 below n passes. -/
def any (n b : Exp) : Exp := no (.all n (no b))
theorem tr_any : (any n b).Tr M s ↔ ∃ i < n.val M s, b.Tr M (i :: s) := by
  simp only [any, tr_no, tr_all]; push_neg; rfl
end

theorem grid_out (A B : ℕ) (f : ℕ → ℕ → ℕ) :
    ((List.range A).flatMap fun s => (List.range B).flatMap fun i => [f s i]).length = A*B ∧
    ∀ s < A, ∀ i < B, ((List.range A).flatMap fun s => (List.range B).flatMap fun i => [f s i]).getD (s*B+i) 0 = f s i := by
  induction A with
  | zero => simp
  | succ A ih =>
    obtain ⟨l, h⟩ := ih
    obtain ⟨u, v⟩ := list_out B (f A)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine ⟨by rw [List.length_append, l, u, Nat.succ_mul], fun s hs i hi => ?_⟩
    rcases Nat.lt_or_ge s A with q | q
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [l]; have := Nat.mul_le_mul_right B (Nat.succ_le_of_lt q); rw [Nat.succ_mul] at this; omega),
        ← List.getD_eq_getElem?_getD]
      exact h s q i hi
    · obtain rfl : s = A := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [l]; omega), l, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
      exact v i hi

end MRCN.Num

namespace MRCN.Girth
open Num Num.Exp DenseOut Charge Split.Cert
open Split hiding no
open Planar (joined)
open scoped Classical

/-! ## The plans -/

/-- Edge f has the vertex of position e. -/
def meetE (f e : Exp) : Exp := either (eq (tailAt f) (endN e)) (eq (headAt f) (endN e))
/-- List 2 marks the positions whose vertex is alive. -/
def peelE : Emit := .each nEnds (.one (.and (get 2 (var 0)) (no (lt (.sum nEdges
  (.and (meetE (var 0) (var 1)) (.and (get 2 (mul (num 2) (var 0))) (get 2 (add (mul (num 2) (var 0)) (num 1)))))) (num 3)))))
def peelPlan : Plan := .seq (.set 2 (.each nEnds (.one (num 1)))) (.seq (.iter (len 0) (.set 2 peelE))
  (.set 4 (.one (.all nEnds (no (get 2 (var 0)))))))

def cellE (e i : Exp) : Exp := get 2 (add (mul e nEnds) i)
/-- Row e of list 2 marks the positions near the first end of edge e. -/
def walkE : Emit := .each nEdges (.each nEnds (.one (either (cellE (var 1) (var 0)) (any nEdges (.and (no (eq (var 0) (var 2)))
  (either (.and (cellE (var 2) (mul (num 2) (var 0))) (eq (headAt (var 0)) (endN (var 1))))
    (.and (cellE (var 2) (add (mul (num 2) (var 0)) (num 1))) (eq (tailAt (var 0)) (endN (var 1))))))))))
def cutE (a b g : ℕ) : Exp := .sum (len 0) (either (lt (var 0) (num g)) (lt (powE (var 0) b) (powE (get 0 (num 0)) a)))
def walkPlan (a b g : ℕ) : Plan := .seq (.set 2 (.each nEdges (.each nEnds (.one (eq (endN (var 0)) (tailAt (var 1)))))))
  (.seq (.iter (sub (cutE a b g) (num 2)) (.set 2 walkE))
    (.set 5 (.one (.all nEdges (no (cellE (var 0) (add (mul (num 2) (var 0)) (num 1))))))))

theorem ends_le (D : Store) (s : List ℕ) : nEnds.val D s ≤ (D 0).length := by simp [nEnds, val]
theorem count_le (D : Store) (s : List ℕ) : nEdges.val D s ≤ (D 0).length := by simp only [nEdges, val]; omega

theorem peel_short : Short peelE := by
  intro D
  obtain ⟨a, -⟩ := list_out (nEnds.val D []) fun i => (Exp.and (get 2 (var 0)) (no (lt (.sum nEdges
    (.and (meetE (var 0) (var 1)) (.and (get 2 (mul (num 2) (var 0))) (get 2 (add (mul (num 2) (var 0)) (num 1)))))) (num 3)))).val D [i]
  refine ⟨a.le.trans ((ends_le D []).trans (Nat.le_mul_self _)), fun x hx => ?_⟩
  simp only [peelE, Emit.out, List.mem_flatMap, List.mem_singleton] at hx
  obtain ⟨i, -, rfl⟩ := hx
  rw [and_val]; split <;> omega

theorem walk_short : Short walkE := by
  intro D
  constructor
  · refine le_of_eq_of_le (grid_out (nEdges.val D []) ((D 0).length - 2) fun s i => _).1 ?_
    exact Nat.mul_le_mul (count_le D []) (Nat.sub_le _ _)
  · intro x hx
    simp only [walkE, Emit.out, List.mem_flatMap, List.mem_singleton] at hx
    obtain ⟨i, -, j, -, rfl⟩ := hx
    rw [either_val]; split <;> omega

theorem cut_fine (a b g : ℕ) : (cutE a b g).fine = true := by
  have h1 := powE_fine (show (var 0).fine = true from rfl) b
  have h2 := powE_fine (show (get 0 (num 0)).fine = true from rfl) a
  simp [cutE, either, Exp.and, Exp.no, Exp.lt, Exp.fine, Exp.small, h1, h2]
theorem cut_small (a b g : ℕ) : (cutE a b g).small = true := rfl

theorem peel_good : peelPlan.Good := Plan.Good.seq (.straight rfl rfl) (.seq (.repeat peel_short) (.straight rfl rfl))
theorem walk_good (a b g : ℕ) : (walkPlan a b g).Good := Plan.Good.seq (.straight rfl rfl) (.seq (.repeat walk_short) (.straight rfl rfl))
theorem peel_fine : peelPlan.fine = true := rfl
theorem walk_fine (a b g : ℕ) : (walkPlan a b g).fine = true := by
  have h := cut_fine a b g
  have h' := cut_small a b g
  have r : (Plan.set 2 walkE).fine = true := rfl
  have q1 : (Emit.each nEdges (.each nEnds (.one (eq (endN (var 0)) (tailAt (var 1)))))).fine = true := rfl
  have q2 : (Emit.one (.all nEdges (no (cellE (var 0) (add (mul (num 2) (var 0)) (num 1)))))).fine = true := rfl
  simp [walkPlan, Plan.fine, Exp.fine, Exp.small, h, h', q1, q2, show walkE.fine = true from r]

/-! ## What they compute -/

section
variable {N K : ℕ} {es : List (ℕ × ℕ)} (p : Plain N es)

include p in
theorem end_lt (i : ℕ) (hi : i < 2*es.length) : endAt es i < N := by
  obtain ⟨a, b⟩ := end_pair es (i/2) (by omega)
  have m := List.getElem_mem (show i/2 < es.length by omega)
  rcases Nat.mod_two_eq_zero_or_one i with q | q
  · rw [show i = 2*(i/2) by omega, a]; exact (p.1 _ m).1
  · rw [show i = 2*(i/2)+1 by omega, b]; exact (p.1 _ m).2

/-- The vertex at position i. -/
def vert (i : ℕ) (hi : i < 2*es.length) : Fin N := ⟨endAt es i, end_lt p i hi⟩

theorem table_vert (e : Fin es.length) : StarOut.table N es p.1 e = (vert p (2*e) (by omega), vert p (2*e+1) (by omega)) := by
  obtain ⟨a, b⟩ := end_pair es e e.isLt
  exact Prod.ext (Fin.ext a.symm) (Fin.ext b.symm)

theorem vert_of {x : Fin N} {e : Fin es.length} (h : touches x (StarOut.table N es p.1 e)) : ∃ i hi, x = vert p i hi := by
  rw [table_vert p] at h
  rcases h with h | h
  · exact ⟨2*e, by omega, h.symm⟩
  · exact ⟨2*e+1, by omega, h.symm⟩

theorem tick_tr {q : Prop} {x : ℕ} (h : x = tick q) : x ≠ 0 ↔ q := by
  subst h; unfold tick; split <;> simp_all

variable {M : Store} (h0 : M 0 = N :: K :: flat es)

theorem at_tail {D : Store} (hD : D 0 = N :: K :: flat es) {s : List ℕ} {e : Exp} (f : Fin es.length) (he : e.val D s = f) :
    (tailAt e).val D s = (vert p (2*f) (by omega)).val := by
  rw [show (tailAt e).val D s = (D 0).getD (2*e.val D s+2) 0 from rfl, he, hD, (ends_at f.isLt).1]
  exact (end_pair es f f.isLt).1.symm
theorem at_head {D : Store} (hD : D 0 = N :: K :: flat es) {s : List ℕ} {e : Exp} (f : Fin es.length) (he : e.val D s = f) :
    (headAt e).val D s = (vert p (2*f+1) (by omega)).val := by
  rw [show (headAt e).val D s = (D 0).getD (2*e.val D s+3) 0 from rfl, he, hD, (ends_at f.isLt).2]
  exact (end_pair es f f.isLt).2.symm
theorem at_end {D : Store} (hD : D 0 = N :: K :: flat es) {s : List ℕ} {e : Exp} {i : ℕ} (hi : i < 2*es.length) (he : e.val D s = i) :
    (endN e).val D s = (vert p i hi).val := endN_val hD he

include h0
theorem peel_run : ∃ l, peelPlan.run M = Function.update (Function.update M 2 l) 4
    [if ∀ x, ¬alive (StarOut.table N es p.1) (2*es.length+2) x then 1 else 0] := by
  let G := StarOut.table N es p.1
  let I : ℕ → List ℕ → Prop := fun t l => ∀ i hi, l.getD i 0 = tick (alive G t (vert p i hi))
  let M1 := (Plan.set 2 (.each nEnds (.one (num 1)))).run M
  have m0 : M1 0 = M 0 := Function.update_of_ne (by decide) _ _
  obtain ⟨l, hl, run⟩ := repeat_run (c := peelE) I M1 (by
      intro i hi
      have : M1 2 = _ := Function.update_self _ _ _
      rw [this]
      simp only [Emit.out, nEnds_val h0]
      exact ((list_out (2*es.length) fun _ => 1).2 i hi).trans (Split.yes trivial).symm) (by
      intro t D hD ih i hi
      rw [m0, h0] at hD
      simp only [peelE, Emit.out, nEnds_val hD]
      refine ((list_out (2*es.length) _).2 i hi).trans ?_
      rw [and_val, tick]
      refine if_congr (and_congr (tick_tr (ih i hi)) ?_) rfl rfl
      rw [tr_no, tr_lt, not_lt]
      show 3 ≤ _ ↔ _
      rw [val, edges_val hD, Finset.sum_range]
      refine iff_of_eq (congrArg _ (Finset.sum_congr rfl fun f _ => ?_))
      rw [and_val, tick]
      rw [show G f = _ from table_vert p f]
      refine if_congr (and_congr ?_ ((tr_and).trans (and_congr (tick_tr (ih (2*f) (by omega))) (tick_tr (ih (2*f+1) (by omega)))))) rfl rfl
      rw [meetE, tr_either, tr_eq, tr_eq, at_tail p hD f rfl, at_head p hD f rfl, at_end p hD hi rfl, Fin.val_inj, Fin.val_inj]
      rfl) (len 0 |>.val M1 [])
  refine ⟨l, ?_⟩
  have e1 : (Plan.iter (len 0) (.set 2 peelE)).run M1 = Function.update M 2 l := run.trans (Function.update_idem _ _ _)
  show (Plan.set 4 _).run ((Plan.iter (len 0) (.set 2 peelE)).run M1) = _
  rw [e1]
  refine congrArg (Function.update _ (4 : Slot)) (congrArg (fun q : ℕ => [q]) ?_)
  show (Exp.all _ _).val _ [] = _
  have n : (len 0).val M1 [] = 2*es.length+2 := by simp [val, m0, h0, flat_length]
  rw [n] at hl
  have h0' : Function.update M 2 l 0 = N :: K :: flat es := (Function.update_of_ne (by decide) _ _).trans h0
  have bit : ∀ q : Exp, (Exp.all nEnds q).val (Function.update M 2 l) [] = if (Exp.all nEnds q).Tr (Function.update M 2 l) [] then 1 else 0 := by
    intro q; simp only [Exp.all, val, Tr]; split <;> simp
  rw [bit]
  refine if_congr ?_ rfl rfl
  rw [tr_all, nEnds_val h0']
  have cell (i) (hi : i < 2*es.length) : (get 2 (var 0)).Tr (Function.update M 2 l) [i] ↔ alive G (2*es.length+2) (vert p i hi) := by
    refine tick_tr ?_
    simp only [val, Function.update_self]; exact hl i hi
  constructor
  · intro h x a
    obtain ⟨e, he⟩ := alive_touch (t := 2*es.length+1) a
    obtain ⟨i, hi, rfl⟩ := vert_of p he
    exact (tr_no.mp (h i hi)) ((cell i hi).mpr a)
  · exact fun h i hi => tr_no.mpr fun c => h _ ((cell i hi).mp c)

theorem cut_val (a b g : ℕ) (s : List ℕ) : (cutE a b g).val M s = cut a b g N (2*es.length+2) := by
  rw [cutE, val, cut]
  refine Finset.sum_congr (by simp [val, h0, flat_length]) fun k _ => ?_
  rw [either_val, tr_lt, tr_lt, powE_val, powE_val]
  simp [val, h0]

theorem walk_run (a b g : ℕ) : ∃ l, (walkPlan a b g).run M = Function.update (Function.update M 2 l) 5
    [if ∀ e, ¬reach (off (StarOut.table N es p.1) e) (StarOut.table N es p.1 e).1 (cut a b g N (2*es.length+2) - 2)
      (StarOut.table N es p.1 e).2 then 1 else 0] := by
  let G := StarOut.table N es p.1
  let I : ℕ → List ℕ → Prop := fun t l => ∀ (e : Fin es.length) i hi, l.getD (e*(2*es.length)+i) 0 = tick (reach (off G e) (G e).1 t (vert p i hi))
  let M1 := (Plan.set 2 (.each nEdges (.each nEnds (.one (eq (endN (var 0)) (tailAt (var 1))))))).run M
  have m0 : M1 0 = M 0 := Function.update_of_ne (by decide) _ _
  obtain ⟨l, hl, run⟩ := repeat_run (c := walkE) I M1 (by
      intro e i hi
      have : M1 2 = _ := Function.update_self _ _ _
      rw [this]
      simp only [Emit.out, nEnds_val h0, edges_val h0]
      refine ((grid_out es.length (2*es.length) _).2 e e.isLt i hi).trans ?_
      rw [eq_val, tick, at_end p h0 hi rfl, at_tail p h0 e rfl]
      refine if_congr (Fin.val_inj.trans ?_) rfl rfl
      show _ ↔ vert p i hi = (G e).1
      rw [show G e = _ from table_vert p e]) (by
      intro t D hD ih e i hi
      rw [m0, h0] at hD
      simp only [walkE, Emit.out, nEnds_val hD, edges_val hD]
      refine ((grid_out es.length (2*es.length) _).2 e e.isLt i hi).trans ?_
      have cell {x y : Exp} {s : List ℕ} {j : ℕ} (hx : x.val D s = e) (hj : j < 2*es.length) (hy : y.val D s = j) :
          (cellE x y).Tr D s ↔ reach (off G e) (G e).1 t (vert p j hj) := by
        refine tick_tr ((show _ = (D 2).getD (e*(2*es.length)+j) 0 from ?_).trans (ih e j hj))
        simp only [cellE, val, hx, hy, nEnds_val hD]
      rw [either_val, tick]
      refine if_congr (or_congr (cell rfl hi rfl) ?_) rfl rfl
      rw [tr_any, edges_val hD]
      constructor
      · rintro ⟨f, hf, h⟩
        rw [tr_and, tr_no, tr_eq, tr_either, tr_and, tr_and, tr_eq, tr_eq, cell rfl (by omega : 2*f < _) rfl,
          cell rfl (by omega : 2*f+1 < _) rfl, at_head p hD ⟨f, hf⟩ rfl, at_tail p hD ⟨f, hf⟩ rfl, at_end p hD hi rfl, Fin.val_inj, Fin.val_inj] at h
        obtain ⟨ne, h⟩ := h
        have ne' : (⟨f, hf⟩ : Fin es.length) ≠ e := fun q => ne (congrArg Fin.val q)
        rcases h with ⟨r, q⟩ | ⟨r, q⟩
        · exact ⟨_, r, ⟨f, hf⟩, ne', .inl (by rw [← q]; exact table_vert p _)⟩
        · exact ⟨_, r, ⟨f, hf⟩, ne', .inr (by rw [← q]; exact table_vert p _)⟩
      · rintro ⟨y, r, f, ne, h⟩
        refine ⟨f, f.isLt, ?_⟩
        rw [tr_and, tr_no, tr_eq, tr_either, tr_and, tr_and, tr_eq, tr_eq, cell rfl (by omega : 2*f.val < _) rfl,
          cell rfl (by omega : 2*f.val+1 < _) rfl, at_head p hD f rfl, at_tail p hD f rfl, at_end p hD hi rfl, Fin.val_inj, Fin.val_inj]
        refine ⟨fun q => ne (Fin.ext q), ?_⟩
        rw [show G f = _ from table_vert p f] at h
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact .inl ⟨by rw [h1]; exact r, h2⟩
        · exact .inr ⟨by rw [h2]; exact r, h1⟩) ((sub (cutE a b g) (num 2)).val M1 [])
  refine ⟨l, ?_⟩
  have e1 : (Plan.iter (sub (cutE a b g) (num 2)) (.set 2 walkE)).run M1 = Function.update M 2 l := run.trans (Function.update_idem _ _ _)
  show (Plan.set 5 _).run ((Plan.iter (sub (cutE a b g) (num 2)) (.set 2 walkE)).run M1) = _
  rw [e1]
  refine congrArg (Function.update _ (5 : Slot)) (congrArg (fun q : ℕ => [q]) ?_)
  show (Exp.all _ _).val _ [] = _
  have n : (sub (cutE a b g) (num 2)).val M1 [] = cut a b g N (2*es.length+2) - 2 := by
    rw [val, cut_val (M := M1) (by rw [m0, h0])]; rfl
  rw [n] at hl
  have h0' : Function.update M 2 l 0 = N :: K :: flat es := (Function.update_of_ne (by decide) _ _).trans h0
  have bit : ∀ q : Exp, (Exp.all nEdges q).val (Function.update M 2 l) [] = if (Exp.all nEdges q).Tr (Function.update M 2 l) [] then 1 else 0 := by
    intro q; simp only [Exp.all, val, Tr]; split <;> simp
  rw [bit]
  refine if_congr ?_ rfl rfl
  rw [tr_all, edges_val h0']
  have cell (e : Fin es.length) : (cellE (var 0) (add (mul (num 2) (var 0)) (num 1))).Tr (Function.update M 2 l) [e.val] ↔
      reach (off G e) (G e).1 (cut a b g N (2*es.length+2) - 2) (G e).2 := by
    rw [show (G e).2 = vert p (2*e+1) (by omega) from congrArg Prod.snd (table_vert p e)]
    refine tick_tr ((show _ = l.getD (e*(2*es.length)+(2*e+1)) 0 from ?_).trans (hl e _ (by omega)))
    simp only [cellE, val, nEnds_val h0', Function.update_self]; rfl
  exact ⟨fun h e => fun c => tr_no.mp (h e e.isLt) ((cell e).mpr c), fun h i hi => tr_no.mpr fun c => h ⟨i, hi⟩ ((cell ⟨i, hi⟩).mp c)⟩
end
end MRCN.Girth
