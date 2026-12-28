import MRCN.NetSweep
import MRCN.SatOrder

/-! # The connection rounds in the numerical language

`roundN` is one round of `Net.run`: mark the vertices that are reachable from
p, find the first edge with an unmarked end, and splice it. List 3 has one
entry for every vertex, so the number of vertices is a list length and may
limit a loop. -/
set_option autoImplicit false
namespace MRCN.Num
open Finset (range sum_congr)
open Exp DenseOut
open Split.Chain.Lists (Net on on_set marks sweeps sweeps_length)
open Split.Sat (firstHit firstHit_none firstHit_some)

variable {m : ℕ} {M : Store} {es : List (ℕ × ℕ)}

/-! ## One round -/

/-- The value of an expression that reads only the input list xs. -/
def Fixed (e : Exp) (xs : List ℕ) (v : ℕ) : Prop := ∀ (M : Store) (s : List ℕ), M 0 = xs → e.val M s = v

/-- The store holds the input xs and the state N. The vertex q is always the last one. -/
structure Rep (xs : List ℕ) (M : Store) (N : Net) : Prop where
  source : M 0 = xs
  edges : M 1 = flat N.es
  verts : (M 3).length = N.n
  last : N.q + 1 = N.n

/-- The state after one round. It does not change once every vertex is reached. -/
def next (N : Net) : Net := match N.find with
  | some i => N.step i
  | none => N

theorem next_some {N : Net} {i : ℕ} (e : N.find = some i) : next N = N.step i := by rw [next, e]
theorem next_none {N : Net} (e : N.find = none) : next N = N := by rw [next, e]

theorem run_next (k : ℕ) (N : Net) : N.run k = next^[k] N := by
  induction k generalizing N with
  | zero => rfl
  | succ k ih =>
    rw [Net.run, Function.iterate_succ_apply, ← ih]
    cases e : N.find with
    | some i => rw [next_some e]
    | none =>
      rw [next_none e]
      cases k with
      | zero => rfl
      | succ k => rw [Net.run, e]

def markN (P : Exp) : Emit := .each (len 3) (.one (.eq (var 0) P))
/-- The first edge whose tail is not marked, or the number of edges. -/
def findN : Exp := .sum hereN (less (.sum (.add (var 0) (num 1)) (less (get 3 (tailE (var 0))) (num 1) (num 1) (num 0)))
  (num 1) (num 1) (num 0))
/-- One if some edge was found. -/
def hitN : Exp := less idx hereN (num 1) (num 0)
/-- The edges, where the head of edge f is replaced by v. -/
def bendN (f v : Exp) : Emit := .each hereN (pairN (tailE (var 0)) (less (.eq (var 0) f) (num 1) (headE (var 0)) v))
def moveN : Emit := .app (.each hitN (pairN (.sub (len 3) (num 1)) (len 3))) (.app (bendN idx (len 3))
  (.each hitN (.app (pairN (len 3) (.add (len 3) (num 1))) (pairN (.add (len 3) (num 1)) (headE idx)))))
def growN : Emit := .each (.add (len 3) (.mul (num 2) hitN)) (.one (num 0))
def roundN (P : Exp) : Plan := .seq (.set 3 (markN P)) (.seq (.iter (len 3) sweepN)
  (.seq (.set 4 (.one findN)) (.seq (.set 1 moveN) (.set 3 growN))))

theorem mark_out {M : Store} {P : Exp} {p : ℕ} (hp : ∀ s, P.val M s = p) :
    (markN P).out M [] = ticks ((List.replicate (M 3).length false).set p true) := by
  obtain ⟨a, b⟩ := list_out (M 3).length fun x => (Exp.eq (var 0) P).val M [x]
  refine list_ext (by rw [ticks_length, List.length_set, List.length_replicate]; exact a) fun x hx => ?_
  have hx : x < (M 3).length := by
    have : ((markN P).out M []).length = (M 3).length := a
    omega
  refine (b x hx).trans ?_
  have z : ¬on (List.replicate (M 3).length false) x = true := by
    simp only [on, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> simp
  rw [ticks_getD, if_congr (on_set _ _ _) rfl rfl, eq_val, hp]
  refine if_congr ?_ rfl rfl
  rw [or_iff_right z, List.length_replicate]
  exact ⟨fun e : x = p => ⟨e.symm, e ▸ hx⟩, fun e => e.1.symm⟩

theorem find_first {M : Store} {N : Net} (h1 : M 1 = flat N.es) (h3 : M 3 = ticks (marks N.n N.es N.p)) (s : List ℕ) :
    findN.val M s = (N.find).getD N.es.length ∧ ∀ i, N.find = some i → i < N.es.length := by
  let Q : ℕ → Prop := fun t => (if on (marks N.n N.es N.p) (N.es.getD t (0, 0)).1 = true then 1 else 0) < 1
  have q (t : ℕ) (ht : t < N.es.length) : Q t ↔ (!on (marks N.n N.es N.p) N.es[t].1) = true := by
    simp only [Q, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
    cases on (marks N.n N.es N.p) N.es[t].1 <;> simp
  have e : findN.val M s = firstHit Q N.es.length := by
    simp only [findN, val, here_val h1, tail_val h1, h3, ticks_getD, List.getD_cons_zero]
    rfl
  rw [e]
  cases f : N.find with
  | none =>
    refine ⟨firstHit_none Q _ fun t ht h => ?_, fun _ h => by simp at h⟩
    have := (List.findIdx?_eq_none_iff.mp f) N.es[t] (List.getElem_mem ht)
    rw [(q t ht).mp h] at this
    exact Bool.noConfusion this
  | some i =>
    obtain ⟨hi, a, b⟩ := List.findIdx?_eq_some_iff_getElem.mp f
    refine ⟨firstHit_some Q _ hi ((q i hi).mpr a) fun t ht h => ?_, fun j h => by cases h; exact hi⟩
    exact b t ht ((q t (ht.trans hi)).mp h)

theorem bend_flat (es : List (ℕ × ℕ)) (f v : ℕ) : ((List.range es.length).flatMap fun i =>
    [(es.getD i (0, 0)).1, if i = f then v else (es.getD i (0, 0)).2]) = flat (es.set f ((es.getD f (0, 0)).1, v)) := by
  rw [← PlanarOut.flat_map]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < es.length := by simpa using h1
  rw [List.getElem_set]
  by_cases e : f = i
  · subst e; simp
  · simp [e, Ne.symm e, List.getD_eq_getElem?_getD, hi]

theorem bend_out {M : Store} (h1 : M 1 = flat es) {f v : Exp} {i w : ℕ} (hf : ∀ s, f.val M s = i) (hv : ∀ s, v.val M s = w)
    (s : List ℕ) : (bendN f v).out M s = flat (es.set i ((es.getD i (0, 0)).1, w)) := by
  rw [← bend_flat]
  simp only [bendN, pairN, Emit.out, here_val h1, val, eq_val, tail_val h1, head_val h1, hf, hv, List.getD_cons_zero]
  refine List.flatMap_congr fun x _ => ?_
  by_cases e : x = i <;> simp [e]

theorem move_out {M : Store} {N : Net} {i : ℕ} (h1 : M 1 = flat N.es) (h3 : (M 3).length = N.n) (h4 : M 4 = [i])
    (hq : N.q + 1 = N.n) :
    moveN.out M [] = flat (if i < N.es.length then (N.step i).es else N.es) ∧
    growN.out M [] = List.replicate (if i < N.es.length then N.n+2 else N.n) 0 := by
  have i4 (s : List ℕ) : idx.val M s = i := by simp only [idx, val, h4]; rfl
  have hit (s : List ℕ) : hitN.val M s = if i < N.es.length then 1 else 0 := by simp only [hitN, val, i4, here_val h1]
  have rep (n : ℕ) : ((List.range n).flatMap fun _ => [0]) = List.replicate n 0 := by
    rw [← List.map_eq_flatMap, List.map_const']; simp
  have b := bend_out h1 (f := idx) (v := len 3) i4 (w := N.n) (fun s => h3) []
  have q : N.n - 1 = N.q := by omega
  constructor
  · simp only [moveN, Emit.out, b, hit, pairN, val, h3, head_val h1, i4]
    split
    · simp [Net.step, q]
    · rename_i h
      rw [List.set_eq_of_length_le (by omega)]; simp
  · simp only [growN, Emit.out, val, h3, hit, rep]
    split <;> simp

theorem flat_lt {es : List (ℕ × ℕ)} {n k : ℕ} (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hn : n ≤ k) : ∀ x ∈ flat es, x < 2^k := by
  intro x hx
  obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
  have g := h e he
  have := Nat.lt_two_pow_self (n := k)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> omega

variable {xs : List ℕ} {N : Net} {P : Exp}

theorem round_near {B : ℕ} (r : Rep xs M N) (hp : Fixed P xs N.p) (f : Split.Chain.Lists.Fits N B) (hm : 2*B+6 ≤ m) (h : Fits m M) :
    (roundN P).Safe m M ∧ Fits m ((roundN P).run M) ∧ Rep xs ((roundN P).run M) (next N) ∧ (roundN P).run M 6 = M 6 := by
  have fv := f.verts
  have fc := f.count
  let S0 := (List.replicate N.n false).set N.p true
  have o1 : (markN P).out M [] = ticks S0 := by rw [mark_out fun s => hp M s r.source, r.verts]
  have sl : S0.length = N.n := by simp [S0]
  let M1 : Store := Function.update M 3 (ticks S0)
  have m13 : M1 3 = ticks S0 := Function.update_self _ _ _
  have near : Near m M1 M1 S0 := ⟨m13, fun _ _ _ => rfl, h.set (by rw [ticks_length, sl]; omega) (ticks_lt (by omega))⟩
  have h1 : M1 1 = flat N.es := (Function.update_of_ne (by decide) _ _).trans r.edges
  have l3 : (len 3).val M1 [] = N.n := by simp only [val, m13, ticks_length, sl]
  have all (k : ℕ) := sweeps_near h1 (show N.es.length < m by omega) near k
  let M2 : Store := sweepN.run^[N.n] M1
  have n2 : Near m M1 M2 (marks N.n N.es N.p) := all N.n
  have h21 : M2 1 = flat N.es := (n2.same 1 (by decide) (by decide)).trans h1
  obtain ⟨o3, lt⟩ := find_first h21 n2.mark []
  let i := (N.find).getD N.es.length
  have ib : i ≤ m := by
    have : i ≤ N.es.length := by
      simp only [i]
      cases e : N.find with
      | none => exact le_rfl
      | some j => exact (lt j e).le
    omega
  let M3 : Store := Function.update M2 4 [i]
  have n3 : Near m M1 M3 (marks N.n N.es N.p) := n2.count ib (by omega)
  have h31 : M3 1 = flat N.es := (n3.same 1 (by decide) (by decide)).trans h1
  have h33 : (M3 3).length = N.n := by rw [n3.mark, ticks_length, marks, sweeps_length]; exact sl
  obtain ⟨o4, -⟩ := move_out h31 h33 (Function.update_self _ _ _) r.last
  have cs : (∃ j, N.find = some j ∧ i = j ∧ j < N.es.length ∧ next N = N.step j) ∨ (i = N.es.length ∧ next N = N) := by
    cases e : N.find with
    | none => exact .inr ⟨by simp only [i, e]; rfl, next_none e⟩
    | some j => exact .inl ⟨j, rfl, by simp only [i, e]; rfl, lt j e, next_some e⟩
  have ne : (if i < N.es.length then (N.step i).es else N.es) = (next N).es ∧
      (if i < N.es.length then N.n+2 else N.n) = (next N).n := by
    rcases cs with ⟨j, -, a, b, c⟩ | ⟨a, c⟩
    · rw [c, a, if_pos b, if_pos b]; exact ⟨rfl, rfl⟩
    · rw [c, a]; simp
  have fn : Split.Chain.Lists.Fits (next N) (B+3) := by
    rcases cs with ⟨j, -, -, -, c⟩ | ⟨-, c⟩
    · rw [c]; exact f.step _
    · rw [c]; exact f.mono (by omega)
  let M4 : Store := Function.update M3 1 (flat (next N).es)
  have fit4 : Fits m M4 := n3.fits.set (by have := fn.count; rw [DenseOut.flat_length]; omega)
    (flat_lt fn.ends (fn.verts.trans (by omega)))
  have o5 : growN.out M4 [] = List.replicate (next N).n 0 := by
    have e : growN.out M4 [] = List.replicate ((len 3).val M4 [] + 2*hitN.val M4 []) 0 := by
      simp only [growN, Emit.out, val]
      rw [← List.map_eq_flatMap, List.map_const']; simp
    have a : (len 3).val M4 [] = N.n := h33
    have b : hereN.val M4 [] = (next N).es.length := here_val (Function.update_self _ _ _) _
    have c : idx.val M4 [] = i := rfl
    rw [e, a]
    congr 1
    simp only [hitN, val, b, c]
    rcases cs with ⟨j, -, a, b, c⟩ | ⟨a, c⟩
    · rw [c, a, if_pos (by simp only [Net.step, List.length_cons, List.length_append, List.length_set]; omega)]; rfl
    · rw [c, a, if_neg (lt_irrefl _)]; rfl
  have e1 : (Plan.set 3 (markN P)).run M = M1 := by simp only [Plan.run, o1]; rfl
  have e2 : (Plan.iter (len 3) sweepN).run M1 = M2 := by simp only [Plan.run, l3]; rfl
  have e3 : (Plan.set 4 (.one findN)).run M2 = M3 := by simp only [Plan.run, Emit.out, o3]; rfl
  have e4 : (Plan.set 1 moveN).run M3 = M4 := by simp only [Plan.run, o4, ne.1]; rfl
  have e5 : (Plan.set 3 growN).run M4 = Function.update M4 3 (List.replicate (next N).n 0) := by simp only [Plan.run, o5]
  have run : (roundN P).run M = Function.update M4 3 (List.replicate (next N).n 0) := by
    rw [← e5, ← e4, ← e3, ← e2, ← e1]; rfl
  rw [run]
  refine ⟨?_, fit4.set (by have := fn.verts; simp; omega) (by simp), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · unfold roundN
    refine ⟨h, ?_⟩
    rw [e1]
    refine ⟨⟨near.fits, fun j _ => (sweep_near h1 (by omega) (all j)).1⟩, ?_⟩
    rw [e2]
    refine ⟨n2.fits, ?_⟩
    rw [e3]
    refine ⟨n3.fits, ?_⟩
    rw [e4]
    exact fit4
  · exact (n3.same 0 (by decide) (by decide)).trans r.source
  · rfl
  · simp
  · have := r.last
    rcases cs with ⟨j, -, -, -, c⟩ | ⟨-, c⟩
    · rw [c]; rfl
    · rw [c]; exact this
  · exact n3.same 6 (by decide) (by decide)

/-- All rounds. The final store holds the final state. -/
theorem rounds_near {B k : ℕ} (r : Rep xs M N) (hp : Fixed P xs N.p) (f : Split.Chain.Lists.Fits N B) (hm : 2*(B+3*k)+6 ≤ m)
    (h : Fits m M) : (∀ i < k, (roundN P).Safe m ((roundN P).run^[i] M)) ∧ Fits m ((roundN P).run^[k] M) ∧
      Rep xs ((roundN P).run^[k] M) (N.run k) ∧ (roundN P).run^[k] M 6 = M 6 := by
  have np (N : Net) : (next N).p = N.p := by unfold next; split <;> rfl
  have all (i : ℕ) (hi : i ≤ k) : Fits m ((roundN P).run^[i] M) ∧ Rep xs ((roundN P).run^[i] M) (N.run i) ∧
      (roundN P).run^[i] M 6 = M 6 ∧ (N.run i).p = N.p := by
    induction i with
    | zero => exact ⟨h, r, rfl, rfl⟩
    | succ i ih =>
      obtain ⟨a, b, c, d⟩ := ih (by omega)
      obtain ⟨-, a', b', c'⟩ := round_near b (P := P) (d ▸ hp) (f.run i) (by omega) a
      rw [Function.iterate_succ_apply', run_next, Function.iterate_succ_apply', ← run_next]
      exact ⟨a', b', c'.trans c, (np _).trans d⟩
  refine ⟨fun i hi => ?_, (all k le_rfl).1, (all k le_rfl).2.1, (all k le_rfl).2.2.1⟩
  obtain ⟨a, b, -, d⟩ := all i hi.le
  exact (round_near b (P := P) (d ▸ hp) (f.run i) (by omega) a).1

theorem round_fine (h : P.fine = true) : (roundN P).fine = true := by
  simp only [roundN, markN, Plan.fine, Emit.fine, Exp.eq, Exp.fine, h, Bool.and_true]
  decide

end MRCN.Num
