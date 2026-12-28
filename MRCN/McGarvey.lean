import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# McGarvey's word (Theorem 3.7, hardness step)

Fix a ranking `f : Fin r → ℕ` of the symbols, injective. In a word, a pair
of positions `i < j` *agrees* when `f wᵢ < f wⱼ`.

For a loopless digraph with arc list `arcs`, the word `word r arcs`
concatenates, for each arc `u → v`, the permutations `(u, v, W)` and
`(Wʳᵉᵛ, u, v)`, where `W` lists the other symbols in increasing order.

`agree_word`: the number of agreeing pairs is
`C(2h,2)·C(r,2) + h·(C(r,2) − 1) + 2·forward`, where `forward` counts the
arcs with `f u < f v`. The equation is stated with `h` moved to the left
so there is no subtraction. Maximizing agreement over rankings is
therefore maximizing forward arcs, the complement of minimum feedback
arc set.
-/

set_option autoImplicit false
namespace MRCN.McGarvey
open List

variable {α : Type} (f : α → ℕ)

/-- Agreeing pairs of positions. -/
def agree : List α → ℕ
  | [] => 0
  | x :: xs => xs.countP (fun y => f x < f y) + agree xs

/-- Agreeing pairs with the first position in `xs` and the second in `ys`. -/
def cross (xs ys : List α) : ℕ := (xs.map fun x => ys.countP fun y => f x < f y).sum

theorem cross_nil_left (ys : List α) : cross f [] ys = 0 := rfl

theorem cross_cons (x : α) (xs ys : List α) :
    cross f (x :: xs) ys = ys.countP (fun y => f x < f y) + cross f xs ys := by
  simp [cross]

theorem cross_append_right (xs ys zs : List α) :
    cross f xs (ys ++ zs) = cross f xs ys + cross f xs zs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [cross_cons, cross_cons, cross_cons, ih, countP_append]
    ring

theorem cross_append_left (xs ys zs : List α) :
    cross f (xs ++ ys) zs = cross f xs zs + cross f ys zs := by
  simp [cross]

theorem agree_append (xs ys : List α) :
    agree f (xs ++ ys) = agree f xs + agree f ys + cross f xs ys := by
  induction xs with
  | nil => simp [agree, cross]
  | cons x xs ih =>
    simp only [cons_append, agree, ih, countP_append, cross_cons]
    ring

theorem cross_perm {xs xs' ys ys' : List α} (hx : xs ~ xs') (hy : ys ~ ys') :
    cross f xs ys = cross f xs' ys' := by
  unfold cross
  rw [(hx.map _).sum_eq]
  congr 1
  exact map_congr_left fun x _ => hy.countP_eq _

theorem cross_single (xs : List α) (x : α) :
    cross f xs [x] = xs.countP (fun y => f y < f x) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [cross_cons, ih, countP_cons, countP_cons, countP_nil]
    simp only [decide_eq_true_eq]
    split_ifs <;> omega

theorem cross_self_rev (xs : List α) : cross f xs xs = agree f xs + agree f xs.reverse := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have e1 : cross f (x :: xs) (x :: xs) =
        xs.countP (fun y => f x < f y) + (cross f xs [x] + cross f xs xs) := by
      rw [cross_cons, show x :: xs = [x] ++ xs from rfl, cross_append_right]
      simp
    have e2 : agree f (x :: xs).reverse = agree f xs.reverse + cross f xs [x] := by
      rw [reverse_cons, agree_append, cross_perm f (reverse_perm xs) (Perm.refl _)]
      simp [agree]
    rw [e1, e2, ih]
    simp only [agree]
    omega

/-- Every other element is below or above `x`. -/
theorem countP_split (inj : Function.Injective f) (x : α) (xs : List α) (hx : x ∉ xs) :
    xs.countP (fun y => f x < f y) + xs.countP (fun y => f y < f x) = xs.length := by
  rw [length_eq_countP_add_countP (fun y => f x < f y) (l := xs)]
  congr 1
  refine countP_congr fun y hy => ?_
  have ne : f y ≠ f x := fun e => hx (inj e ▸ hy)
  simp only [not_lt, decide_eq_true_eq]
  omega

theorem choose_two_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  have := Nat.choose_succ_succ' n 1
  rw [Nat.choose_one_right] at this
  rw [this, add_comm]

theorem agree_add_rev {xs : List α} (nd : xs.Nodup) (inj : Function.Injective f) :
    agree f xs + agree f xs.reverse = xs.length.choose 2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [nodup_cons] at nd
    have e : agree f (x :: xs).reverse = agree f xs.reverse + xs.countP (fun y => f y < f x) := by
      rw [reverse_cons, agree_append, cross_perm f (reverse_perm xs) (Perm.refl _), cross_single]
      simp [agree]
    have sp := countP_split f inj x xs nd.1
    have := ih nd.2
    rw [e, length_cons, choose_two_succ]
    simp only [agree]
    omega

/-- Two permutations of the same symbols agree in `C(r,2)` cross pairs. -/
theorem cross_of_perm {P Q : List α} (hP : P.Nodup) (hQ : Q ~ P) (inj : Function.Injective f) :
    cross f P Q = P.length.choose 2 := by
  rw [cross_perm f (Perm.refl P) hQ, cross_self_rev]
  exact agree_add_rev f hP inj

/-- Blocks that are permutations of one list: the blocks' own agreement plus
`C(r,2)` for each pair of blocks. -/
theorem agree_flatten (P : List α) (hP : P.Nodup) (inj : Function.Injective f) :
    ∀ Bs : List (List α), (∀ B ∈ Bs, B ~ P) →
      agree f Bs.flatten = (Bs.map (agree f)).sum + Bs.length.choose 2 * P.length.choose 2
  | [] => fun _ => by simp [agree]
  | B :: Bs => fun h => by
    have hB := h B mem_cons_self
    have rest := agree_flatten P hP inj Bs fun C hC => h C (mem_cons_of_mem _ hC)
    have hx : ∀ Bs : List (List α), (∀ C ∈ Bs, C ~ P) →
        cross f B Bs.flatten = Bs.length * P.length.choose 2 := by
      intro Bs
      induction Bs with
      | nil => intro; simp [cross]
      | cons C Cs ih =>
        intro hC
        rw [flatten_cons, cross_append_right, ih fun D hD => hC D (mem_cons_of_mem _ hD),
          cross_perm f hB (hC C mem_cons_self), cross_of_perm f hP (Perm.refl _) inj,
          length_cons]
        ring
    rw [flatten_cons, agree_append, rest, hx Bs fun C hC => h C (mem_cons_of_mem _ hC),
      map_cons, sum_cons, length_cons, choose_two_succ]
    ring

theorem cross_pair (xs : List α) (a b : α) :
    cross f xs [a, b] = xs.countP (fun y => f y < f a) + xs.countP (fun y => f y < f b) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [cross_cons, ih]
    simp only [countP_cons, countP_nil, decide_eq_true_eq]
    split_ifs <;> omega

/-! ## The word -/

/-- The other symbols, in increasing order. -/
def others (r : ℕ) (u v : Fin r) : List (Fin r) := (finRange r).filter fun x => x ≠ u ∧ x ≠ v

def block1 (r : ℕ) (u v : Fin r) : List (Fin r) := u :: v :: others r u v
def block2 (r : ℕ) (u v : Fin r) : List (Fin r) := (others r u v).reverse ++ [u, v]

def word (r : ℕ) (arcs : List (Fin r × Fin r)) : List (Fin r) :=
  (arcs.flatMap fun a => [block1 r a.1 a.2, block2 r a.1 a.2]).flatten

theorem others_nodup (r : ℕ) (u v : Fin r) : (others r u v).Nodup :=
  (nodup_finRange r).filter _

theorem block1_perm {r : ℕ} {u v : Fin r} (ne : u ≠ v) : block1 r u v ~ finRange r := by
  refine (perm_ext_iff_of_nodup ?_ (nodup_finRange r)).2 fun x => ?_
  · simp only [block1, nodup_cons, others, mem_filter, mem_finRange, true_and, mem_cons]
    exact ⟨by simp [ne], by simp, others_nodup r u v⟩
  · simp only [block1, others, mem_cons, mem_filter, mem_finRange, true_and, decide_eq_true_eq,
      iff_true]
    by_cases a : x = u
    · exact Or.inl a
    · by_cases b : x = v
      · exact Or.inr (Or.inl b)
      · exact Or.inr (Or.inr ⟨a, b⟩)

theorem block2_perm {r : ℕ} {u v : Fin r} (ne : u ≠ v) : block2 r u v ~ finRange r := by
  have : block2 r u v ~ block1 r u v := by
    unfold block1 block2
    refine (perm_append_comm.trans ?_)
    exact Perm.cons _ (Perm.cons _ (reverse_perm _))
  exact this.trans (block1_perm ne)

/-- The two blocks around one pair: each other pair agrees once, `u,v` twice or never. -/
theorem pair_core (inj : Function.Injective f) (u v : α) (W : List α) (hu : u ∉ W) (hv : v ∉ W)
    (nd : W.Nodup) :
    agree f (u :: v :: W) + agree f (W.reverse ++ [u, v]) =
      W.length.choose 2 + 2 * W.length + 2 * (if f u < f v then 1 else 0) := by
  have rev := agree_add_rev f nd inj
  have su := countP_split f inj u W hu
  have sv := countP_split f inj v W hv
  have cp := cross_pair f W u v
  have cr : cross f W.reverse [u, v] = cross f W [u, v] :=
    cross_perm f (reverse_perm W) (Perm.refl _)
  rw [agree_append, cr, cp]
  simp only [agree, countP_cons, countP_nil, decide_eq_true_eq]
  split_ifs <;> omega

/-- The two blocks of one arc: `C(r,2) − 1` agreements, plus two if the arc is forward. -/
theorem agree_pair {r : ℕ} (g : Fin r → ℕ) (inj : Function.Injective g) {u v : Fin r}
    (ne : u ≠ v) :
    agree g (block1 r u v) + agree g (block2 r u v) + 1 =
      r.choose 2 + 2 * (if g u < g v then 1 else 0) := by
  have hu : u ∉ others r u v := by simp [others]
  have hv : v ∉ others r u v := by simp [others]
  have len : (others r u v).length + 2 = r := by
    have := (block1_perm ne).length_eq
    simp only [block1, length_cons, length_finRange] at this
    omega
  have C : r.choose 2 = (others r u v).length.choose 2 + 2 * (others r u v).length + 1 := by
    have e := congrArg (Nat.choose · 2) len.symm
    simp only at e
    rw [e, show (others r u v).length + 2 = (others r u v).length + 1 + 1 from rfl,
      choose_two_succ, choose_two_succ]
    ring
  have core := pair_core g inj u v (others r u v) hu hv (others_nodup r u v)
  unfold block1 block2
  rw [C, core]
  ring

/-- McGarvey's count: agreement is a constant plus twice the forward arcs. -/
theorem agree_word {r : ℕ} (g : Fin r → ℕ) (inj : Function.Injective g)
    (arcs : List (Fin r × Fin r)) (loop : ∀ a ∈ arcs, a.1 ≠ a.2) :
    agree g (word r arcs) + arcs.length =
      (2 * arcs.length).choose 2 * r.choose 2 + arcs.length * r.choose 2 +
        2 * arcs.countP (fun a => g a.1 < g a.2) := by
  set Bs := arcs.flatMap fun a => [block1 r a.1 a.2, block2 r a.1 a.2] with hBs
  have perm : ∀ B ∈ Bs, B ~ finRange r := by
    intro B hB
    simp only [hBs, mem_flatMap, mem_cons, not_mem_nil, or_false] at hB
    obtain ⟨a, ha, rfl | rfl⟩ := hB
    · exact block1_perm (loop a ha)
    · exact block2_perm (loop a ha)
  have fl := agree_flatten g (finRange r) (nodup_finRange r) inj Bs perm
  have key : ∀ as : List (Fin r × Fin r), (∀ a ∈ as, a.1 ≠ a.2) →
      ((as.flatMap fun a => [block1 r a.1 a.2, block2 r a.1 a.2]).map (agree g)).sum +
          as.length = as.length * r.choose 2 + 2 * as.countP (fun a => g a.1 < g a.2) ∧
        (as.flatMap fun a => [block1 r a.1 a.2, block2 r a.1 a.2]).length = 2 * as.length := by
    intro as
    induction as with
    | nil => intro; simp
    | cons a as ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih fun b hb => h b (mem_cons_of_mem _ hb)
      have pa := agree_pair g inj (h a mem_cons_self)
      simp only [flatMap_cons, cons_append, nil_append, map_cons, sum_cons, length_cons,
        countP_cons, decide_eq_true_eq] at i1 i2 pa ⊢
      constructor
      · split_ifs at pa ⊢ <;> nlinarith [i1, pa]
      · rw [i2]
        ring
  obtain ⟨k1, k2⟩ := key arcs loop
  unfold word
  rw [← hBs] at k1 k2 ⊢
  rw [fl, length_finRange, k2]
  linarith

end MRCN.McGarvey
