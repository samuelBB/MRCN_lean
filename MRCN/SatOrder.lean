import MRCN.SatCubic

/-! # The next occurrence of a variable, by counting

`nxt f N o` is the next position after o with the same value of f, or the
first such position when there is none. It is computed with two nested sums,
and it is a permutation of the positions that runs through all positions of
one value. -/
set_option autoImplicit false
namespace MRCN.Split.Sat
open Finset

/-- The first position below N with property P, or N. -/
def firstHit (P : ℕ → Prop) [DecidablePred P] (N : ℕ) : ℕ :=
  ∑ t ∈ range N, if ∑ s ∈ range (t+1), (if P s then 1 else 0) < 1 then 1 else 0

section
variable (P : ℕ → Prop) [DecidablePred P] (N : ℕ)

theorem firstHit_none (h : ∀ s < N, ¬P s) : firstHit P N = N := by
  unfold firstHit
  rw [sum_congr rfl (g := fun _ => 1)]
  · simp
  · intro t ht
    rw [if_pos]
    rw [sum_eq_zero]
    · exact Nat.zero_lt_one
    · intro s hs
      exact if_neg (h s (by have := mem_range.mp ht; have := mem_range.mp hs; omega))

theorem firstHit_some {q : ℕ} (hq : q < N) (h : P q) (first : ∀ s < q, ¬P s) : firstHit P N = q := by
  unfold firstHit
  have e (t) : (∑ s ∈ range (t+1), (if P s then 1 else 0) < 1) ↔ t < q := by
    constructor
    · intro l
      by_contra! g
      have := single_le_sum (f := fun s => if P s then 1 else 0) (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le g))
      dsimp only at this
      rw [if_pos h] at this
      exact absurd (this.trans_lt l) (by decide)
    · intro l
      rw [sum_eq_zero]
      · exact Nat.zero_lt_one
      · intro s hs
        exact if_neg (first s (by have := mem_range.mp hs; omega))
  simp only [e]
  rw [← card_filter]
  have : (range N).filter (fun t => t < q) = range q := by
    ext t; simp only [mem_filter, mem_range]; omega
  rw [this, card_range]

theorem firstHit_spec (h : ∃ s < N, P s) : firstHit P N < N ∧ P (firstHit P N) ∧ ∀ s < firstHit P N, ¬P s := by
  obtain ⟨m, hm⟩ : ∃ m, (m < N ∧ P m) ∧ ∀ s < m, ¬(s < N ∧ P s) := by
    classical
    exact ⟨Nat.find h, Nat.find_spec h, fun s hs => Nat.find_min h hs⟩
  have e := firstHit_some P N hm.1.1 hm.1.2 fun s hs p => hm.2 s hs ⟨hs.trans hm.1.1, p⟩
  rw [e]
  exact ⟨hm.1.1, hm.1.2, fun s hs p => hm.2 s hs ⟨hs.trans hm.1.1, p⟩⟩
end

variable (f : ℕ → ℕ) (N : ℕ)
def later (o : ℕ) : ℕ := firstHit (fun s => o < s ∧ f s = f o) N
def nxt (o : ℕ) : ℕ := if later f N o < N then later f N o else firstHit (fun s => f s = f o) N

variable {f N}
theorem nxt_up {o p : ℕ} (hp : p < N) (lt : o < p) (e : f p = f o) :
    o < nxt f N o ∧ nxt f N o ≤ p ∧ nxt f N o < N ∧ f (nxt f N o) = f o := by
  obtain ⟨a, b, c⟩ := firstHit_spec (fun s => o < s ∧ f s = f o) N ⟨p, hp, lt, e⟩
  have h : nxt f N o = firstHit (fun s => o < s ∧ f s = f o) N := if_pos a
  rw [h]
  exact ⟨b.1, not_lt.mp fun l => c p l ⟨lt, e⟩, a, b.2⟩

theorem nxt_wrap {o : ℕ} (ho : o < N) (top : ∀ p < N, o < p → f p ≠ f o) :
    nxt f N o < N ∧ f (nxt f N o) = f o ∧ ∀ s < nxt f N o, f s ≠ f o := by
  have z : later f N o = N := firstHit_none _ _ fun s hs h => top s hs h.1 h.2
  have h : nxt f N o = firstHit (fun s => f s = f o) N := if_neg (by rw [z]; omega)
  rw [h]
  exact firstHit_spec (fun s => f s = f o) N ⟨o, ho, rfl⟩

theorem nxt_mem {o : ℕ} (ho : o < N) : nxt f N o < N ∧ f (nxt f N o) = f o := by
  by_cases h : ∃ p < N, o < p ∧ f p = f o
  · obtain ⟨p, hp, lt, e⟩ := h
    exact (nxt_up hp lt e).2.2
  · push_neg at h
    have := nxt_wrap ho h
    exact ⟨this.1, this.2.1⟩

theorem nxt_ne {o p : ℕ} (ho : o < N) (hp : p < N) (lt : o < p) : nxt f N o ≠ nxt f N p := by
  intro e
  have fe : f p = f o := by rw [← (nxt_mem (f := f) hp).2, ← e, (nxt_mem (f := f) ho).2]
  have u := nxt_up hp lt fe
  by_cases h : ∃ q < N, p < q ∧ f q = f p
  · obtain ⟨q, hq, lt', e'⟩ := h
    have := nxt_up hq lt' e'
    omega
  · push_neg at h
    have w := (nxt_wrap hp h).2.2 o (by omega)
    exact w fe.symm

theorem nxt_inj {o p : ℕ} (ho : o < N) (hp : p < N) (e : nxt f N o = nxt f N p) : o = p := by
  rcases lt_trichotomy o p with h | h | h
  · exact absurd e (nxt_ne ho hp h)
  · exact h
  · exact absurd e.symm (nxt_ne hp ho h)

theorem reach_up (d : ℕ) : ∀ {o p : ℕ}, p < N → o ≤ p → f p = f o → p - o ≤ d → ∃ k, (nxt f N)^[k] o = p := by
  induction d with
  | zero => intro o p _ le _ h; exact ⟨0, show o = p by omega⟩
  | succ d ih =>
    intro o p hp le e h
    rcases le.eq_or_lt with rfl | lt
    · exact ⟨0, rfl⟩
    · have u := nxt_up hp lt e
      obtain ⟨k, hk⟩ := ih hp u.2.1 (e.trans u.2.2.2.symm) (by omega)
      exact ⟨k+1, by rwa [Function.iterate_succ_apply]⟩

theorem reach_bottom (d : ℕ) : ∀ {o : ℕ}, o < N → N - o ≤ d →
    ∃ k, (nxt f N)^[k] o < N ∧ f ((nxt f N)^[k] o) = f o ∧ ∀ s < (nxt f N)^[k] o, f s ≠ f o := by
  induction d with
  | zero => intro o ho h; omega
  | succ d ih =>
    intro o ho h
    by_cases t : ∃ p < N, o < p ∧ f p = f o
    · obtain ⟨p, hp, lt, e⟩ := t
      have u := nxt_up hp lt e
      obtain ⟨k, hk⟩ := ih u.2.2.1 (by omega)
      rw [u.2.2.2] at hk
      exact ⟨k+1, by rwa [Function.iterate_succ_apply]⟩
    · push_neg at t
      exact ⟨1, nxt_wrap ho t⟩

theorem nxt_reach {o p : ℕ} (ho : o < N) (hp : p < N) (e : f o = f p) : ∃ k, (nxt f N)^[k] o = p := by
  obtain ⟨k, a, b, c⟩ := reach_bottom N (f := f) ho (by omega)
  have le : (nxt f N)^[k] o ≤ p := not_lt.mp fun l => c p l e.symm
  obtain ⟨j, hj⟩ := reach_up N (f := f) hp le (e.symm.trans b.symm) (by omega)
  exact ⟨j+k, by rwa [Function.iterate_add_apply]⟩

/-! ## The formula of a list of literal codes

Code 2v is variable v and code 2v+1 is its negation. Three consecutive codes
form a clause. -/

section
variable (ks : List ℕ)
def code (o : ℕ) : ℕ := ks.getD o 0
def name (o : ℕ) : ℕ := code ks o / 2
def size : ℕ := ks.length / 3
def at' {m : ℕ} (o : Fin m × Fin 3) : ℕ := 3*o.1.val + o.2.val

theorem at_lt {m : ℕ} (o : Fin m × Fin 3) : at' o < 3*m := by
  have := o.1.isLt; have := o.2.isLt; unfold at'; omega

theorem at_inj {m : ℕ} : Function.Injective (at' (m := m)) := by
  intro o p h
  have := o.2.isLt; have := p.2.isLt
  unfold at' at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

def split' {m : ℕ} (n : ℕ) (h : n < 3*m) : Fin m × Fin 3 := (⟨n/3, by omega⟩, ⟨n%3, by omega⟩)
theorem at_split {m n : ℕ} (h : n < 3*m) : at' (split' n h) = n := by
  simp only [at', split']; omega

def turn (m : ℕ) (o : Fin m × Fin 3) : Fin m × Fin 3 :=
  split' (nxt (name ks) (3*m) (at' o)) (nxt_mem (at_lt o)).1

theorem at_turn (m : ℕ) (o : Fin m × Fin 3) : at' (turn ks m o) = nxt (name ks) (3*m) (at' o) := at_split _

theorem turn_inj (m : ℕ) : Function.Injective (turn ks m) := by
  intro o p h
  have e := congrArg at' h
  rw [at_turn, at_turn] at e
  exact at_inj (nxt_inj (at_lt o) (at_lt p) e)

theorem at_iterate (m k : ℕ) (o : Fin m × Fin 3) :
    at' ((turn ks m)^[k] o) = (nxt (name ks) (3*m))^[k] (at' o) := by
  induction k generalizing o with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, at_turn]

noncomputable def formula : Formula (size ks) where
  sign j l := decide (code ks (3*j.val+l.val) % 2 = 1)
  var o := name ks (at' o)
  next := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (turn_inj ks (size ks)))
  keep o := by
    show name ks (at' (turn ks _ o)) = _
    rw [at_turn]; exact (nxt_mem (at_lt o)).2
  reach o p e := by
    obtain ⟨k, hk⟩ := nxt_reach (at_lt o) (at_lt p) e
    exact ⟨k, at_inj ((at_iterate ks _ k o).trans hk)⟩

/-- Clause j is true under α. -/
def Clause (α : ℕ → Bool) (j : ℕ) : Prop := ∃ l < 3, α (name ks (3*j+l)) ≠ decide (code ks (3*j+l) % 2 = 1)

theorem holds_iff (α : ℕ → Bool) (j : Fin (size ks)) : (formula ks).Holds α j ↔ Clause ks α j := by
  constructor
  · rintro ⟨l, h⟩; exact ⟨l, l.isLt, h⟩
  · rintro ⟨l, hl, h⟩; exact ⟨⟨l, hl⟩, h⟩
end
end MRCN.Split.Sat
