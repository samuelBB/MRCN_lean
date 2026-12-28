import MRCN.OrderBridge

set_option autoImplicit false
set_option maxHeartbeats 800000
namespace MRCN.Split.OrderVerifier
open Finset
variable {n m : ℕ}

abbrev V (n : ℕ) := Fin n
abbrev Bits (n : ℕ) := Fin (n^3) → Bool
abbrev Triple (n : ℕ) := V n × V n × V n

def index (n : ℕ) : Triple n ≃ Fin (n^3) :=
  (((Equiv.refl (V n)).prodCongr finProdFinEquiv).trans finProdFinEquiv).trans
    (finCongr (by ring))

def read (s : Bits n) (a b c : V n) := s (index n (a,b,c))
def encode (t : Turns (V n)) : Bits n := fun k =>
  let x := (index n).symm k
  t.side x.1 x.2.1 x.2.2

theorem decode (t : Turns (V n)) : read (encode t) = t.side := by
  funext a b c
  simp [read,encode]

/-- The first coordinate counts successes, the second counts tuple visits.
A visit uses at most six table lookups and a bounded number of tests on labels. -/
def scan {α : Type} [Fintype α] (f : α → Bool) : ℕ × ℕ :=
  ∑ x, ((if f x then 1 else 0 : ℕ), (1 : ℕ))

theorem scan_spec {α : Type} [Fintype α] (f : α → Bool) :
    scan f = (∑ x, (if f x then 1 else 0 : ℕ), Fintype.card α) := by
  classical
  have aux (s : Finset α) :
      (∑ x ∈ s, ((if f x then 1 else 0 : ℕ), (1 : ℕ))) =
      (∑ x ∈ s, (if f x then 1 else 0 : ℕ), s.card) := by
    induction s using Finset.induction_on with
    | empty => simp; rfl
    | @insert x s ne ih =>
      rw [sum_insert ne,ih,sum_insert ne,card_insert_of_notMem ne]
      exact Prod.ext rfl (Nat.add_comm _ _)
  exact aux univ

theorem none_iff {α : Type} [Fintype α] (f : α → Bool) :
    (scan f).1 = 0 ↔ ∀ i, f i = false := by
  rw [scan_spec]
  simp only [sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),mem_univ,forall_true_left]
  simp

def bad3 (s : Bits n) (x : Triple n) : Bool :=
  let (a,b,c) := x
  decide [a,b,c].Nodup && !((read s b a c == !read s a b c) && (read s b c a == read s a b c))

def bad4 (s : Bits n) (x : V n × Triple n) : Bool :=
  let (a,b,c,d) := x
  let i := read s a b c
  decide [a,b,c,d].Nodup && (i == !read s a b d) && (i == read s a c d) && (i == !read s b c d)

def bad5 (s : Bits n) (x : V n × V n × Triple n) : Bool :=
  let (p,q,a,b,c) := x
  let i := read s a b p == read s p q c
  let j := read s b c p == read s p q a
  let k := read s c a p == read s p q b
  decide [p,q,a,b,c].Nodup && (i == j) && (j == k)

def hit (G : Fin m → Pair (V n)) (s : Bits n) (x : Fin m × Fin m) : Bool :=
  let (a,b) := G x.1
  let (c,d) := G x.2
  decide [a,b,c,d].Nodup &&
    discord (read s c d a) (read s c d b) (read s a b c) (read s a b d)

def run (G : Fin m → Pair (V n)) (k : ℕ) (s : Bits n) : Bool × ℕ :=
  let x := scan (bad3 s)
  let y := scan (bad4 s)
  let z := scan (bad5 s)
  let w := scan (hit G s)
  (decide (x.1 = 0 ∧ y.1 = 0 ∧ z.1 = 0 ∧ 2*k ≤ w.1), x.2 + y.2 + z.2 + w.2)

theorem visits (G : Fin m → Pair (V n)) (k : ℕ) (s : Bits n) :
    (run G k s).2 = n^3 + n^4 + n^5 + m^2 := by
  simp only [run,scan_spec,Fintype.card_prod,Fintype.card_fin,V,Triple]
  ring

theorem valid_iff (s : Bits n) :
    ((scan (bad3 s)).1 = 0 ∧ (scan (bad4 s)).1 = 0 ∧ (scan (bad5 s)).1 = 0) ↔
      ∃ t : Turns (V n), t.Acyclic ∧ read s = t.side := by
  rw [none_iff,none_iff,none_iff]
  constructor
  · rintro ⟨h3,h4,h5⟩
    have tri (a b c : V n) (nd : [a,b,c].Nodup) :
        read s b a c = !read s a b c ∧ read s b c a = read s a b c := by
      have helper : ∀ x : Bool, (!x) = false ↔ x = true := by decide
      simpa only [bad3,decide_eq_true nd,Bool.true_and,helper,
        Bool.and_eq_true,beq_iff_eq] using h3 (a,b,c)
    let t : Turns (V n) := {
      side := read s
      rev := fun a b c h => (tri a b c h).1
      cyc := fun a b c h => (tri a b c h).2
      gp := by
        intro p q a b c nd
        have k := h5 (p,q,a,b,c)
        simp only [bad5,decide_eq_true nd,Bool.true_and,Bool.and_eq_false_iff,
          beq_eq_false_iff_ne] at k
        exact k }
    refine ⟨t,?_,rfl⟩
    intro a b c d nd bad
    change read s a b c = !read s a b d ∧ read s a b c = read s a c d ∧
      read s a b c = !read s b c d at bad
    have f := h4 (a,b,c,d)
    have t4 : bad4 s (a,b,c,d) = true := by
      simp only [bad4,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
      exact ⟨⟨⟨nd,bad.1⟩,bad.2.1⟩,bad.2.2⟩
    exact Bool.noConfusion (f.symm.trans t4)
  · rintro ⟨t,ac,eq⟩
    refine ⟨?_,?_,?_⟩
    · rintro ⟨a,b,c⟩
      by_cases nd : [a,b,c].Nodup
      · simp only [bad3,eq,t.rev a b c nd,t.cyc a b c nd,beq_self_eq_true]
        simp
      · simp [bad3,nd]
    · rintro ⟨a,b,c,d⟩
      apply Bool.eq_false_iff.mpr
      simp only [ne_eq,bad4,eq,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
      rintro ⟨⟨⟨nd,x⟩,y⟩,z⟩
      exact ac _ _ _ _ nd ⟨x,y,z⟩
    · rintro ⟨p,q,a,b,c⟩
      apply Bool.eq_false_iff.mpr
      simp only [ne_eq,bad5,eq,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
      rintro ⟨⟨nd,x⟩,y⟩
      exact (t.gp _ _ _ _ _ nd).elim (fun ne => ne x) (fun ne => ne y)

theorem tally_eq (G : Fin m → Pair (V n)) (s : Bits n) (t : Turns (V n))
    (h : read s = t.side) : (scan (hit G s)).1 = 2*score G t.cross := by
  rw [scan_spec, double _ t.law]
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have w : hit G s (i,j) = true ↔ t.cross (G i) (G j) := by
    simp only [hit,h,Bool.and_eq_true,decide_eq_true_eq,Turns.cross,Turns.hit]
  by_cases k : t.cross (G i) (G j)
  · rw [if_pos (w.mpr k),yes k]
  · rw [if_neg (mt w.mp k),no k]

theorem accepts (G : Fin m → Pair (V n)) (k : ℕ) (s : Bits n) :
    (run G k s).1 = true ↔
      ∃ t : Turns (V n), t.Acyclic ∧ read s = t.side ∧ k ≤ score G t.cross := by
  simp only [run,decide_eq_true_eq]
  constructor
  · rintro ⟨a,b,c,d⟩
    obtain ⟨t,h,e⟩ := (valid_iff s).mp ⟨a,b,c⟩
    rw [tally_eq G s t e] at d
    exact ⟨t,h,e,by omega⟩
  · rintro ⟨t,h,e,le⟩
    obtain ⟨a,b,c⟩ := (valid_iff s).mpr ⟨t,h,e⟩
    exact ⟨a,b,c,by rw [tally_eq G s t e]; omega⟩

theorem correct (G : Fin m → Pair (V n)) (k : ℕ) :
    (∃ s, (run G k s).1 = true) ↔ k ≤ opt abstractOrders G := by
  constructor
  · rintro ⟨s,ok⟩
    obtain ⟨t,h,_,le⟩ := (accepts G k s).mp ok
    exact le.trans (le_opt abstractOrders G ⟨t,h,trivial,rfl⟩)
  · intro le
    obtain ⟨R,⟨t,h,_,rfl⟩,optimum⟩ := attained abstractOrders G
    exact ⟨encode t,(accepts G k _).mpr ⟨t,h,decode t,by rw [optimum]; exact le⟩⟩

open Pseudolinear

/-- With at most two labels no representation theorem is needed.
Nonemptiness is explicit because the predicate on drawings is a parameter. -/
theorem small {Q : Type} (G : Fin m → Pair (V n)) (low : n < 3)
    (arc : Fin m → unitInterval → Q) :
    opt abstractOrders G = 0 ∧ arcTotal G arc (fun _ => 1) = 0 := by
  have few (a b c : Fin n) : ¬ (a ≠ b ∧ a ≠ c ∧ b ≠ c) := by omega
  obtain ⟨R,⟨t,_,_,rfl⟩,best⟩ := attained abstractOrders G
  have absent (i j : Fin m) : ¬ t.cross (G i) (G j) := by
    intro cr
    have u := cr.1
    simp at u
    exact few _ _ _ ⟨u.1.1,u.1.2.1,u.2.1.1⟩
  have arcs (i j : Fin m) : ¬ arcCross G arc i j := by
    rintro ⟨h,e,_⟩
    exact few _ _ _ ⟨e,h.1,h.2.2.1⟩
  constructor
  · rw [← best]
    simp only [score,pairs,tally,no (absent _ _),sum_const_zero,Nat.zero_div]
  · simp [arcTotal,mark,arcs]

theorem drawing_iff {Q : Type} (G : Fin m → Pair (V n)) (k : ℕ)
    (allowed : (Fin m → unitInterval → Q) → Prop)
    (exists_small : n < 3 → ∃ a, allowed a)
    (forward : 3 ≤ n → ∀ t : Turns (V n), t.Acyclic → Represents G allowed t)
    (backward : 3 ≤ n → ∀ a, allowed a → Completes G a) :
    (∃ s, (run G k s).1 = true) ↔
      ∃ a, allowed a ∧ (k : ℝ) ≤ arcTotal G a (fun _ => 1) := by
  rw [correct]
  by_cases low : n < 3
  · obtain ⟨a,ok⟩ := exists_small low
    rw [(small G low a).1]
    constructor
    · intro h
      exact ⟨a,ok,by rw [(small G low a).2]; exact_mod_cast h⟩
    · rintro ⟨b,_,h⟩
      rw [(small G low b).2] at h
      exact_mod_cast h
  have hi := Nat.le_of_not_lt low
  have best := characterization G allowed (forward hi) (backward hi)
  constructor
  · intro h
    obtain ⟨a,ok,e⟩ := best.1
    exact ⟨a,ok,by rw [e]; exact Nat.cast_le.mpr h⟩
  · rintro ⟨a,ok,h⟩
    exact Nat.cast_le (α:=ℝ) |>.mp (h.trans (best.2 ⟨a,ok,rfl⟩))

end MRCN.Split.OrderVerifier
