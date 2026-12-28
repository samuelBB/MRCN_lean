import MRCN.TurnInsert

/-! # A time for every increasing pair
Induct on a prefix of the horizontal order. At the next column use
three disjoint intervals of natural numbers for the two old groups
and the intervening new events. No consecutive numbering is required.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 650000
namespace MRCN.Split.Turns.Insert
open Finset
variable {X : Type} {n : ℕ} {t : Turns X} {x : X ≃ Fin n}

structure Valid (t : Turns X) (x : X ≃ Fin n) (k : ℕ) (f : X → X → ℕ) : Prop where
  unique : ∀ a b c d, x a < x b → x c < x d → (x b).val < k → (x d).val < k →
    f a b = f c d → a = c ∧ b = d
  triples : ∀ a b c, x a < x b → x b < x c → (x c).val < k →
    Chain (t.side a b c) (f a b) (f a c) (f b c)

private theorem bound {Y : Type} [Fintype Y] (g : Y → ℕ) : ∃ B, ∀ a, g a < B := by
  refine ⟨(∑ a, g a) + 1,fun a => Nat.lt_succ_of_le ?_⟩
  exact single_le_sum (f:=g) (fun _ _ => Nat.zero_le _) (mem_univ a)

private theorem step [Fintype X] (h : t.Consistent x) (p : X) {k : ℕ}
    (pk : (x p).val = k) {f : X → X → ℕ} (good : Valid t x k f) :
    ∃ g, Valid t x (k+1) g := by
  classical
  obtain ⟨r,ord⟩ := incoming h p
  obtain ⟨B,b⟩ := bound (Sum.elim (fun e : X × X => f e.1 e.2) r)
  have small (a b' : X) : f a b' < B := b (.inl (a,b'))
  have low (a : X) : r a < B := b (.inr a)
  have apart (a c : X) (ap : x a < x p) (cp : x c < x p) (ac : x a < x c) : r a ≠ r c := by
    have o := ord a c ac cp
    cases e : t.side a c p
    · exact ((o.2).mpr e).ne'
    · exact ((o.1).mpr e).ne
  have prev (a : X) (ha : (x a).val < k+1) (ne : a ≠ p) : (x a).val < k := by
    have := x.injective.ne ne
    omega
  let g (a b : X) := if b = p then B + r a else shift B (t.side a b p) (f a b)
  refine ⟨g,?_,?_⟩
  · intro a b c d ab cd bk dk eq
    have i := small a b
    have j := small c d
    have l := low a
    have m := low c
    by_cases bp : b = p
    · subst b
      by_cases dp : d = p
      · subst d
        simp only [g,if_true,Nat.add_left_cancel_iff] at eq
        refine ⟨x.injective ?_,rfl⟩
        rcases lt_trichotomy (x a) (x c) with ac|e|ca
        · exact (apart a c ab cd ac eq).elim
        · exact e
        · exact (apart c a cd ab ca eq.symm).elim
      simp only [g,if_true,if_neg dp,shift] at eq
      split at eq <;> omega
    by_cases dp : d = p
    · subst d
      simp only [g,if_true,if_neg bp,shift] at eq
      split at eq <;> omega
    apply good.unique a b c d ab cd (prev b bk bp) (prev d dk dp)
    simp only [g,if_neg bp,if_neg dp,shift] at eq
    split_ifs at eq <;> omega
  · intro a b c ab bc ck
    have bp : b ≠ p := by intro e; subst b; omega
    by_cases cp : c = p
    · subst c
      simp only [g,if_true,if_neg bp]
      exact fresh (small a b) (low a) (ord a b ab bc)
    have ck' := prev c ck cp
    simp only [g,if_neg cp,if_neg bp]
    exact old (small a b) (small a c) (small b c) (h a b c p ab bc (by omega))
      (good.triples a b c ab bc ck')

theorem schedule [Fintype X] (h : t.Consistent x) (k : ℕ) (kn : k ≤ n) :
    ∃ f, Valid t x k f := by
  induction k with
  | zero =>
    refine ⟨fun _ _ => 0,?_,?_⟩
    · intro a b c d _ _ hb
      omega
    · intro a b c _ _ hc
      omega
  | succ k ih =>
    obtain ⟨f,hf⟩ := ih (by omega)
    let p := x.symm ⟨k,kn⟩
    exact step h p (by simp [p]) hf

end MRCN.Split.Turns.Insert
