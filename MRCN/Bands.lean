import MRCN.TopBand
set_option autoImplicit false
namespace MRCN.Bypass

theorem split_loss (h : ℕ) (g : ℕ → Bool) :
    loss (h+1) g = 2^(h+1)*endsLost (h+1) g + loss h (g ∘ L) + loss h (g ∘ R h) := by
  simp only [loss,charge,endsLost,Function.comp_def,mul_add,mul_ite,mul_one,mul_zero]

theorem descend {n h : ℕ} {g : ℕ → Bool} (no : ¬Long n (h+1) g) :
    ¬Long n h (g ∘ L) ∧ ¬Long n h (g ∘ R h) := by
  constructor
  · rintro ⟨i,j,d,p,hp⟩
    exact no ⟨_,_,d,liftPath (n:=h+1) (gone:=g) (f:=L) Arc.left p,hp⟩
  · rintro ⟨i,j,d,p,hp⟩
    exact no ⟨_,_,d,liftPath (n:=h+1) (gone:=g) (f:=R h) Arc.right p,hp⟩

/-- Charge the first m+1 levels in the original units. The credit for
the remaining t levels is supplied uniformly by their subtrees. -/
theorem block_sum (n t m : ℕ) (g : ℕ → Bool) (no : ¬Long n (t+m) g)
    (tail : ∀ j, j+1 = t → ∀ f, ¬Long n j f →
        2^j*(t-n) ≤ 4*(n+1)*loss j f) :
    4*(n+1)*(2^t*prefixLoss t m g) + 2^(t+m)*(t-n) ≤ 4*(n+1)*loss (t+m) g := by
  induction m generalizing g with
  | zero =>
    simp only [Nat.add_zero,prefixLoss]
    cases t with
    | zero => simp [endsLost,loss,charge,last]
    | succ t =>
      obtain ⟨l,r⟩ := descend no
      rw [split_loss,pow_succ]
      linarith only [tail t rfl _ l,tail t rfl _ r]
  | succ m ih =>
    obtain ⟨l,r⟩ := descend (h:=t+m) no
    rw [prefixLoss,← Nat.add_assoc t m 1,split_loss,pow_succ 2 (t+m),pow_add 2 t m, pow_succ 2 m]
    have left := ih _ l
    have right := ih _ r
    rw [pow_add] at left right
    linarith only [left,right]

theorem necessary (n h : ℕ) (g : ℕ → Bool) (no : ¬Long n h g) :
    2^h*(h+1-n) ≤ 4*(n+1)*loss h g := by
  induction h using Nat.strong_induction_on generalizing g with
  | h h ih =>
    by_cases e : h < n
    · simp [show h+1-n = 0 by omega]
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt e)
    have u := block_sum n t n g no (by
      intro j e f p
      rw [← e];exact ih j (by omega) f p)
    have v := Nat.mul_le_mul_left ((n+1)*2^t) (costly no)
    have w := Nat.mul_le_mul_left (2^(t+n)) (show t+n+1-n ≤ n+1+(t-n) by omega)
    rw [pow_add] at w u ⊢
    linarith only [u,v,w]

theorem band_path {h n : ℕ} {g : ℕ → Bool} (size : n ≤ h)
    (bill : 16*(n+1)*loss h g ≤ 2^h*(h+1)) : Long n h g := by
  by_contra no
  have r := necessary n h g no
  have p : 0 < (2:ℕ)^h := Nat.pow_pos (by decide)
  by_cases e : h+1 ≤ 2*(n+1)
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' size
    have q := block_sum n t n g no (by
      intro j e f bad
      rw [← e]; exact necessary n j f bad)
    have v := Nat.mul_le_mul_left ((n+1)*2^t) (costly no)
    have z := Nat.mul_le_mul_left (2^(t+n)) e
    have pos := Nat.mul_pos p (Nat.succ_pos n)
    rw [pow_add] at q bill z pos
    linarith only [v,q,z,bill,pos,Nat.zero_le ((2^t*2^n)*(t-n))]
  · have z := Nat.mul_le_mul_left (2^h) (show h+1 ≤ 2*(h+1-n) by omega)
    linarith only [z,r,bill,Nat.mul_pos p (Nat.succ_pos h)]
end MRCN.Bypass
