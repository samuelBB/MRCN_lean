import MRCN.Weighted
set_option autoImplicit false
namespace MRCN.Bypass

/-- A path can begin below a deleted root. The scale parameter n is
one less than the number of levels in one band. -/
def Long (n h : ℕ) (g : ℕ → Bool) :=
  ∃ i j d, Path h g i j d ∧ 2^n ≤ 2*d

def endsLost (h : ℕ) (g : ℕ → Bool) :=
  (if g 0 then 1 else 0) + (if g (last h) then 1 else 0 : ℕ)

def prefixLoss (t : ℕ) : ℕ → (ℕ → Bool) → ℕ
  | 0,g => endsLost t g
  | n+1,g => 2^(n+1)*endsLost (t+n+1) g +
    prefixLoss t n (g ∘ L) + prefixLoss t n (g ∘ R (t+n))

theorem top_cost (t n : ℕ) (g : ℕ → Bool)
    (e : g 0 = true ∨ g (last (t+n)) = true) : 2^n ≤ prefixLoss t n g := by
  have b : 1 ≤ endsLost (t+n) g := by
    unfold endsLost;rcases e with e|e <;> rw [if_pos e] <;> omega
  cases n with
  | zero => simpa [prefixLoss] using b
  | succ n =>
    rw [prefixLoss]
    change 1 ≤ endsLost (t+n+1) g at b
    have u := Nat.mul_le_mul_left (2^(n+1)) b
    omega

theorem traverse_top (t h : ℕ) (gone : ℕ → Bool) (e : gone 0 = false)
    (f : gone (last (t+h)) = false) :
    ∃ d, Path (t+h) gone 0 (last (t+h)) d ∧ 2^h ≤ d+2*prefixLoss t h gone := by
  induction h generalizing gone with
  | zero => exact ⟨1,.edge (.bypass t) e f,by simp⟩
  | succ n ih =>
    have parts : 2*(prefixLoss t n (gone ∘ L)+prefixLoss t n (gone ∘ R (t+n))) ≤ 2*prefixLoss t (n+1) gone := by
      rw [prefixLoss]
      omega
    by_cases ok : (gone (L 0) = false ∧ gone (L (last (t+n))) = false) ∧
                   (gone (R (t+n) 0) = false ∧ gone (R (t+n) (last (t+n))) = false)
    · obtain ⟨d,p,hp⟩ := ih (gone ∘ L) ok.1.1 ok.1.2
      obtain ⟨v,q,hq⟩ := ih (gone ∘ R (t+n)) ok.2.1 ok.2.2
      have p' := liftPath (n:=t+n+1) (gone:=gone) (f:=L) Arc.left p
      have q' := liftPath (n:=t+n+1) (gone:=gone) (f:=R (t+n)) Arc.right q
      refine ⟨1+d+1+v+1,?_,?_⟩
      · exact ((((Path.edge (.enter (t+n)) e ok.1.1).append p').append
          (.edge (.link (t+n)) ok.1.2 ok.2.1)).append q').append (.edge (.leave (t+n)) ok.2.2 f)
      · rw [pow_succ]; omega
    · refine ⟨1,.edge (.bypass _) e f,?_⟩
      have hh : 2^n ≤ prefixLoss t n (gone ∘ L) ∨ 2^n ≤ prefixLoss t n (gone ∘ R (t+n)) := by
        by_cases kl : gone (L 0) = false ∧ gone (L (last (t+n))) = false
        · right; apply top_cost
          simp only [Function.comp_apply]; grind
        · left; apply top_cost
          simp only [Function.comp_apply]; grind
      rw [pow_succ]; omega


theorem costly {t n : ℕ} {g : ℕ → Bool} (no : ¬Long n (t+n) g) :
    2^n ≤ 4*prefixLoss t n g := by
  by_cases e : g 0 = true ∨ g (last (t+n)) = true
  · have := top_cost t n g e;omega
  obtain ⟨d,u,v⟩ := traverse_top t n g (by grind) (by grind)
  have b : ¬2^n ≤ 2*d := fun q => no ⟨_,_,_,u,q⟩
  omega
end MRCN.Bypass
