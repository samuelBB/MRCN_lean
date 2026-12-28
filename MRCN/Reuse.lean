import MRCN.Palette
import MRCN.Ranks
set_option autoImplicit false
noncomputable section
namespace MRCN.Template
open Slots Bypass Cells

def capacity (h : ℕ) := 2*2^(h+1)

def full {h : ℕ} (i : Id h) : Fin (capacity h) :=
  ⟨i.val,by
    have b := i.isLt
    have c := vertex_count h
    unfold capacity
    rw [pow_succ];omega⟩

variable {h : ℕ} (B : Bank (capacity h))

/-- Every predecessor output is negative; the input, as well as the
positive anchor, is positive. One comparator serves all incoming arcs. -/
def Link (p q : Fin (capacity h)) :=
  Anchored (B.A.B (.inl 0)) (B.A.B (.inl 1)) (B.A.C (B.pick q)) ∧
  OnNine (B.A.B (.inr (B.pick p,3))) (B.A.C (B.pick q)) ∧
  Above (B.A.B (.inr (B.pick q,0))) (B.A.C (B.pick q))

theorem link {p q : Fin (capacity h)} (e : p < q) : Link B p q :=
  ⟨B.A.links _,B.earlier p q e,B.A.after _⟩

/-- The same real geometry, pole choices and local signs are fixed before K.
Only retained heads impose predecessor-output signs. No coordinate size or
score bound is asserted in this lemma. -/
theorem reuse (h : ℕ) :
    ∃ B : Bank (capacity h),
      (∀ i j : Id h, Arc h i.val j.val → Link B (full i) (full j)) ∧
      ∀ K : ℕ, K ≤ h → ∃ (p : Id h → Fin (capacity h)) (gone : ℕ → Bool),
        (∀ i, (p i).val < capacity K) ∧
        (∀ i, colour B.A B.P B.M (B.pick (full i)) = colour B.A B.P B.M (B.pick (p i))) ∧
        (∀ i j : Id h, Arc h i.val j.val → gone j.val = false → Link B (p i) (p j)) ∧
        (K+1)*loss h gone ≤ 2*2^h*h := by
  obtain ⟨B⟩ := bank (capacity h)
  refine ⟨B,fun i j e => link B (show full i < full j from (ordered e).1),?_⟩
  intro K le
  obtain ⟨f,g,bound,rise,bill⟩ := Ranking.ranks h K
  have cap : capacity K ≤ capacity h := Nat.mul_le_mul_left 2
    (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ le))
  have ok (i : Id h) : f i.val < capacity K := bound i.val (Nat.le_of_lt_succ i.isLt)
  let p (i : Id h) : Fin (capacity h) := ⟨f i.val,(ok i).trans_le cap⟩
  exact ⟨p,g,ok,fun i => B.same _ _,fun i j e a =>
    link B (show p i < p j from rise _ _ e a),bill⟩
end MRCN.Template
