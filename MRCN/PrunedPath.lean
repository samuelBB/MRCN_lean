import MRCN.BandBits
import MRCN.Retained

/-! # Pruning entire subtrees for the price of their roots
A tree node is indexed by its entry terminal. Both terminals use the
same ancestor set. Charge each marked entry once even if all its
descendants are lost. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Bypass
open Finset

def ancestors : ℕ → ℕ → Finset ℕ
  | 0,_ => {0}
  | h+1,v =>
    if v = 0 ∨ v = last (h+1) then {0}
    else if v ≤ last h + 1 then insert 0 ((ancestors h (v-1)).image L)
    else insert 0 ((ancestors h (v-(last h+2))).image (R h))

def pruned (h : ℕ) (mark : ℕ → Bool) (v : ℕ) :=
  decide (∃ x ∈ ancestors h v, mark x = true)

theorem clear_iff {h v : ℕ} {m : ℕ → Bool} :
    pruned h m v = false ↔ ∀ x ∈ ancestors h v, m x = false := by simp [pruned]

private theorem ends (h : ℕ) (m : ℕ → Bool) (e : m 0 = false) :
    pruned h m 0 = false ∧ pruned h m (last h) = false := by
  cases h <;> simp [clear_iff,ancestors,e]

private theorem left_clear (h v : ℕ) (m : ℕ → Bool) (e : m 0 = false) (b : v ≤ last h) :
    pruned (h+1) m (L v) = pruned h (m ∘ L) v := by
  have a : L v ≠ 0 := by unfold L; omega
  have c : L v ≠ last (h+1) := by rw [last]; unfold L; omega
  have d : L v ≤ last h + 1 := by unfold L; omega
  have f : L v - 1 = v := by unfold L; omega
  simp [pruned,ancestors,a,c,d,f,e]

private theorem right_clear (h v : ℕ) (m : ℕ → Bool) (e : m 0 = false) (b : v ≤ last h) :
    pruned (h+1) m (R h v) = pruned h (m ∘ R h) v := by
  have a : R h v ≠ 0 := by unfold R; omega
  have c : R h v ≠ last (h+1) := by rw [last]; unfold R; omega
  have d : ¬ R h v ≤ last h + 1 := by unfold R; omega
  have f : R h v - (last h+2) = v := by unfold R; omega
  simp [pruned,ancestors,a,c,d,f,e]

private theorem lift_clear {h n i j d : ℕ} {m g : ℕ → Bool} {f : ℕ → ℕ}
    (arc : ∀ {a b}, Arc h a b → Arc n (f a) (f b))
    (ok : ∀ v, v ≤ last h → m (f v) = g v)
    (p : Path h g i j d) : Path n m (f i) (f j) d := by
  induction p with
  | edge a u v =>
    have o := ordered a
    exact .edge (arc a) ((ok _ (o.1.le.trans o.2)).trans u) ((ok _ o.2).trans v)
  | append _ _ a b => exact a.append b

theorem pruned_path (h : ℕ) (m : ℕ → Bool) (e : m 0 = false) :
    ∃ d, Path h (pruned h m) 0 (last h) d ∧ 2^h ≤ d + 2*loss h m := by
  induction h generalizing m with
  | zero => exact ⟨1,.edge (.bypass 0) (ends _ m e).1 (ends _ m e).2,by simp⟩
  | succ n ih =>
    obtain ⟨s,t⟩ := ends (n+1) m e
    have parts : loss n (m ∘ L) + loss n (m ∘ R n) ≤ loss (n+1) m := by
      simp only [loss,charge,Function.comp_def]
      omega
    have l := fun v => left_clear n v m e
    have r := fun v => right_clear n v m e
    by_cases ok : (m ∘ L) 0 = false ∧ (m ∘ R n) 0 = false
    · obtain ⟨d,p,hp⟩ := ih _ ok.1
      obtain ⟨a,q,hq⟩ := ih _ ok.2
      have p' := lift_clear Arc.left l p
      have q' := lift_clear (n:=n+1) Arc.right r q
      obtain ⟨x,y⟩ := live_ends p'
      obtain ⟨u,v⟩ := live_ends q'
      exact ⟨1+d+1+a+1,((((Path.edge (.enter n) s x.2).append p').append
        (.edge (.link n) y.2 u.2)).append q').append (.edge (.leave n) v.2 t),
        by rw [pow_succ]; omega⟩
    · refine ⟨1,.edge (.bypass _) s t,?_⟩
      have big : 2^n ≤ loss n (m ∘ L) ∨ 2^n ≤ loss n (m ∘ R n) := by
        by_cases a : (m ∘ L) 0 = false
        · exact .inr (root_cost _ _ (.inl (by grind)))
        · exact .inl (root_cost _ _ (.inl (by grind)))
      rw [pow_succ]
      omega

theorem pruned_bits {h : ℕ} (A : Slots.Atlas h) (m : ℕ → Bool) (b : ℕ)
    (D : Record.Decoded (Slots.retained A (pruned h m)) ((2:ℝ)^b) (pruned h m))
    (bill : 4 * loss h m ≤ 2^h) : 2^(2^h / 2) < 22+48*b := by
  have e : m 0 = false := by
    by_contra bad
    have q := root_cost h m (.inl (by simpa using bad))
    have := Nat.two_pow_pos h
    omega
  obtain ⟨d,p,size⟩ := pruned_path h m e
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega))
    (local_bits b (Slots.retainedProgram A _ D) p)
end MRCN.Bypass
