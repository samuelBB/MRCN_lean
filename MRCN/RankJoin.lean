import MRCN.Transition
set_option autoImplicit false
namespace MRCN.Ranking
open Bypass
variable {α : Type} {h K : ℕ}

/-- Concatenation in the traversal order: entry, two children, exit. -/
def glue (h : ℕ) (a : α) (x y : ℕ → α) (b : α) (v : ℕ) : α :=
  if v = 0 then a else if v = last (h+1) then b
  else if v ≤ last h+1 then x (v-1) else y (v-(last h+2))

variable (a : α) (x y : ℕ → α) (b : α)
@[simp] theorem start : glue h a x y b 0 = a := rfl
@[simp] theorem finish : glue h a x y b (last (h+1)) = b := by
  simp [glue,(last_pos _).ne']
theorem left {i : ℕ} (e : i ≤ last h) : glue h a x y b (L i) = x i := by
  simp only [glue,L,last]
  split_ifs <;> first | omega | congr 1;omega
theorem right {i : ℕ} (e : i ≤ last h) : glue h a x y b (R h i) = y i := by
  simp only [glue,R,last]
  split_ifs <;> first | omega | congr 1;omega

theorem loss_eq {f g : ℕ → Bool} (e : ∀ i, i ≤ last h → f i = g i) :
    loss h f = loss h g := by
  unfold loss
  rw [← sum_charge,← sum_charge]
  apply Finset.sum_congr rfl
  intro i hi
  simp [e i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

def flag (u : Bool) : ℕ := if u then 1 else 0

theorem glued_loss (h : ℕ) (a b : Bool) (x y : ℕ → Bool) :
    loss (h+1) (glue h a x y b) =
      2^(h+1)*(flag a + flag b) + loss h x + loss h y := by
  rw [split_loss,loss_eq (f:=glue h a x y b ∘ L) (g:=x) (fun _ e => left a x y b e),
    loss_eq (f:=glue h a x y b ∘ R h) (g:=y) (fun _ e => right a x y b e)]
  simp only [endsLost,flag,start,finish]

def Valid (K h : ℕ) (f : ℕ → ℕ) (g : ℕ → Bool) :=
  (∀ i, i ≤ last h → f i ≤ last K) ∧
  (∀ i j, Arc h i j → g j = false → f i < f j)

theorem glue_valid {s t : ℕ} {u v : Bool} {x y : ℕ → ℕ} {p q : ℕ → Bool}
    (l : Valid K h x p) (r : Valid K h y q)
    (ab : s < t) (hi : t ≤ last K)
    (enter : p 0 = false → s < x 0) (link : q 0 = false → x (last h) < y 0)
    (leave : v = false → y (last h) < t) :
    Valid K (h+1) (glue h s x y t) (glue h u p q v) := by
  constructor
  · intro i e
    unfold glue
    split_ifs
    · omega
    · exact hi
    · exact l.1 _ (by omega)
    · simp only [last] at *
      exact r.1 _ (by omega)
  intro i j e g
  cases e with
  | bypass => simpa using ab
  | enter =>
    rw [left _ _ _ _ (Nat.zero_le _)] at g
    rw [start,left _ _ _ _ (Nat.zero_le _)]
    exact enter g
  | link =>
    rw [right _ _ _ _ (Nat.zero_le _)] at g
    rw [left _ _ _ _ le_rfl,right _ _ _ _ (Nat.zero_le _)]
    exact link g
  | leave =>
    rw [finish] at g
    rw [right _ _ _ _ le_rfl,finish]
    exact leave g
  | left a =>
    obtain ⟨ij,jb⟩ := ordered a
    rw [left _ _ _ _ jb] at g
    rw [left _ _ _ _ (ij.le.trans jb),left _ _ _ _ jb]
    exact l.2 _ _ a g
  | right a =>
    obtain ⟨ij,jb⟩ := ordered a
    rw [right _ _ _ _ jb] at g
    rw [right _ _ _ _ (ij.le.trans jb),right _ _ _ _ jb]
    exact r.2 _ _ a g
end MRCN.Ranking
