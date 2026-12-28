import MRCN.WireSweep

/-! # A triple condition for turning a dual sweep into primal curves
Every unordered pair has a distinct time. For x-ordered a,b,c the time
of ac lies between the other two times. This suffices for the weak dual
order at each event and the local inequalities of Wire.Sweep.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace MRCN.Split.Pseudolinear.Wire

structure Times (X : Type) (n : ℕ) where
  x : X ≃ Fin n
  τ : X → X → ℕ
  symm : ∀ a b, τ a b = τ b a
  unique : ∀ a b c d, x a < x b → x c < x d → τ a b = τ c d → a = c ∧ b = d
  between : ∀ a b c, x a < x b → x b < x c →
    (τ a b < τ a c ∧ τ a c < τ b c) ∨ (τ b c < τ a c ∧ τ a c < τ a b)

namespace Times
variable {X : Type} {n : ℕ} (T : Times X n)

def before (s : ℕ) (a b : X) : Prop :=
  (T.x a < T.x b ∧ s < T.τ a b) ∨ (T.x b < T.x a ∧ T.τ a b < s)

theorem trans (s : ℕ) (a b c : X) (ab : ¬ T.before s b a) (bc : ¬ T.before s c b) :
    ¬ T.before s c a := by
  by_cases p : a = b
  · rwa [p]
  by_cases q : b = c
  · rwa [← q]
  by_cases r : a = c
  · simp [r,before]
  have i := T.x.injective.ne p
  have j := T.x.injective.ne q
  have k := T.x.injective.ne r
  have abc := T.between a b c
  have acb := T.between a c b
  have bac := T.between b a c
  have bca := T.between b c a
  have cab := T.between c a b
  have cba := T.between c b a
  simp only [before,T.symm b a,T.symm c a,T.symm c b] at ab bc acb bac bca cab cba ⊢
  omega

def Link := {e : Pair X // T.x e.1 < T.x e.2}
def stamp (e : T.Link) := T.τ e.val.1 e.val.2

theorem stamp_inj : Function.Injective T.stamp := by
  intro e f h
  have q := T.unique _ _ _ _ e.property f.property h
  exact Subtype.ext (Prod.ext q.1 q.2)

open scoped Classical in
def band (e : T.Link) (p : X) : ℕ :=
  if T.before (T.stamp e) e.val.1 p then 0
  else if T.before (T.stamp e) p e.val.1 then 2 else 1

theorem local_order (p q : X) (pq : T.x p < T.x q) (e : T.Link) :
    (1 ≤ T.band e p → T.band e q ≤ 1 → T.stamp e ≤ T.τ p q) ∧
    (T.band e p ≤ 1 → 1 ≤ T.band e q → T.τ p q ≤ T.stamp e) := by
  have low (a : X) (h : 1 ≤ T.band e a) : ¬ T.before (T.stamp e) e.val.1 a := by
    intro z
    simp [band,z] at h
  have high (a : X) (h : T.band e a ≤ 1) : ¬ T.before (T.stamp e) a e.val.1 := by
    intro z
    have no : ¬ T.before (T.stamp e) e.val.1 a := by
      rw [before,T.symm e.val.1 a]
      unfold before at z
      omega
    simp [band,z,no] at h
  constructor
  · intro hp hq
    by_contra! w
    exact T.trans _ _ _ _ (low _ hp) (high _ hq) (Or.inr ⟨pq,by rwa [T.symm q p]⟩)
  · intro hp hq
    by_contra! w
    exact T.trans _ _ _ _ (low _ hq) (high _ hp) (Or.inl ⟨pq,w⟩)

variable [Nontrivial X]

omit [Nontrivial X] in
private def connect (a b : X) (ne : a ≠ b) : T.Link :=
  if h : T.x a < T.x b then ⟨(a,b),h⟩ else
    ⟨(b,a),lt_of_le_of_ne (not_lt.mp h) (T.x.injective.ne ne.symm)⟩

open scoped Classical in
def row (e : Pair X) : T.Link :=
  if h : e.1 = e.2 then T.connect e.1 (exists_ne e.1).choose (exists_ne e.1).choose_spec.symm
  else T.connect e.1 e.2 h

theorem swap (e : Pair X) : T.row e.swap = T.row e := by
  obtain ⟨a,b⟩ := e
  by_cases h : a = b
  · subst b
    rfl
  rcases lt_or_gt_of_ne (T.x.injective.ne h) with l|l <;>
    simp [row,h,Ne.symm h,connect,l,l.not_gt]

theorem event {a b : X} (ab : a ≠ b) : T.stamp (T.row (a,b)) = T.τ a b := by
  simp only [row,dif_neg ab,connect]
  split <;> simp [stamp,T.symm b a]

theorem incident (e : Pair X) : T.band (T.row e) e.1 = 1 := by
  have aux (a b : X) (ne : a ≠ b) : T.band (T.connect a b ne) a = 1 := by
    unfold connect
    split <;> simp [band,before,stamp,T.symm a b]
  unfold row
  split <;> apply aux

def sweep : Sweep X T.Link n where
  order := T.x
  time := T.stamp
  distinct := T.stamp_inj
  row := T.row
  swap := T.swap
  band := T.band
  bound e p := by unfold band; split_ifs <;> decide
  through := T.incident
  local_order p q pq e := by
    rw [T.event (fun h => pq.ne (congrArg T.x h))]
    exact T.local_order p q pq e

end Times
end MRCN.Split.Pseudolinear.Wire
