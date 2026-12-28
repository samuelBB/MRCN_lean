import MRCN.Finite
set_option autoImplicit false
noncomputable section
namespace MRCN.Source
open Strip Record Cells Size
open scoped Classical

def Genuine (f : Form) := f.a ≠ 0 ∨ f.b ≠ 0

/-- Along (t,t²) and its antipode every nonconstant form eventually
has opposite signs. This also works for repeated and parallel supports. -/
theorem dominates (f : Form) (h : Genuine f) :
    Large fun t => f.val (t,t^2)*f.val (-t,-(t^2)) < 0 := by
  have g : Large fun t => |f.c| < |t*f.a+t^2*f.b| := by
    by_cases e : f.b = 0
    · obtain ⟨K,hK⟩ := eventually_far f.a 0 |f.c| (Or.inl (h.resolve_right (not_not.mpr e)))
      exact ⟨K,fun t k => by simpa [e] using hK t k⟩
    · obtain ⟨K,hK⟩ := eventually_far f.b f.a |f.c| (Or.inl e)
      refine ⟨max 1 K, fun t ht => ?_⟩
      have u := max_lt_iff.mp ht
      dsimp only
      rw [show t*f.a+t^2*f.b = t*(t*f.b+f.a) by ring,abs_mul]
      exact (hK t u.2).trans_le (le_mul_of_one_le_left (abs_nonneg _)
        (u.1.le.trans (le_abs_self _)))
  obtain ⟨K,hK⟩ := g
  refine ⟨K,fun t ht => ?_⟩
  have e := pow_lt_pow_left₀ (hK t ht) (abs_nonneg _) (by decide : (2:ℕ) ≠ 0)
  rw [sq_abs,sq_abs] at e
  simp only [Form.val]
  linarith only [e]

variable {I V : Type} [Fintype I]
theorem poles (L : I → Form) (gen : ∀ i, Genuine (L i)) :
    ∃ a b : Pt, ∀ i, (L i).val a * (L i).val b < 0 := by
  obtain ⟨t,_,e⟩ := pick (allLarge fun i => dominates (L i) (gen i))
  exact ⟨(t,t^2),(-t,-(t^2)),e⟩

/-- Reserve two unused labels for the poles. -/
structure Raw (I V : Type) where
  p : V
  m : V
  ne : p ≠ m
  used : I → Finset V
  pos : I → V → Bool
  noP : ∀ i, p ∉ used i
  noM : ∀ i, m ∉ used i
  owner : I → Option ℕ

variable (D : Raw I V)
def rawSheet : Sheet I V :=
  ⟨fun i v b => v ∈ D.used i ∧ D.pos i v = b,D.owner⟩
def realizable := ∃ (z : V → Pt) (L : I → Form), ∀ i, Genuine (L i) ∧
  ∀ v ∈ D.used i, Strict (D.pos i v) ((L i).val (z v))

def total := ∑ i, ((D.used i).card+2:ℝ)
def cap (h : ℕ) (i : I) :=
  width ((D.used i).card+2) (request (budget (total D)) h (D.owner i))

def rows (h : ℕ) (flip : I → Bool) (i : I) : Row V where
  k := cap D h i - 2
  A := fun _ => (0,0)
  B := fun _ => (0,0)
  R := insert D.p (insert D.m (D.used i))
  pos := fun v => if v = D.p then true else if v = D.m then false
    else if flip i then !(D.pos i v) else D.pos i v

variable (h : ℕ) (flip : I → Bool)

theorem valid (i : I) : Valid (rows D h flip i) D.p D.m := by
  simp [Valid,rows,D.ne.symm]

theorem card (i : I) : (rows D h flip i).R.card = (D.used i).card+2 := by
  simp [rows,D.noM,D.noP,D.ne]
theorem reader_count : readers (rows D h flip) = total D := by
  simp [readers,total,card]
theorem sized : Sized (rows D h flip) D.owner h := by
  intro i
  rw [reader_count,card]
  change cap D h i - 2 + 2 = cap D h i
  exact Nat.sub_add_cancel (le_max_of_le_right (by omega : 2 ≤ 2 + _))

omit [Fintype I] in
theorem away {i : I} {v : V} (hv : v ∈ D.used i) : v ≠ D.p ∧ v ≠ D.m :=
  ⟨fun e => D.noP i (e ▸ hv),fun e => D.noM i (e ▸ hv)⟩

theorem extends_table (i : I) (v : V) (b : Bool) (q : (rawSheet D).has i v b) :
    (sheet (rows D h flip) D.owner flip).has i v b := by
  rcases q with ⟨hv,rfl⟩
  obtain ⟨ep,em⟩ := away D hv
  cases e : flip i <;> simp [sheet,rows,ep,em,e,hv]

theorem normalized (src : realizable D) :
    ∃ f z, Realizes (rows D h f) z := by
  obtain ⟨z,L,hL⟩ := src
  obtain ⟨a,b,g⟩ := poles L (fun i => (hL i).1)
  let f := fun i => decide ((L i).val a < 0)
  let F := fun i => scale (if f i then -1 else 1) (L i)
  let u := fun v => if v = D.p then a else if v = D.m then b else z v
  refine ⟨f,u,F,?_⟩
  intro i v hv
  have poles' : 0 < (F i).val a ∧ (F i).val b < 0 := by
    rcases diffSide (g i) with ⟨e,t⟩|⟨e,t⟩
    · simp [F,f,scaled,e.not_gt,e,t]
    · simp [F,f,scaled,e,t]
  change v ∈ insert D.p (insert D.m (D.used i)) at hv
  simp only [Finset.mem_insert] at hv
  rcases hv with rfl|rfl|hv
  · simpa [rows,u] using poles'.1
  · simpa [rows,u,D.ne.symm] using poles'.2
  · obtain ⟨ep,em⟩ := away D hv
    simpa only [rows,F,u,if_neg ep,if_neg em,scaled,Strict] using
      undo (f i) ((hL i).2 v hv)
end MRCN.Source
