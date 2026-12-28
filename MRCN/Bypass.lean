import MRCN.Base
set_option autoImplicit false
namespace MRCN.Bypass
/-- The vertices are the integers 0 through last h in recursive traversal
order, not the graph vertices of the crossing instance. -/
def last : ℕ → ℕ
  | 0 => 1
  | h+1 => 2 * last h + 3

theorem vertex_count (h : ℕ) : last h + 3 = 4*2^h := by
  induction h with
  | zero => rfl
  | succ n ih => rw [last,pow_succ]; omega

def L (v : ℕ) := 1+v
def R (h v : ℕ) := last h+2+v

inductive Arc : ℕ → ℕ → ℕ → Prop where
  | bypass (h) : Arc h 0 (last h)
  | enter (h) : Arc (h+1) 0 (L 0)
  | link (h) : Arc (h+1) (L (last h)) (R h 0)
  | leave (h) : Arc (h+1) (R h (last h)) (last (h+1))
  | left {h i j} : Arc h i j → Arc (h+1) (L i) (L j)
  | right {h i j} : Arc h i j → Arc (h+1) (R h i) (R h j)

theorem last_pos (h : ℕ) : 0 < last h := by cases h <;> simp [last]
theorem ordered {h i j : ℕ} (e : Arc h i j) : i < j ∧ j ≤ last h := by
  induction e with
  | bypass h => exact ⟨last_pos h,le_rfl⟩
  | _ => simp only [L,R,last] at *; omega

/-- The only possible predecessor other than the previous integer is the
entry terminal of the subtree ending here. -/
theorem predecessors {h j : ℕ} : ∃ x, ∀ i, Arc h i j → i+1=j ∨ i=x := by
  induction h generalizing j with
  | zero =>
    refine ⟨0,?_⟩
    intro i e
    cases e
    exact Or.inr rfl
  | succ n ih =>
    obtain ⟨xl,hl⟩ := @ih (j-1)
    obtain ⟨xr,hr⟩ := @ih (j-(last n+2))
    refine ⟨if j=last (n+1) then 0 else if j≤last n+1 then L xl else R n xr,?_⟩
    intro i e
    cases e with
    | bypass => simp
    | enter => left; rfl
    | link => left; unfold L R; omega
    | leave => left; rw [last]; unfold R; omega
    | @left _ a b f =>
      have g := ordered f
      have et : L b-1=b := by unfold L; omega
      rw [et] at hl
      have hh := hl a f
      simp only [last,L,R] at *
      split_ifs <;> omega
    | @right _ a b f =>
      have g := ordered f
      have et : R n b - (last n+2)=b := by unfold R; omega
      rw [et] at hr
      have hh := hr a f
      simp only [last,L,R] at *
      split_ifs <;> omega

/-- Sum over the actual integer labels. A terminal is charged its leaf mass. -/
def charge : ℕ → (ℕ → ℕ → ℕ) → ℕ
  | 0,w => w 0 1 + w 1 1
  | h+1,w => w 0 (2^(h+1)) + w (last (h+1)) (2^(h+1)) +
              charge h (fun v => w (L v)) + charge h (fun v => w (R h v))

def loss (h : ℕ) (gone : ℕ → Bool) : ℕ :=
  charge h (fun v s => if gone v then s else 0)

theorem mass (h : ℕ) : charge h (fun _ s => s) = 2*2^h*(h+1) := by
  induction h with
  | zero => rfl
  | succ n ih => simp only [charge,ih,pow_succ]; ring

theorem root_cost (h : ℕ) (gone : ℕ → Bool)
    (he : gone 0 = true ∨ gone (last h) = true) : 2^h ≤ loss h gone := by
  unfold loss
  cases h with
  | zero => simp only [last] at he; rcases he with he|he <;> simp [charge,he]
  | succ n => rcases he with he|he <;> simp only [charge,he,if_true] <;> omega

/-- A nonempty path. Vertex repetition is impossible by ordered. -/
inductive Path (h : ℕ) (gone : ℕ → Bool) : ℕ → ℕ → ℕ → Prop where
  | edge {i j} : Arc h i j → gone i = false → gone j = false → Path h gone i j 1
  | append {i j k a b} : Path h gone i j a → Path h gone j k b → Path h gone i k (a+b)

theorem liftPath {h n i j d : ℕ} {gone : ℕ → Bool} {f : ℕ → ℕ}
    (hf : ∀ {a b}, Arc h a b → Arc n (f a) (f b))
    (p : Path h (gone ∘ f) i j d) : Path n gone (f i) (f j) d := by
  induction p with
  | edge e u v => exact .edge (hf e) u v
  | append _ _ u v => exact .append u v

theorem traverse (h : ℕ) (gone : ℕ → Bool) (e : gone 0 = false)
    (f : gone (last h) = false) :
    ∃ d, Path h gone 0 (last h) d ∧ 2^h ≤ d+2*loss h gone := by
  induction h generalizing gone with
  | zero => exact ⟨1,.edge (.bypass 0) e f,by simp⟩
  | succ n ih =>
    have parts : 2*(loss n (gone ∘ L)+loss n (gone ∘ R n)) ≤ 2*loss (n+1) gone := by
      simp only [loss,charge,Function.comp_def]
      omega
    by_cases ok : (gone (L 0) = false ∧ gone (L (last n)) = false) ∧
                   (gone (R n 0) = false ∧ gone (R n (last n)) = false)
    · obtain ⟨d,p,hp⟩ := ih (gone ∘ L) ok.1.1 ok.1.2
      obtain ⟨t,q,hq⟩ := ih (gone ∘ R n) ok.2.1 ok.2.2
      have p' := liftPath (n:=n+1) (gone:=gone) (f:=L) Arc.left p
      have q' := liftPath (n:=n+1) (gone:=gone) (f:=R n) Arc.right q
      refine ⟨1+d+1+t+1,?_,?_⟩
      · exact ((((Path.edge (.enter n) e ok.1.1).append p').append
          (.edge (.link n) ok.1.2 ok.2.1)).append q').append (.edge (.leave n) ok.2.2 f)
      · rw [pow_succ]; omega
    · refine ⟨1,.edge (.bypass _) e f,?_⟩
      have hh : 2^n ≤ loss n (gone ∘ L) ∨ 2^n ≤ loss n (gone ∘ R n) := by
        by_cases kl : gone (L 0) = false ∧ gone (L (last n)) = false
        · right; apply root_cost
          simp only [Function.comp_apply]; grind
        · left; apply root_cost
          simp only [Function.comp_apply]; grind
      rw [pow_succ]; omega

theorem survive (h : ℕ) (gone : ℕ → Bool) (hcost : loss h gone < 2^h) :
    ∃ d, Path h gone 0 (last h) d ∧ 2^h ≤ d+2*loss h gone := by
  have good : ¬(gone 0 = true ∨ gone (last h) = true) :=
    fun bad => Nat.not_le.mpr hcost (root_cost h gone bad)
  exact traverse h gone (by grind) (by grind)

end MRCN.Bypass
