import MRCN.Slots
set_option autoImplicit false
noncomputable section
namespace MRCN.Slots
open Record Source Cells Bypass Finset
open scoped Classical
abbrev Face (h : ℕ) := Fin 8 ⊕ Id h × Fin 4
abbrev Pin (h : ℕ) := Bool ⊕ Id h
variable {h : ℕ}
def base : Pin h → Face h
  | .inl false => .inl 0
  | .inl true => .inl 1
  | .inr j => .inr (j,0)

def edge : Face h → Bool → Bool → Line h
  | .inl a,r,k => .inl (a,r,k)
  | .inr (j,a),r,k => .inr (.inr (j,.inl (a,r,k)))
def test (n : Fin 5) : Line h := .inr (.inl n)
def cmp (j : Id h) : Line h := .inr (.inr (j,.inr ()))
def q : Face h → Option Bool → Option Bool → Lab h
  | .inl a,x,y => .inl (.inl (.inl (a,x,y)))
  | .inr (j,a),x,y => .inl (.inr (j,.inl (a,x,y)))
def pin : Pin h → Bool → Lab h
  | .inl a,b => .inl (.inl (.inr (a,b)))
  | .inr j,b => .inl (.inr (j,.inr b))
def who : Face h → Option ℕ
  | .inl _ => none
  | .inr (j,_) => some j.val

/-- A simultaneous configuration of geometric blocks. Tests are axis,
0/1, 1/2, lower and upper cuts, respectively. -/
structure Atlas (h : ℕ) where
  B : Face h → Block
  T : Fin 5 → Form
  C : Id h → Form
  pierces : ∀ a, Pierced (B (base a)) (T 0)
  cuts : ∀ k, k ≠ 0 → Anchored (B (.inl 0)) (B (.inl 1)) (T k)
  links : ∀ j, Anchored (B (.inl 0)) (B (.inl 1)) (C j)
  pGate : Built (B (.inl 4)) (B (.inl 2)) (B (.inl 3)) (B (.inl 0)) (B (.inl 1))
  jGate : Built (B (.inl 5)) (B (.inl 0)) (B (.inl 2)) (B (.inl 1)) (B (.inl 3))
  tGate : Built (B (.inl 6)) (B (.inl 4)) (B (.inl 5)) (B (.inl 2)) (B (.inl 1))
  dGate : Built (B (.inl 7)) (B (.inl 6)) (B (.inl 3)) (B (.inl 0)) (B (.inl 1))
  p01 : Above (B (.inl 4)) (T 1)
  p12 : OnNine (B (.inl 4)) (T 2)
  d12 : Above (B (.inl 7)) (T 2)
  dlo : OnNine (B (.inl 7)) (T 3)
  lift : ∀ j, Built (B (.inr (j,1))) (B (.inl 0)) (B (.inl 2)) (B (.inr (j,0))) (B (.inl 3))
  direction : ∀ j, Built (B (.inr (j,2))) (B (.inr (j,0))) (B (.inl 2)) (B (.inl 1)) (B (.inl 3))
  result : ∀ j, Built (B (.inr (j,3))) (B (.inr (j,1))) (B (.inr (j,2))) (B (.inl 0)) (B (.inl 1))
  low : ∀ j, Above (B (.inr (j,0))) (T 3)
  high : ∀ j, OnNine (B (.inr (j,0))) (T 4)
  sqHigh : ∀ j, OnNine (B (.inr (j,3))) (T 4)
  before : ∀ i j : Id h, Arc h i.val j.val → OnNine (B (.inr (i,3))) (C j)
  after : ∀ j, Above (B (.inr (j,0))) (C j)

variable (A : Atlas h)
def rail (B : Block) (r k : Bool) := if r then B.u k else B.f k

def form : Line h → Form
  | .inl (a,r,k) => rail (A.B (.inl a)) r k
  | .inr (.inl k) => A.T k
  | .inr (.inr (j,.inl (a,r,k))) => rail (A.B (.inr (j,a))) r k
  | .inr (.inr (j,.inr _)) => A.C j

def sample (a : Pin h) (b : Bool) := if b then (A.pierces a).choose_spec.choose
    else (A.pierces a).choose
def point : Lab h → Pt
  | .inl (.inl (.inl (a,x,y))) => (A.B (.inl a)).q x y
  | .inl (.inl (.inr (a,b))) => sample A (.inl a) b
  | .inl (.inr (j,.inl (a,x,y))) => (A.B (.inr (j,a))).q x y
  | .inl (.inr (j,.inr b)) => sample A (.inr j) b
  | .inr _ => (0,0)

theorem genuine {f : Form} {p q : Pt} (x : f.val p < 0) (y : 0 < f.val q) :
    Genuine f := by
  by_contra! e
  unfold Genuine at e
  push_neg at e
  simp [Form.val,e.1,e.2] at x y
  exact x.not_gt y

theorem rails (B : Block) (r k : Bool) : Genuine (rail B r k) := by
  cases r
  · exact genuine (f:=B.f k) (p:=B.q none none) (q:=B.q (some k) none)
      (by simpa using B.first none none k) (by simpa using B.first (some k) none k)
  · exact genuine (f:=B.u k) (p:=B.q none none) (q:=B.q none (some k))
      (by simpa using B.second none none k) (by simpa using B.second none (some k) k)

theorem real_line (i : Line h) : Genuine (form A i) := by
  rcases i with ⟨a,r,k⟩|k|⟨j,⟨a,r,k⟩|_⟩
  · exact rails _ _ _
  · by_cases e : k = 0
    · subst k
      obtain ⟨x,y,_,_,u,v⟩ := A.pierces (.inl false)
      exact genuine u v
    · exact genuine ((A.cuts k e).1 none none) ((A.cuts k e).2 none none)
  · exact rails _ _ _
  · exact genuine ((A.links j).1 none none) ((A.links j).2 none none)

def data : Raw (Line h) (Lab h) where
  p := .inr true
  m := .inr false
  ne := by simp
  used := fun i => (mask i).filter fun v => (form A i).val (point A v) ≠ 0
  pos := fun i v => decide (0 < (form A i).val (point A v))
  noP := fun i e => no_pole i true (mem_filter.mp e).1
  noM := fun i e => no_pole i false (mem_filter.mp e).1
  owner := own

theorem small : LinearSize (data A) h := linear rfl (fun _ => filter_subset _ _)
theorem realized : realizable (data A) := by
  refine ⟨point A,form A,fun i => ⟨real_line A i,?_⟩⟩
  intro v hv
  have ne : (form A i).val (point A v) ≠ 0 := (mem_filter.mp hv).2
  rcases ne.lt_or_gt with g|g
  · simp [data,Strict,g,not_lt.mpr g.le]
  · simp [data,Strict,g]

theorem write {i : Line h} {v : Lab h} {b : Bool} (m : v ∈ mask i)
    (s : Strict b ((form A i).val (point A v))) : (rawSheet (data A)).has i v b := by
  cases b
  · change (form A i).val (point A v) < 0 at s
    simp [rawSheet,data,m,s.ne,not_lt.mpr s.le]
  · change 0 < (form A i).val (point A v) at s
    simp [rawSheet,data,m,s.ne',s]

@[simp] theorem edge_eval (a : Face h) (r k) :
    form A (edge a r k) = rail (A.B a) r k := by cases a <;> rfl
@[simp] theorem q_eval (a : Face h) (x y) :
    point A (q a x y) = (A.B a).q x y := by cases a <;> rfl
@[simp] theorem pin_eval (a : Pin h) (b) :
    point A (pin a b) = sample A a b := by cases a <;> rfl
end MRCN.Slots
