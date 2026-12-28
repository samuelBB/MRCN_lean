import MRCN.Supply

/-! # Routing shared points down the bypass tree
Every shared point has two forks per tree node. The first supplies
a local chain and the second fork. The latter supplies the two child
nodes. Ordinary points have just one local chain each. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace MRCN.Branch
open Incidence.Bounded Slots Bypass
open scoped Classical
variable {h : ℕ}
abbrev SourcePt (h : ℕ) := Base (Line h) (Lab h)
def home : SourcePt h → Option ℕ
  | .inl v => site v
  | .inr (i,_) => Slots.own i
abbrev SharedPt (h : ℕ) := {x : SourcePt h // home x = none}
abbrev Hub (h : ℕ) := SharedPt h × Place h × Bool
abbrev Socket (h : ℕ) := Input (Line h) (Lab h) (Hub h)

def hubInput : Hub h → Socket h
  | (x,p,true) => .inr ((x,p,false),true)
  | (x,⟨[],_⟩,false) => .inl x.val
  | (x,⟨b::p,hp⟩,false) => .inr ((x,⟨p,by simp at hp; omega⟩,true),b)

theorem hub_inj : Function.Injective (@hubInput h) := by
  rintro ⟨x,⟨p,a⟩,b⟩ ⟨y,⟨q,c⟩,d⟩ e
  cases b <;> cases d <;> cases p <;> cases q <;>
    simp [hubInput,Subtype.ext_iff] at e ⊢ <;> tauto

def hubLevel (n : Hub h) := 2*(h - n.2.1.val.length) + if n.2.2 then 0 else 1

theorem hub_down (n m : Hub h) (b : Bool) (e : hubInput n = .inr (m,b)) :
    hubLevel n < hubLevel m := by
  rcases n with ⟨x,⟨p,a⟩,d⟩
  cases d <;> cases p <;> simp [hubInput] at e
  all_goals rw [← e.1]; simp [hubLevel,List.length_cons] at a ⊢ <;> omega

def outlet (x : SourcePt h) (v : ℕ) : Socket h :=
  if e : home x = none then .inr ((⟨x,e⟩,dest h v,false),false) else .inl x

theorem hub_free (n : Hub h) (x : SourcePt h) (v : ℕ) : hubInput n ≠ outlet x v := by
  rcases n with ⟨y,⟨p,a⟩,d⟩
  unfold outlet
  split
  · cases d <;> cases p <;> simp [hubInput]
  · rename_i ne
    cases d <;> cases p <;> simp [hubInput]
    exact fun e => ne (e ▸ y.property)

def hubBase (n : Hub h) := n.1.val
theorem hub_same (n : Hub h) : origin hubBase (hubInput n) = hubBase n := by
  rcases n with ⟨x,⟨p,a⟩,b⟩
  cases b <;> cases p <;> rfl

theorem outlet_base (x : SourcePt h) (v : ℕ) : origin hubBase (outlet x v) = x := by
  unfold outlet
  split <;> rfl

variable (A : Atlas h)
abbrev Check := Test (data A).used
abbrev Request := Use (data A).used
abbrev Fork := Hub h ⊕ Request A

def focus : Check A → ℕ
  | .inl i => (Slots.own i).getD 0
  | .inr p => (Slots.own p.val.1).getD ((site p.val.2).getD 0)

def pointOf := pt (data A).used (data A).pos

def supply : Supply (data A).used (data A).pos (Hub h) where
  feed := hubInput
  start := fun u => outlet (pointOf A u) (focus A u.1)
  once := hub_inj
  free := fun n _ => hub_free n _ _
  base := hubBase
  level := hubLevel
  down := hub_down
  same := hub_same
  route := fun _ => outlet_base _ _

def network : Network A (Fork A) := (supply A).forest

def socketKey : Socket h → ℕ
  | .inl x => key (dest h ((home x).getD 0))
  | .inr (n,_) => key n.2.1

def requestKey (u : Request A) := socketKey ((supply A).start u)
def invoice : Ticket A (Fork A) → ℕ
  | .inl (.inl n,_) => key n.2.1
  | .inl (.inr u,_) => requestKey A u
  | .inr (t,_) => key (dest h (focus A t))

theorem local_price (u : Request A) :
    price h (requestKey A u) = price h ((home (pointOf A u)).getD (focus A u.1)) := by
  simp only [requestKey,supply,outlet]
  split
  · rename_i e
    simp [e,socketKey,dest_price]
  · rename_i ne
    obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp ne
    simp [hv,socketKey,dest_price]
end MRCN.Branch
