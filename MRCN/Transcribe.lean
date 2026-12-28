import MRCN.Atlas
set_option autoImplicit false
noncomputable section
namespace MRCN.Slots
open Record Source Cells Bypass Finset
open scoped Classical
variable {h : ℕ} (A : Atlas h)

def Fits (a : Face h) (i : Line h) := ∀ x y, q a x y ∈ mask i
def Can (a t : Face h) := ∀ r k, Fits a (edge t r k)
theorem global (a : Fin 8) (t : Face h) : Can (.inl a) t := by
  intro r k x y
  cases t <;> simp [edge,q,mask,commons]
theorem local_ok (j : Id h) (a t : Fin 4) : Can (.inr (j,a)) (.inr (j,t)) := by
  intro r k x y
  simp [edge,q,mask,group]
theorem fitting (a : Face h) (k : Fin 5) : Fits a (test k) := by
  intro x y
  cases a <;> simp [test,q,mask,everyone]
theorem anchor0 (j : Id h) : Fits (.inl 0) (cmp j) :=
  fun x y => read_iff.mpr (.inl ⟨(x,y),rfl⟩)
theorem anchor1 (j : Id h) : Fits (.inl 1) (cmp j) :=
  fun x y => read_iff.mpr (.inr (.inl ⟨(x,y),rfl⟩))
theorem head (j : Id h) : Fits (.inr (j,0)) (cmp j) :=
  fun x y => read_iff.mpr (.inr (.inr (.inl ⟨(x,y),rfl⟩)))
theorem prior {i j : Id h} (a : Arc h i.val j.val) : Fits (.inr (i,3)) (cmp j) :=
  fun x y => read_iff.mpr (.inr (.inr (.inr ⟨i,a,(x,y),rfl⟩)))

def tile (a : Face h) : Tile (rawSheet (data A)) (who a) where
  f := edge a false
  u := edge a true
  q := q a
  ofst := by cases a <;> intro <;> rfl
  osnd := by cases a <;> intro <;> rfl
  first := by
    intro i j k
    apply write A
    · cases a <;> simp [edge,q,mask,group,commons]
    · simpa [rail,Strict] using (A.B a).first i j k
  second := by
    intro i j k
    apply write A
    · cases a <;> simp [edge,q,mask,group,commons]
    · simpa [rail,Strict] using (A.B a).second i j k

theorem pins (a : Pin h) : Straddles (tile A (base a)) (test 0) := by
  obtain ⟨x,y,u,v⟩ := (A.pierces a).choose_spec.choose_spec
  have ins (b : Bool) : InTile (tile A (base a)) (pin a b) := by
    have e : OpenCell (A.B (base a)) (sample A a b) := by cases b; exact x;exact y
    intro k
    constructor
    · apply write A
      · rcases a with (_|_)|i <;> simp [tile,base,edge,pin,mask,commons,group]
      · simpa [tile,Strict,rail] using e.1 k
    · apply write A
      · rcases a with (_|_)|i <;> simp [tile,base,edge,pin,mask,commons,group]
      · simpa [tile,Strict,rail] using e.2 k
  refine ⟨_,_,ins false,ins true,write A ?_ ?_,write A ?_ ?_⟩
  · cases a <;> simp [mask,test,pin,everyone]
  · rw [pin_eval];exact u
  · cases a <;> simp [mask,test,pin,everyone]
  · rw [pin_eval];exact v

variable {a b c d t : Face h} {i : Line h}
theorem neg (ok : Fits a i) (s : OnNine (A.B a) (form A i)) : Nine (tile A a) i false := by
  intro x y
  apply write A (ok x y)
  rw [q_eval]; exact s x y
theorem pos (ok : Fits a i) (s : Above (A.B a) (form A i)) : Nine (tile A a) i true := by
  intro x y
  apply write A (ok x y)
  rw [q_eval]; exact s x y

theorem col {f g u v : Line h} (hf : Fits a f) (hg : Fits a g) (hu : Fits a u) (hv : Fits a v)
    (p : Port (A.B a) (form A f) (form A g) (form A u) (form A v)) :
    ColumnTest (tile A a) f g u v := by
  obtain ⟨s,p⟩ := p
  have ne := nonzero_end (p none none).1
  rcases ne.lt_or_gt with hs|hs
  · have up {r : ℝ} (e : s*r < 0) := (diffSide e).resolve_left (fun k => hs.not_gt k.1)
    refine ⟨true,pos A hf (fun x y => (up (p x y).1).2),
      pos A hg (fun x y => (up (p x y).2.1).2),pos A hu (fun x y => (up (p x y).2.2.1).2),
      neg A hv (fun x y => ?_)⟩
    exact ((mul_pos_iff.mp (p x y).2.2.2).resolve_left (fun k => hs.not_gt k.1)).2
  · have down {r : ℝ} (e : s*r < 0) := (diffSide e).resolve_right (fun k => hs.not_gt k.1)
    refine ⟨false,neg A hf (fun x y => (down (p x y).1).2),
      neg A hg (fun x y => (down (p x y).2.1).2),neg A hu (fun x y => (down (p x y).2.2.1).2),
      pos A hv (fun x y => ?_)⟩
    exact ((mul_pos_iff.mp (p x y).2.2.2).resolve_right (fun k => hs.not_gt k.1)).2

theorem coupled (r s : Bool) (u : Can a t) (v : Can b t)
    (e : Coupled (A.B a) (A.B b) (rail (A.B t) r false) (rail (A.B t) r true)
      (rail (A.B t) s false) (rail (A.B t) s true)) :
    PairTest (tile A a) (tile A b) (edge t r false) (edge t r true) (edge t s false) (edge t s true) := by
  simp only [← edge_eval] at e
  rcases e with ⟨x,y⟩|⟨x,y⟩
  · exact .inl ⟨col A (u _ _) (u _ _) (u _ _) (u _ _) x,col A (v _ _) (v _ _) (v _ _) (v _ _) y⟩
  · exact .inr ⟨col A (v _ _) (v _ _) (v _ _) (v _ _) x,col A (u _ _) (u _ _) (u _ _) (u _ _) y⟩

theorem wired (u : Can a t) (v : Can b t) (w : Can c t) (z : Can d t)
    (e : Built (A.B t) (A.B a) (A.B b) (A.B c) (A.B d)) :
    Wire (tile A t) (tile A a) (tile A b) (tile A c) (tile A d) :=
  ⟨coupled A false true u v e.1,coupled A true false w z e.2⟩
end MRCN.Slots
