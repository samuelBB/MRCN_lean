import MRCN.Program
set_option autoImplicit false
noncomputable section
namespace MRCN.Record
open Cells

/-- Discrete interface. Rows and witnesses are labels, not coordinates.
The sign is true on the positive side, after undoing row reversals. -/
structure Sheet (I V : Type) where
  has : I → V → Bool → Prop
  owner : I → Option ℕ

def Ready (gone : ℕ → Bool) : Option ℕ → Prop
  | none => True
  | some v => gone v = false

def Strict (b : Bool) (x : ℝ) := if b then 0 < x else x < 0

variable {I V : Type} {S : Sheet I V} {H : ℝ} {gone : ℕ → Bool} {o : Option ℕ}

structure Decoded (S : Sheet I V) (H : ℝ) (gone : ℕ → Bool) where
  L : I → Form
  z : V → Pt
  backed : ∀ i, Ready gone (S.owner i) → Backed H (L i)
  signs : ∀ i, Ready gone (S.owner i) → ∀ v b, S.has i v b → Strict b ((L i).val (z v))

structure Tile (S : Sheet I V) (o : Option ℕ) where
  f : Bool → I
  u : Bool → I
  q : Option Bool → Option Bool → V
  ofst : ∀ k, S.owner (f k) = o
  osnd : ∀ k, S.owner (u k) = o
  first : ∀ i j k, S.has (f k) (q i j) (decide (i = some k))
  second : ∀ i j k, S.has (u k) (q i j) (decide (j = some k))

def Nine (B : Tile S o) (i : I) (b : Bool) := ∀ x y, S.has i (B.q x y) b
def InTile (B : Tile S o) (v : V) := ∀ k, S.has (B.f k) v false ∧ S.has (B.u k) v false
def Straddles (B : Tile S o) (l : I) := ∃ a b, InTile B a ∧ InTile B b ∧
  S.has l a false ∧ S.has l b true

variable (D : Decoded S H gone) (B : Tile S o) (r : Ready gone o)
def load (D : Decoded S H gone) (B : Tile S o) (r : Ready gone o) : Block where
  f := fun k => D.L (B.f k)
  u := fun k => D.L (B.u k)
  q := fun i j => D.z (B.q i j)
  first := fun i j k => by
    simpa only [Strict,decide_eq_true_eq] using
      D.signs _ (by rw [B.ofst];exact r) _ _ (B.first i j k)
  second := fun i j k => by
    simpa only [Strict,decide_eq_true_eq] using
      D.signs _ (by rw [B.osnd];exact r) _ _ (B.second i j k)

theorem supports : Supported H (load D B r) := by
  rintro (i|i)
  · exact D.backed (B.f i) (by rw [B.ofst];exact r)
  · exact D.backed (B.u i) (by rw [B.osnd];exact r)

theorem load_inside {v : V} (e : InTile B v) : OpenCell (load D B r) (D.z v) :=
  ⟨fun i => D.signs (B.f i) (by rw [B.ofst];exact r) v false (e i).1,
   fun i => D.signs (B.u i) (by rw [B.osnd];exact r) v false (e i).2⟩

theorem axis_test {l : I} (ready : Ready gone (S.owner l)) (e : Straddles B l) :
    Pierced (load D B r) (D.L l) := by
  obtain ⟨a,b,ha,hb,na,pb⟩ := e
  exact ⟨_,_,load_inside D B r ha,load_inside D B r hb,
    D.signs _ ready _ _ na,D.signs _ ready _ _ pb⟩

theorem below {i : I} (ri : Ready gone (S.owner i)) (e : Nine B i false) :
    OnNine (load D B r) (D.L i) := fun x y => D.signs _ ri _ _ (e x y)
theorem above {i : I} (ri : Ready gone (S.owner i)) (e : Nine B i true) :
    Above (load D B r) (D.L i) := fun x y => D.signs _ ri _ _ (e x y)

def ColumnTest (B : Tile S o) (f g u v : I) :=
  ∃ b : Bool, Nine B f b ∧ Nine B g b ∧ Nine B u b ∧ Nine B v (!b)

theorem load_column {f g u v : I} (rf : Ready gone (S.owner f)) (rg : Ready gone (S.owner g))
    (ru : Ready gone (S.owner u)) (rv : Ready gone (S.owner v))
    (e : ColumnTest B f g u v) :
    Port (load D B r) (D.L f) (D.L g) (D.L u) (D.L v) := by
  obtain ⟨b,hf,hg,hu,hv⟩ := e
  cases b
  · refine ⟨1,fun i j => ?_⟩
    simp only [one_mul]
    exact ⟨below D B r rf hf i j,below D B r rg hg i j,below D B r ru hu i j,
      above D B r rv hv i j⟩
  · refine ⟨-1,fun i j => ?_⟩
    simp only [neg_one_mul,neg_lt_zero,neg_pos]
    exact ⟨above D B r rf hf i j,above D B r rg hg i j,above D B r ru hu i j,
      below D B r rv hv i j⟩
end MRCN.Record
