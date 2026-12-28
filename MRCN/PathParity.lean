import MRCN.PairTally

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
noncomputable section
namespace MRCN.Split

/-- A three-term relation in cyclic order. -/
def varied (a b c : Bool) := a ≠ b ∨ b ≠ c

def three (a b c : Bool) := (a == b) && (b == c)

def discord (a b c d : Bool) := (a != b) && (c != d)

/-- Crossing parity for a triangle, using the two Grassmann-Plücker
relations based at the endpoints of the test edge. -/
theorem triangle_bits : ∀ a b c d e f g h i : Bool,
    varied (a == i) (b == g) (c == h) →
    varied (d == i) (e == g) (f == h) →
    (discord a d g h ^^ discord b e h i ^^ discord c f i g) =
      (three a b c ^^ three d e f) := by
  unfold varied
  decide +kernel

/-- Orientation only on distinct triples. The cyclic form of the
three-term relation uses the common pivot p. -/
structure Turns (X : Type) where
  side : X → X → X → Bool
  rev : ∀ a b c, [a,b,c].Nodup → side b a c = !side a b c
  cyc : ∀ a b c, [a,b,c].Nodup → side b c a = side a b c
  gp : ∀ p q a b c, [p,q,a,b,c].Nodup →
    varied (side a b p == side p q c) (side b c p == side p q a)
      (side c a p == side p q b)

namespace Turns
variable {X : Type} (t : Turns X)

def inside (p a b c : X) := three (t.side a b p) (t.side b c p) (t.side c a p)

def extreme (p : X) := ∀ a b c, [p,a,b,c].Nodup → t.inside p a b c = false

def hit (a b c d : X) :=
  discord (t.side c d a) (t.side c d b) (t.side a b c) (t.side a b d)

def cross : Test X := fun e f =>
  [e.1,e.2,f.1,f.2].Nodup ∧ t.hit e.1 e.2 f.1 f.2 = true

theorem hit_comm (a b c d : X) : t.hit a b c d = t.hit c d a b := Bool.and_comm _ _

theorem law : Law t.cross := by
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩
    simp only [cross,t.hit_comm a b c d]
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
      List.nodup_nil,not_or]
    grind
  · rintro ⟨a,b⟩ ⟨c,d⟩ ⟨h,_⟩
    simp [List.nodup_cons] at h
    simp [separate]
    grind
  · rintro ⟨a,b⟩
    refine ⟨t.side a b,?_⟩
    rintro ⟨c,d⟩ ⟨_,h⟩
    exact bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp h).2

theorem reverse (a b c d : X) (h : [a,b,c,d].Nodup) :
    t.hit b a c d = t.hit a b c d := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
    List.nodup_nil,not_or] at h
  unfold hit
  rw [t.rev a b c (by simp; grind),t.rev a b d (by simp; grind)]
  simp [discord,bne_comm]

theorem triangle (p q a b c : X) (h : [p,q,a,b,c].Nodup) :
    (t.hit p q a b ^^ t.hit p q b c ^^ t.hit p q c a) =
    (t.inside p a b c ^^ t.inside q a b c) := by
  have l := t.gp p q a b c h
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
    List.nodup_nil,not_or] at h
  have r := t.gp q p a b c (by simp; grind)
  rw [t.rev p q a (by simp; grind),t.rev p q b (by simp; grind),
    t.rev p q c (by simp; grind)] at r
  apply triangle_bits _ _ _ _ _ _ _ _ _ l
  have flip : ∀ a b c d e f : Bool, varied (a == !d) (b == !e) (c == !f) →
      varied (a == d) (b == e) (c == f) := by unfold varied; decide
  exact flip _ _ _ _ _ _ r

/-- If neither leg from w meets pq, the chord ab has the same
intersection parity with pq as the two incidences in triangle awb. -/
theorem no_legs (p q a w b : X) (h : [p,q,a,w,b].Nodup)
    (ext : t.extreme p) (l : t.hit p q a w = false) (r : t.hit p q b w = false) :
    t.hit p q a b = t.inside q a w b := by
  have eq := t.triangle p q a w b h
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
    List.nodup_nil,not_or] at h
  have swap (x y : X) (d : [x,y,p,q].Nodup) :
      t.hit p q y x = t.hit p q x y := by
    rw [t.hit_comm,t.reverse x y p q d,t.hit_comm x y]
  rw [swap b w (by simp; grind),swap a b (by simp; grind),
    ext a w b (by simp; grind),l,r] at eq
  simpa using eq

/-- Alternating extreme endpoints force one of the four leg crossings.
No choice of which leg crosses, or uniqueness, is assumed. -/
theorem alternating_paths (a b c d z w : X) (h : [a,b,c,d,z,w].Nodup)
    (ea : t.extreme a) (eb : t.extreme b) (ec : t.extreme c) (ed : t.extreme d)
    (alt : t.hit a b c d = true) :
    t.hit a z c w = true ∨ t.hit a z d w = true ∨
    t.hit b z c w = true ∨ t.hit b z d w = true := by
  by_contra! no
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
    List.nodup_nil,not_or] at h
  have az := t.no_legs a z c w d (by simp; grind) ea (by grind) (by grind)
  have bz := t.no_legs b z c w d (by simp; grind) eb (by grind) (by grind)
  have eq := t.triangle c d a z b (by simp; grind)
  rw [ec _ _ _ (by simp; grind),ed _ _ _ (by simp; grind),t.hit_comm c d a z,
    t.hit_comm c d z b,t.hit_comm c d b a,t.reverse b z c d (by simp; grind),
    t.reverse a b c d (by simp; grind),alt,az,bz] at eq
  cases e : t.inside z c w d <;> simp [e] at eq

end Turns
end MRCN.Split
