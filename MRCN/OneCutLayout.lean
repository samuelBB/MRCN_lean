import MRCN.BlockTotal
import MRCN.DegreeMass
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace MRCN.Split.OneCut
open Finset Fold Block
open scoped Classical

/-! # Four blocks from one cut
Block 0 holds the hubs, blocks 1 and 3 the two sides of a cut, and block 2 the
vertices all of whose neighbors are hubs. A spoke from a hub to block 2 crosses
every cut edge. The other independent pairs that matter cross with probability
one half, up to a loss for the uncut edges. -/

abbrev Tint := Fin 4

/-- The edge types: a spoke, a spoke to block 2, another spoke, an edge without
hubs, a cut edge and an uncut edge. -/
def spoke (a b : Tint) : ℤ := if (a = 0 ∧ b ≠ 0) ∨ (a ≠ 0 ∧ b = 0) then 1 else 0
def outer (a b : Tint) : ℤ := if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then 1 else 0
def inner (a b : Tint) : ℤ := spoke a b - outer a b
def light (a b : Tint) : ℤ := if a ≠ 0 ∧ b ≠ 0 then 1 else 0
def across (a b : Tint) : ℤ := if a ≠ b then light a b else 0
def flat (a b : Tint) : ℤ := if a = b then light a b else 0
def tilt (a b : Tint) : ℤ := if a = 1 then flat a b else -flat a b

/-- Block 2 has no edge that avoids the hubs. -/
def legal (a b : Tint) : Prop := a ≠ 0 → b ≠ 0 → a ≠ 2 ∧ b ≠ 2

instance (a b : Tint) : Decidable (legal a b) := by unfold legal; infer_instance

/-- The part of the bound that applies to independent pairs only. -/
def gain (a b d e : Tint) : ℤ :=
  3*(spoke a b*spoke d e + light a b*light d e + inner a b*across d e + across a b*inner d e)
def loss (a b d e : Tint) : ℤ :=
  light a b*light d e*(flat a b + flat d e - tilt a b*tilt d e)
def sure (a b d e : Tint) : ℤ := outer a b*across d e + across a b*outer d e

theorem table : ∀ a b d e : Tint, legal a b → legal d e →
    0 ≤ loss a b d e ∧ 0 ≤ sure a b d e ∧
    ((sure a b d e = 0 ∧ gain a b d e ≤ loss a b d e) ∨
     (sure a b d e = 0 ∧ gain a b d e - loss a b d e ≤ 3 ∧ a ≠ b ∧ d ≠ e ∧
       (b = d ∨ b = e ∨ a = d ∨ a = e)) ∨
     (sure a b d e = 0 ∧ gain a b d e - loss a b d e ≤ 2 ∧
       ((a = b ∧ (a = d ∨ a = e)) ∨ (d = e ∧ (d = a ∨ d = b)))) ∨
     (sure a b d e = 1 ∧ gain a b d e = 0 ∧ loss a b d e = 0 ∧
       (((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) ∧ ((d = 1 ∧ e = 3) ∨ (d = 3 ∧ e = 1)) ∨
        ((d = 0 ∧ e = 2) ∨ (d = 2 ∧ e = 0)) ∧ ((a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1))))) := by
  decide +kernel

theorem loss_eq : ∀ a b d e : Tint, loss a b d e =
    flat a b*light d e + light a b*flat d e - tilt a b*tilt d e := by
  decide +kernel

variable {X I : Type} [Fintype X] (c : X → Tint)

/-- Four points in four increasing blocks alternate, so the two diagonals cross. -/
theorem always {x y z w : X} (a : c x < c y) (b : c y < c z) (d : c z < c w) :
    avg c x z y w = 1 := by
  have one (σ : Equiv.Perm X) :
      cr (draw c σ x) (draw c σ z) (draw c σ y) (draw c σ w) = 1 := by
    have p := earlier c σ a
    have q := earlier c σ b
    have r := earlier c σ d
    have h := parabolic (slot c σ)
    have xyz := h x y z p q
    have xzw := h x z w (p.trans q) r
    have xyw := h x y w p (q.trans r)
    have yzw := h y z w q r
    refine if_pos ⟨?_,?_⟩
    · have e : det (draw c σ x) (draw c σ z) (draw c σ y) =
          -det (draw c σ x) (draw c σ y) (draw c σ z) := by
        unfold det join Form.val; dsimp; ring
      rw [e]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos xyz) xzw
    · have e : det (draw c σ y) (draw c σ w) (draw c σ x) =
          det (draw c σ x) (draw c σ y) (draw c σ w) := (det_rotate _ _ _).symm
      have f : det (draw c σ y) (draw c σ w) (draw c σ z) =
          -det (draw c σ y) (draw c σ z) (draw c σ w) := by
        unfold det join Form.val; dsimp; ring
      rw [e,f]
      exact mul_neg_of_pos_of_neg xyw (neg_neg_of_pos yzw)
  unfold avg mass
  simp only [one,sum_const,card_univ,nsmul_eq_mul,mul_one]
  exact div_self (by exact_mod_cast Fintype.card_ne_zero)

theorem avg_flip (x y z w : X) : avg c x y z w = avg c y x z w := by unfold avg; rw [Block.flip]
theorem avg_rev (x y z w : X) : avg c x y z w = avg c x y w z := by unfold avg; rw [Block.rev]
theorem avg_sym (x y z w : X) : avg c x y z w = avg c z w x y := by unfold avg; rw [Block.sym]

/-- A spoke to block 2 crosses every cut edge. -/
theorem crossed {x y z w : X} (a : (c x = 0 ∧ c y = 2) ∨ (c x = 2 ∧ c y = 0))
    (b : (c z = 1 ∧ c w = 3) ∨ (c z = 3 ∧ c w = 1)) : avg c x y z w = 1 := by
  have key {x y z w : X} (a : c x = 0) (b : c y = 2) (d : c z = 1) (e : c w = 3) :
      avg c x y z w = 1 :=
    always c (by rw [a,d]; decide) (by rw [b,d]; decide) (by rw [b,e]; decide)
  rcases a with a|a <;> rcases b with b|b
  · exact key a.1 a.2 b.1 b.2
  · rw [avg_rev]; exact key a.1 a.2 b.2 b.1
  · rw [avg_flip]; exact key a.2 a.1 b.1 b.2
  · rw [avg_flip,avg_rev]; exact key a.2 a.1 b.2 b.1

theorem charge (x y z w : X) (a : x ≠ y) (b : z ≠ w)
    (l : legal (c x) (c y)) (r : legal (c z) (c w)) :
    (gain (c x) (c y) (c z) (c w):ℝ) * mark (separate (x,y) (z,w)) +
      6*(sure (c x) (c y) (c z) (c w):ℝ) ≤
      6*avg c x y z w + (loss (c x) (c y) (c z) (c w):ℝ) := by
  obtain ⟨p,_,t⟩ := table _ _ _ _ l r
  have p' : (0:ℝ) ≤ loss (c x) (c y) (c z) (c w) := by exact_mod_cast p
  have q := avg_nn c x y z w
  rcases t with ⟨s,t⟩|⟨s,t,u⟩|⟨s,t,u⟩|⟨s,t,u,v⟩
  · have t' : (gain (c x) (c y) (c z) (c w):ℝ) ≤ loss (c x) (c y) (c z) (c w) := by exact_mod_cast t
    rw [s]
    by_cases e : separate (x,y) (z,w)
    · rw [show mark (separate (x,y) (z,w)) = 1 from if_pos e]; push_cast; linarith
    · rw [show mark (separate (x,y) (z,w)) = 0 from if_neg e]; push_cast; linarith
  · have t' : (gain (c x) (c y) (c z) (c w):ℝ) - loss (c x) (c y) (c z) (c w) ≤ 3 := by exact_mod_cast t
    rw [s]
    by_cases e : separate (x,y) (z,w)
    · have h : Quad x y z w := ⟨a,b,e.1,e.2.1,e.2.2.1,e.2.2.2⟩
      have k := split_share c h u.1 u.2.1 u.2.2
      rw [show mark (separate (x,y) (z,w)) = 1 from if_pos e]; push_cast; linarith
    · rw [show mark (separate (x,y) (z,w)) = 0 from if_neg e]; push_cast; linarith
  · have t' : (gain (c x) (c y) (c z) (c w):ℝ) - loss (c x) (c y) (c z) (c w) ≤ 2 := by exact_mod_cast t
    rw [s]
    by_cases e : separate (x,y) (z,w)
    · have h : Quad x y z w := ⟨a,b,e.1,e.2.1,e.2.2.1,e.2.2.2⟩
      have k : 1/3 ≤ avg c x y z w := by
        rcases u with ⟨v,k⟩|⟨v,k⟩
        · exact shared c h v k
        · rw [avg_sym]; exact shared c h.swap v k
      rw [show mark (separate (x,y) (z,w)) = 1 from if_pos e]; push_cast; linarith
    · rw [show mark (separate (x,y) (z,w)) = 0 from if_neg e]; push_cast; linarith
  · have k : avg c x y z w = 1 := by
      rcases v with v|v
      · exact crossed c v.1 v.2
      · rw [avg_sym]; exact crossed c v.1 v.2
    rw [s,t,u,k]; push_cast; linarith

variable [Fintype I] (G : I → Pair X)

/-- The real value of an edge type on an edge of the graph. -/
def on (f : Tint → Tint → ℤ) (i : I) : ℝ := f (c (G i).1) (c (G i).2)
def amount (f : Tint → Tint → ℤ) : ℝ := ∑ i, on c G f i
/-- Independent ordered pairs, counted with two edge types. -/
def apart (f h : Tint → Tint → ℤ) : ℝ :=
  ∑ i, ∑ j, on c G f i * on c G h j * mark (separate (G i) (G j))

omit [Fintype X] in
theorem apart_comm (f h : Tint → Tint → ℤ) : apart c G f h = apart c G h f := by
  unfold apart
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [separate_comm]; ring

/-- The expected number of crossings of the four block order. -/
theorem layout (g : Graph.Simple G) (ok : ∀ i, legal (c (G i).1) (c (G i).2)) :
    apart c G spoke spoke/4 + apart c G light light/4 + apart c G inner across/2 +
      amount c G outer*amount c G across - amount c G light*amount c G flat/6 ≤ mean c G := by
  have e := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ =>
    charge c (G i).1 (G i).2 (G j).1 (G j).2 (g.1 i) (g.1 j) (ok i) (ok j)
  simp only [sum_add_distrib,← mul_sum] at e
  rw [mean_eq] at e
  have g1 : (∑ i, ∑ j, (gain (c (G i).1) (c (G i).2) (c (G j).1) (c (G j).2):ℝ) *
      mark (separate (G i) (G j))) =
      3*(apart c G spoke spoke + apart c G light light + 2*apart c G inner across) := by
    have h : 2*apart c G inner across = apart c G inner across + apart c G across inner := by
      rw [apart_comm c G across inner]; ring
    rw [h]
    simp only [apart,← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [gain,on]; push_cast; ring
  have g2 : (∑ i, ∑ j, (sure (c (G i).1) (c (G i).2) (c (G j).1) (c (G j).2):ℝ)) =
      2*(amount c G outer*amount c G across) := by
    have h : (∑ i, ∑ j, (sure (c (G i).1) (c (G i).2) (c (G j).1) (c (G j).2):ℝ)) =
        (∑ i, ∑ j, on c G outer i*on c G across j) + ∑ i, ∑ j, on c G across i*on c G outer j := by
      simp only [← sum_add_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      simp only [sure,on]; push_cast; ring
    rw [h]
    simp only [amount,← mul_sum,← sum_mul]; ring
  have g3 : (∑ i, ∑ j, (loss (c (G i).1) (c (G i).2) (c (G j).1) (c (G j).2):ℝ)) =
      2*(amount c G light*amount c G flat) - (amount c G tilt)^2 := by
    have term (i j : I) : (loss (c (G i).1) (c (G i).2) (c (G j).1) (c (G j).2):ℝ) =
        on c G flat i*on c G light j + on c G light i*on c G flat j - on c G tilt i*on c G tilt j := by
      rw [loss_eq]; simp only [on]; push_cast; ring
    simp only [term,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul]
    simp only [amount]; ring
  simp only [Prod.mk.eta] at e
  rw [g1,g2,g3] at e
  nlinarith [sq_nonneg (amount c G tilt)]

end MRCN.Split.OneCut
