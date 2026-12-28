import MRCN.GirthPlace
import MRCN.RowDeficit

/-! # The unweighted graph of large girth (Theorem 1.2)

V witnesses, I lines and a complete sign table S. Row i has a center, two
ports, W pendant edges at the center (the candidates), and the noncore paths of
`Kind`, each with 2h+1 edges. `threshold` says that the sign table is realized
by straight lines exactly when the graph has a drawing with at least `level`
crossings, as soon as W exceeds the number of pairs of noncore edges. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Girth
open Finset Graph Arrangement
open scoped Classical

section
variable (I V : Type) (t h W : ℕ)
/-- Witnesses, centers (none) and ports (some s). -/
abbrev Base := V ⊕ I × Option Bool
abbrev Path := I × Kind V t
abbrev Node := Base I V ⊕ (Path I V t × Fin (2*h)) ⊕ (I × Fin W)
abbrev Line := (I × Fin W) ⊕ (Path I V t × Fin (2*h+1))
end

variable {I V : Type} {t h W : ℕ} (S : V → I → Bool)

def start (f : Path I V t) : Base I V := src (.inr (f.1, none)) (fun s => .inr (f.1, some s)) (fun v => S v f.1) f.2
def finish (f : Path I V t) : Base I V := dst (.inr (f.1, none)) (fun s => .inr (f.1, some s)) .inl f.2

/-- Vertex k of a noncore path, for k from 0 to 2h+1. -/
def spot (h W : ℕ) (f : Path I V t) (k : ℕ) : Node I V t h W :=
  if k = 0 then .inl (start S f) else if hk : k-1 < 2*h then .inr (.inl (f, ⟨k-1, hk⟩)) else .inl (finish f)

def graph : Line I V t h W → Node I V t h W × Node I V t h W
  | .inl (i, o) => (.inl (.inr (i, none)), .inr (.inr (i, o)))
  | .inr (f, k) => (spot S h W f k, spot S h W f (k+1))

theorem spot_zero (f : Path I V t) : spot S h W f 0 = .inl (start S f) := rfl
theorem spot_last (f : Path I V t) : spot S h W f (2*h+1) = .inl (finish f) := by simp [spot]
theorem spot_mid (f : Path I V t) (k : Fin (2*h)) : spot S h W f (k+1) = .inr (.inl (f, k)) := by
  simp [spot]

/-! ## Counting -/

variable [Fintype I] [Fintype V]

/-- The most crossings of a candidate with noncore edges. -/
def quota (n m h : ℕ) : ℕ := (m+1) + (n-1)*(3*m+2) + 2*h*(n*(4*m+3))
def level (n m h W : ℕ) : ℕ := n.choose 2 * W^2 + n*W*quota n m h

abbrev Copies (V : Type) [Fintype V] := Fintype.card V + 1

theorem kind_card : Fintype.card (Kind V (Copies V)) = 4*Fintype.card V + 3 := by
  simp [Kind, Copies]; ring

theorem line_card : Fintype.card (Path I V (Copies V) × Fin (2*h+1)) =
    Fintype.card I*(4*Fintype.card V + 3)*(2*h+1) := by
  rw [Fintype.card_prod, Fintype.card_prod, kind_card, Fintype.card_fin]

theorem allow_sum (i : I) : ∑ j, (if i = j then (Fintype.card V : ℝ) + 1 else 3*(Fintype.card V : ℝ) + 2) +
    2*h*(Fintype.card I*(4*Fintype.card V + 3)) = quota (Fintype.card I) (Fintype.card V) h := by
  have pos : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [← add_sum_erase _ _ (mem_univ i), if_pos rfl,
    sum_congr rfl fun j hj => if_neg (ne_of_mem_erase hj).symm, sum_const, card_erase_of_mem (mem_univ i), card_univ, quota]
  push_cast [Nat.cast_sub pos]
  rw [nsmul_eq_mul, Nat.cast_sub pos]
  push_cast; ring

/-- Crossings of the segment e with the noncore edges. -/
def noncore (d : Node I V t h W → Pt) (e : Edge) : ℝ :=
  ∑ f : Path I V t, ∑ k ∈ range (2*h+1), cr e.1 e.2 (d (spot S h W f k)) (d (spot S h W f (k+1)))

def candidate (d : Node I V t h W → Pt) (c : I × Fin W) : Edge := (d (.inl (.inr (c.1, none))), d (.inr (.inr c)))

theorem split (d : Node I V t h W → Pt) : total (draw (graph S) d) =
    total (candidate d) + ∑ c, noncore S d (candidate d c) + total (fun e => draw (graph (W := W) (h := h) S) d (.inr e)) := by
  have e : draw (graph S) d = Sum.elim (candidate d) (fun e => draw (graph (W := W) (h := h) S) d (.inr e)) := by
    funext x; cases x <;> rfl
  rw [e, partition]
  congr 2
  refine sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun f _ => ?_
  exact Fin.sum_univ_eq_sum_range (fun k => cr (candidate d c).1 (candidate d c).2 (d (spot S h W f k)) (d (spot S h W f (k+1)))) (2*h+1)

theorem pair_total : (∑ c : I × Fin W, ∑ c' : I × Fin W, if c.1 = c'.1 then (0:ℝ) else 1) / 2 =
    ((Fintype.card I).choose 2 * W^2 : ℕ) := by
  have row (c : I × Fin W) : ∑ c' : I × Fin W, (if c.1 = c'.1 then (0:ℝ) else 1) = (Fintype.card I - 1)*W := by
    rw [Fintype.sum_prod_type]
    have : ∀ j, (∑ _o : Fin W, if c.1 = j then (0:ℝ) else 1) = W - if c.1 = j then (W:ℝ) else 0 := fun j => by split <;> simp
    simp only [this, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq, mem_univ, if_true]
    ring
  simp only [row, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (Fintype.card I) with z | pos
  · simp [z]
  · have two : (Fintype.card I * (Fintype.card I - 1) : ℕ) = 2*(Fintype.card I).choose 2 := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
    have two' : (Fintype.card I : ℝ) * (Fintype.card I - 1) = 2*((Fintype.card I).choose 2 : ℕ) := by
      rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, ← two]; push_cast [Nat.cast_sub pos]; ring
    push_cast
    linear_combination (W:ℝ)^2/2 * two'

omit [Fintype V] in
theorem candidates_le (d : Node I V t h W → Pt) : total (candidate d) ≤ ((Fintype.card I).choose 2 * W^2 : ℕ) := by
  rw [← pair_total]
  refine div_le_div_of_nonneg_right (sum_le_sum fun c _ => sum_le_sum fun c' _ => ?_) (by norm_num)
  split
  · rename_i e
    have : (candidate d c').1 = (candidate d c).1 := by unfold candidate; rw [e]
    unfold hit; rw [this]; exact (by simp [cr, mark, Cross] : cr _ _ _ _ = 0).le
  · exact mark_le _

theorem edges_le {E : Type} [Fintype E] (e : E → Edge) : total e ≤ ((Fintype.card E).choose 2 : ℕ) := by
  have p := Weighted.pairs_le (fun _ : E => 1) e
  simpa [Weighted.sumScore, total] using p

/-! ## Soundness -/

section
variable (d : Node I V (Copies V) h W → Pt)

/-- The path f is crossed in every edge. -/
def Met (e : Edge) (f : Path I V (Copies V)) : Prop :=
  ∀ k < 2*h+1, Cross e.1 e.2 (d (spot S h W f k)) (d (spot S h W f (k+1)))

def center (i : I) : Pt := d (.inl (.inr (i, none)))
def port (i : I) (s : Bool) : Pt := d (.inl (.inr (i, some s)))
def witness (v : V) : Pt := d (.inl (.inl v))

omit [Fintype I] in
theorem met_opp {e : Edge} {i : I} {κ : Kind V (Copies V)} (m : Met S d e (i, κ)) :
    Opp e.1 e.2 (src (center d i) (port d i) (fun v => S v i) κ) (dst (center d i) (port d i) (witness d) κ) := by
  have o := ends_opp m
  rw [spot_zero, spot_last] at o
  have a : d (.inl (start S (i, κ))) = src (center d i) (port d i) (fun v => S v i) κ := by
    rcases κ with ⟨s, c⟩ | _ | ⟨v, _ | _⟩ <;> rfl
  have b : d (.inl (finish (i, κ))) = dst (center d i) (port d i) (witness d) κ := by
    rcases κ with ⟨s, c⟩ | _ | ⟨v, _ | _⟩ <;> rfl
  rwa [a, b] at o

/-- The candidate c meets the polarity path and one reader per witness of its row. -/
def Decodes (c : I × Fin W) : Prop := Full fun κ => Met S d (candidate d c) (c.1, κ)

theorem candidate_le (c : I × Fin W) : noncore S d (candidate d c) + (if Decodes S d c then 0 else 1) ≤
    quota (Fintype.card I) (Fintype.card V) h := by
  have one (f : Path I V (Copies V)) := path_le (a := (candidate d c).1) (b := (candidate d c).2) (fun k => d (spot S h W f k)) h
  have s := sum_le_sum fun f (_ : f ∈ univ) => one f
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_prod, kind_card, Fintype.sum_prod_type (fun f => mark _)] at s
  have row (j : I) : ∑ κ, mark (Met S d (candidate d c) (j, κ)) + (if c.1 = j then (if Decodes S d c then (0:ℝ) else 1) else 0) ≤
      if c.1 = j then (Fintype.card V : ℝ) + 1 else 3*(Fintype.card V : ℝ) + 2 := by
    by_cases e : c.1 = j
    · subst e
      rw [if_pos rfl, if_pos rfl]
      exact internal (port d c.1) (witness d) (fun v => S v c.1) (fun κ => Met S d (candidate d c) (c.1, κ)) fun κ m => met_opp S d m
    · rw [if_neg e, if_neg e, add_zero]
      exact external (center d j) (port d j) (witness d) (fun v => S v j) (fun κ => Met S d (candidate d c) (j, κ)) fun κ m => met_opp S d m
  have r := sum_le_sum fun j (_ : j ∈ univ) => row j
  rw [sum_add_distrib, sum_ite_eq, if_pos (mem_univ _)] at r
  rw [← allow_sum (h := h) c.1]
  unfold noncore
  unfold Met at r
  rw [nsmul_eq_mul] at s
  push_cast at s
  linarith

/-- Attaining the threshold forces a decoding candidate in every row. -/
theorem sound (big : (Fintype.card I*(4*Fintype.card V + 3)*(2*h+1)).choose 2 < W)
    (s : (level (Fintype.card I) (Fintype.card V) h W : ℝ) ≤ total (draw (graph S) d)) : Realizable S := by
  have dec (i : I) : ∃ o, Decodes S d (i, o) := by
    by_contra none
    push_neg at none
    rw [split] at s
    have a := candidates_le d
    have b := edges_le fun e => draw (graph (W := W) (h := h) S) d (.inr e)
    rw [line_card] at b
    have b' : (((Fintype.card I*(4*Fintype.card V + 3)*(2*h+1)).choose 2 : ℕ) : ℝ) + 1 ≤ W := by exact_mod_cast big
    have c := sum_le_sum fun x (_ : x ∈ univ) => candidate_le S d x
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul] at c
    have lose : (W : ℝ) ≤ ∑ x : I × Fin W, if Decodes S d x then (0:ℝ) else 1 := by
      rw [Fintype.sum_prod_type]
      have r : ∑ o : Fin W, (if Decodes S d (i, o) then (0:ℝ) else 1) = W := by simp [none]
      rw [← r]
      exact single_le_sum (f := fun j => ∑ o : Fin W, if Decodes S d (j, o) then (0:ℝ) else 1)
        (fun j _ => sum_nonneg fun o _ => by split <;> norm_num) (mem_univ i)
    unfold level at s
    push_cast at s a c
    linarith
  choose o ho using dec
  refine ⟨witness d, fun i => oriented (candidate d (i, o i)).1 (candidate d (i, o i)).2 (port d i false), fun i => ?_⟩
  exact reads (port d i) (witness d) (fun v => S v i) (fun κ m => met_opp S d m) (ho i)
end

/-! ## Attainment -/

section
variable {S} (g : Layout S)

/-- Where a path starts and where its later even vertices lie. -/
def near (i : I) : Kind V t → Pt
  | .inl (s, _) => g.r i s
  | .inr (.inl _) => g.r i false
  | .inr (.inr (v, false)) => g.l i (!S v i)
  | .inr (.inr (v, true)) => g.r i (S v i)
/-- Where the odd vertices lie. -/
def away (i : I) : Kind V t → Pt
  | .inl (s, _) => g.l i s
  | .inr (.inl _) => g.l i false
  | .inr (.inr (v, false)) => g.r i (!S v i)
  | .inr (.inr (v, true)) => g.l i (S v i)

def place : Base I V → Pt
  | .inl v => g.q v
  | .inr (i, none) => g.x i
  | .inr (i, some s) => g.r i s

def drawing : Node I V t h W → Pt
  | .inl b => place g b
  | .inr (.inl (f, k)) => if k.val % 2 = 0 then away g f.1 f.2 else near g f.1 f.2
  | .inr (.inr (i, _)) => Weighted.longer (g.x i) (g.y i)

abbrev tip (i : I) : Pt := Weighted.longer (g.x i) (g.y i)

theorem cr_symm (a b c d : Pt) : cr a b c d = cr a b d c := by
  have h : Cross a b c d ↔ Cross a b d c := by
    have e : det d c a = -det c d a := det_swap _ _ _
    have e' : det d c b = -det c d b := det_swap _ _ _
    unfold Cross
    rw [e, e', neg_mul_neg, mul_comm (det a b d)]
  simp [cr, h]

theorem zigzag {a b A N : Pt} (p : ℕ → Pt) (hh : 1 ≤ h) (mid : ∀ k < 2*h, p (k+1) = if k % 2 = 0 then A else N)
    (z : cr a b A N = 1) : ∑ k ∈ range (2*h+1), cr a b (p k) (p (k+1)) =
      cr a b (p 0) A + (2*h - 1) + cr a b N (p (2*h+1)) := by
  obtain ⟨r, rfl⟩ : ∃ r, h = r+1 := ⟨h-1, by omega⟩
  rw [sum_range_succ, show 2*(r+1) = 2*r+1+1 by ring, sum_range_succ']
  have e : ∑ k ∈ range (2*r+1), cr a b (p (k+1)) (p (k+1+1)) = 2*r+1 := by
    rw [sum_congr rfl fun k hk => (?_ : _ = (1:ℝ)), sum_const, card_range, nsmul_eq_mul, mul_one]
    · push_cast; rfl
    · have := mem_range.mp hk
      rw [mid k (by omega), mid (k+1) (by omega)]
      by_cases e : k % 2 = 0
      · rw [if_pos e, if_neg (by omega)]; exact z
      · rw [if_neg e, if_pos (by omega), cr_symm]; exact z
  have first : p (0+1) = A := by rw [mid 0 (by omega), if_pos rfl]
  have last : p (2*r+1+1) = N := by rw [mid (2*r+1) (by omega), if_neg (by omega)]
  rw [e, first, last]
  push_cast; ring

omit [Fintype I] [Fintype V] in
/-- The crossings of a path, by its first edge, the turning edges and the last edge. -/
theorem path_sum (hh : 1 ≤ h) (a b : Pt) (f : Path I V t) (z : cr a b (away g f.1 f.2) (near g f.1 f.2) = 1) :
    ∑ k ∈ range (2*h+1), cr a b (drawing (h := h) (W := W) g (spot S h W f k)) (drawing (h := h) (W := W) g (spot S h W f (k+1))) =
      cr a b (place g (start S f)) (away g f.1 f.2) + (2*h - 1) + cr a b (near g f.1 f.2) (place g (finish f)) := by
  have e := zigzag (a := a) (b := b) (fun k => drawing (h := h) (W := W) g (spot S h W f k)) hh (A := away g f.1 f.2) (N := near g f.1 f.2)
    (fun k hk => by dsimp only; rw [spot_mid S f ⟨k, hk⟩]; rfl) z
  dsimp only at e
  rw [spot_zero, spot_last] at e
  exact e

omit [Fintype I] [Fintype V] in
theorem turns (i j : I) (κ : Kind V t) : Cross (g.x i) (tip g i) (away g j κ) (near g j κ) := by
  have swap {a b c d : Pt} (h : Cross a b c d) : Cross a b d c := by
    have := cr_symm a b c d
    by_contra n
    simp [cr, mark, h, n] at this
  have key (s : Bool) (s' : Bool) (h : i = j → s = s') : Cross (g.x i) (tip g i) (g.l j s) (g.r j s') := by
    by_cases e : i = j
    · subst e; rw [← h rfl]; exact Weighted.grow (g.turn i s)
    · exact Weighted.grow (g.zigs i j e s s')
  rcases κ with ⟨s, c⟩ | _ | ⟨v, _ | _⟩
  · exact key _ _ fun _ => rfl
  · exact key _ _ fun _ => rfl
  · exact swap (key _ _ fun _ => rfl)
  · exact key _ _ fun _ => rfl

theorem from_end (a b c : Pt) : cr a b a c = 0 := by simp [cr, mark, Cross]
theorem yes {a b c d : Pt} (h : Cross a b c d) : cr a b c d = 1 := by simp [cr, mark, h]

omit [Fintype I] [Fintype V] in
/-- A foreign core meets exactly one reader path of each witness in its last edge. -/
theorem one {i j : I} (ne : i ≠ j) (v : V) :
    cr (g.x i) (tip g i) (g.l j (!S v j)) (g.q v) + cr (g.x i) (tip g i) (g.r j (S v j)) (g.q v) = 1 := by
  rw [cr_symm _ _ _ (g.q v), cr_symm _ _ _ (g.q v)]
  have k := g.zigs i j ne (!S v j) (S v j)
  have u := Strip.one_leg g.ht (g.band i) ⟨g.left j _, g.right j _⟩ k (g.insideQ v) (g.nz i v)
  have m (p : Pt) : cr (g.x i) (g.y i) (g.q v) p ≤ cr (g.x i) (tip g i) (g.q v) p := by
    unfold cr mark
    split
    · rw [if_pos (Weighted.grow ‹_›)]
    · exact mark_nn _
  exact le_antisymm (Weighted.leg (Weighted.grow k)) (u ▸ add_le_add (m _) (m _))

omit [Fintype I] in
theorem row_eq (i j : I) (β : Kind V (Copies V) → ℝ)
    (hβ : ∀ κ, β κ = cr (g.x i) (tip g i) (place g (start S (j, κ))) (away g j κ) + (2*h - 1) +
        cr (g.x i) (tip g i) (near g j κ) (place g (finish (j, κ)))) :
    (if i = j then (Fintype.card V : ℝ) + 1 else 3*(Fintype.card V : ℝ) + 2) + 2*h*(4*Fintype.card V + 3) ≤ ∑ κ, β κ := by
  have nn (a b c d) : 0 ≤ cr a b c d := mark_nn _
  have t1 (s c) := turns g i j (.inl (s, c) : Kind V (Copies V))
  have p1 (s c) : β (.inl (s, c)) = 2*h + cr (g.x i) (tip g i) (g.r j s) (g.x j) := by
    rw [hβ]
    have : cr (g.x i) (tip g i) (place g (start S (j, (.inl (s, c) : Kind V (Copies V)))))
      (away g j (.inl (s, c) : Kind V (Copies V))) = 1 := by rw [cr_symm]; exact yes (t1 s c)
    rw [this]; simp only [near, finish, dst, place]; ring
  have p2 : β (.inr (.inl ())) = 2*h + cr (g.x i) (tip g i) (g.r j false) (g.r j true) := by
    rw [hβ]
    have : cr (g.x i) (tip g i) (place g (start S (j, (.inr (.inl ()) : Kind V (Copies V)))))
      (away g j (.inr (.inl ()) : Kind V (Copies V))) = 1 := by rw [cr_symm]; exact yes (turns g i j _)
    rw [this]; simp only [near, finish, dst, place]; ring
  have p3 (v) : β (.inr (.inr (v, true))) = 2*h + cr (g.x i) (tip g i) (g.r j (S v j)) (g.q v) := by
    rw [hβ]
    have : cr (g.x i) (tip g i) (place g (start S (j, (.inr (.inr (v, true)) : Kind V (Copies V)))))
      (away g j (.inr (.inr (v, true)) : Kind V (Copies V))) = 1 := by rw [cr_symm]; exact yes (turns g i j _)
    rw [this]; simp only [near, finish, dst, place]; ring
  have p4 (v) : β (.inr (.inr (v, false))) = cr (g.x i) (tip g i) (g.x j) (g.r j (!S v j)) + (2*h - 1) +
      cr (g.x i) (tip g i) (g.l j (!S v j)) (g.q v) := by rw [hβ]; rfl
  rw [kind_sum]
  simp only [p1, p2, p3, p4]
  have c2 : (Copies V : ℝ) = Fintype.card V + 1 := by simp [Copies]
  by_cases e : i = j
  · subst e
    have own (v) : cr (g.x i) (tip g i) (g.r i (S v i)) (g.q v) = 1 := by rw [cr_symm]; exact yes (Weighted.grow (g.own i v))
    have back (v) : cr (g.x i) (tip g i) (g.l i (!S v i)) (g.q v) = 1 := by rw [cr_symm]; exact yes (Weighted.grow (g.back i v))
    have pol : cr (g.x i) (tip g i) (g.r i false) (g.r i true) = 1 :=
      yes (Weighted.polar (g.band i) (g.right i _) (g.right i _) (g.pol i))
    simp only [own, back, pol, from_end, cr_adj, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  · have br (s) : cr (g.x i) (tip g i) (g.x j) (g.r j s) = 1 := yes (Weighted.grow (g.bridges i j e s))
    have br' (s) : cr (g.x i) (tip g i) (g.r j s) (g.x j) = 1 := by rw [cr_symm]; exact br s
    have r (v) : (1 + (2*(h:ℝ) - 1) + cr (g.x i) (tip g i) (g.l j (!S v j)) (g.q v)) +
        (2*h + cr (g.x i) (tip g i) (g.r j (S v j)) (g.q v)) = 4*h + 1 := by linarith [one g e v]
    simp only [br, br', r, if_neg e, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith [nn (g.x i) (tip g i) (g.r j false) (g.r j true)]

theorem attained (hh : 1 ≤ h) : (level (Fintype.card I) (Fintype.card V) h W : ℝ) ≤
    total (draw (graph (t := Copies V) S) (drawing (h := h) (W := W) g)) := by
  rw [split]
  have a : total (candidate (drawing (t := Copies V) (h := h) (W := W) g)) = ((Fintype.card I).choose 2 * W^2 : ℕ) := by
    rw [← pair_total]
    unfold total
    congr 1
    refine sum_congr rfl fun c _ => sum_congr rfl fun c' _ => ?_
    split
    · rename_i e
      show cr (g.x c.1) (tip g c.1) (g.x c'.1) (tip g c'.1) = 0
      rw [e]; exact from_end _ _ _
    · rename_i e
      exact yes (Weighted.grow (Weighted.swap (Weighted.grow (Weighted.swap (g.cores _ _ e)))))
  have b (c : I × Fin W) : (quota (Fintype.card I) (Fintype.card V) h : ℝ) ≤
      noncore S (drawing (t := Copies V) (h := h) (W := W) g) (candidate (drawing (t := Copies V) (h := h) (W := W) g) c) := by
    rw [← allow_sum (h := h) c.1]
    unfold noncore
    rw [Fintype.sum_prod_type]
    have r := sum_le_sum fun j (_ : j ∈ univ) => row_eq (h := h) g c.1 j _ fun κ => rfl
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at r
    refine le_trans (le_of_eq (by ring)) (r.trans (le_of_eq ?_))
    refine sum_congr rfl fun j _ => sum_congr rfl fun κ _ => ?_
    exact (path_sum (W := W) g hh _ _ (j, κ) (yes (turns g c.1 j κ))).symm
  have s := sum_le_sum fun c (_ : c ∈ univ) => b c
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul] at s
  have nn : 0 ≤ total (fun e => draw (graph (t := Copies V) (W := W) (h := h) S) (drawing (h := h) (W := W) g) (.inr e)) :=
    div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mark_nn _) (by norm_num)
  rw [a]
  unfold level
  push_cast at s ⊢
  linarith
end

/-- The complete sign table S is realized by straight lines exactly when the
graph has a drawing in general position with `level` crossings. -/
theorem threshold (hh : 1 ≤ h) (big : (Fintype.card I*(4*Fintype.card V + 3)*(2*h+1)).choose 2 < W) :
    Realizable S ↔ ∃ d : Node I V (Copies V) h W → Pt, gp d ∧
      (level (Fintype.card I) (Fintype.card V) h W : ℝ) ≤ total (draw (graph S) d) := by
  constructor
  · intro r
    obtain ⟨g⟩ := arrange S r
    obtain ⟨d, gd, more⟩ := general (graph S) (drawing (t := Copies V) (h := h) (W := W) g)
    exact ⟨d, gd, (attained g hh).trans more⟩
  · rintro ⟨d, -, s⟩
    exact sound S d big s
end MRCN.Girth
