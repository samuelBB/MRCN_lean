import MRCN.GirthShape
import MRCN.CubicList
import MRCN.SerialThreshold

/-! # The graph of Theorem 1.2 as a list of numbered edges

`girthEdges` lists the graph of a sign table with m rows and n columns. The
sign at witness v and line i is the number σ v i, zero or one. The vertices are
numbered in the order: witnesses, centers with their ports, interior vertices
of the paths, leaves. `list_correct` says that the list is a graph of the class
`HighGirth` and that the threshold decides whether the table is realizable. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Girth
open Finset hiding range
open Split Planar StarOut DenseOut
open Split.Chain.Lists (tabled pair_lt plain_of_simple same_linked pair)
open List (range finRange)
open scoped Classical

/-! ## The class under renaming -/

section
variable {X Y I J : Type} {G : I → Pair X} {H : J → Pair Y} (M : Numbering G H)
include M

theorem same_joined (u v : X) : joined H (M.vertex u) (M.vertex v) ↔ joined G u v := by
  have key (i : I) : (H (M.edge i) = (M.vertex u, M.vertex v) ↔ G i = (u, v)) ∧
      (H (M.edge i) = (M.vertex v, M.vertex u) ↔ G i = (v, u)) := by
    rw [M.ends]
    simp [Prod.ext_iff]
  constructor
  · rintro ⟨j, h⟩
    obtain ⟨i, rfl⟩ := M.edge.surjective j
    rw [(key i).1, (key i).2] at h
    exact ⟨i, h⟩
  · rintro ⟨i, h⟩
    rw [← (key i).1, ← (key i).2] at h
    exact ⟨_, h⟩

theorem same_loop {k : ℕ} {p : ℕ → Y} (c : Loop (joined H) k p) : Loop (joined G) k (M.vertex.symm ∘ p) :=
  ⟨c.1, fun i hi j hj e => c.2.1 i hi j hj (M.vertex.symm.injective e), fun i hi => by
    rw [← same_joined M]; simpa using c.2.2 i hi⟩

theorem same_degTwo [Fintype I] [Fintype J] (d : degTwo G) : degTwo H := by
  intro P ⟨y, py⟩
  obtain ⟨x, px, le⟩ := d (P ∘ M.vertex) ⟨M.vertex.symm y, by simpa using py⟩
  refine ⟨M.vertex x, px, le_trans (le_of_eq ?_) le⟩
  refine (Fintype.sum_equiv M.edge _ _ fun i => ?_).symm
  rw [M.ends]
  simp [Split.inside, touches]

theorem same_class [Fintype X] [Fintype Y] [Fintype I] [Fintype J] {a b g : ℕ} (c : HighGirth a b g G) : HighGirth a b g H :=
  ⟨M.simple c.simple, same_linked M c.connected, same_degTwo M c.degenerate, fun k p l => by
    rw [← Fintype.card_congr M.vertex]; exact c.girth k _ (same_loop M l)⟩

theorem same_straight [Fintype X] [Fintype Y] [Fintype I] [Fintype J] : Kind.straight.best H = Kind.straight.best G := by
  rw [← show Split.opt Split.straight (fun j => (M.vertex (G (M.edge.symm j)).1, M.vertex (G (M.edge.symm j)).2)) = Kind.straight.best G from
    Arrangement.Serial.opt_straight_equiv G M.vertex M.edge.symm]
  show Split.opt Split.straight H = _
  congr 1
  funext j
  have := M.ends (M.edge.symm j)
  rw [M.edge.apply_symm_apply] at this
  rw [this]; rfl
end

/-! ## Numbers -/

variable (m n h W : ℕ)

def midNum (j k : ℕ) : ℕ := m + 3*n + (2*h*j + k)
def leafNum (i o : ℕ) : ℕ := m + 3*n + 2*h*((4*m+3)*n) + (W*i + o)
def total : ℕ := m + 3*n + 2*h*((4*m+3)*n) + W*n

/-- Vertex k of the path with index j from a to b. -/
def spotNum (a b j k : ℕ) : ℕ := if k < 1 then a else if k-1 < 2*h then midNum m n h j (k-1) else b
def pathEdges (a b j : ℕ) : List (ℕ × ℕ) := (range (2*h+1)).map fun k => (spotNum m n h a b j k, spotNum m n h a b j (k+1))

def rowEdges (σ : ℕ → ℕ → ℕ) (i : ℕ) : List (ℕ × ℕ) :=
  ((range 2).flatMap fun s => (range (m+1)).flatMap fun o =>
    pathEdges m n h (m+3*i+1+s) (m+3*i) ((4*m+3)*i + (s*(m+1)+o))) ++
  (pathEdges m n h (m+3*i+1) (m+3*i+2) ((4*m+3)*i + 2*(m+1)) ++
  (range m).flatMap fun v => pathEdges m n h (m+3*i) v ((4*m+3)*i + (2*m+3+2*v)) ++
    pathEdges m n h (m+3*i+1+σ v i) v ((4*m+3)*i + (2*m+3+2*v+1)))

def girthEdges (σ : ℕ → ℕ → ℕ) : List (ℕ × ℕ) :=
  ((range n).flatMap fun i => (range W).map fun o => (m+3*i, leafNum m n h W i o)) ++ (range n).flatMap (rowEdges m n h σ)

section
variable {m n h W}

def kindNum : Kind (Fin m) (m+1) → ℕ
  | .inl (s, o) => s.toNat*(m+1) + o
  | .inr (.inl _) => 2*(m+1)
  | .inr (.inr (v, b)) => 2*m+3+2*v+b.toNat

def nodeNum : Node (Fin n) (Fin m) (m+1) h W → ℕ
  | .inl (.inl v) => v
  | .inl (.inr (i, none)) => m+3*i
  | .inl (.inr (i, some s)) => m+3*i+1+s.toNat
  | .inr (.inl ((i, κ), k)) => midNum m n h ((4*m+3)*i + kindNum κ) k
  | .inr (.inr (i, o)) => leafNum m n h W i o

theorem radix {w i j a b : ℕ} (ha : a < w) (hb : b < w) (e : w*i + a = w*j + b) : i = j ∧ a = b := by
  have q := congrArg (· / w) e
  have r := congrArg (· % w) e
  have pos : 0 < w := by omega
  simp only [Nat.mul_add_div pos, Nat.mul_add_mod, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at q r
  exact ⟨by simpa using q, r⟩

theorem radix_lt {w i a n : ℕ} (ha : a < w) (hi : i < n) : w*i + a < w*n := by
  have := Nat.mul_le_mul_left w (show i+1 ≤ n from hi)
  rw [Nat.mul_add, Nat.mul_one] at this; omega

theorem kindNum_lt (κ : Kind (Fin m) (m+1)) : kindNum κ < 4*m+3 := by
  rcases κ with ⟨s, o⟩ | _ | ⟨v, b⟩
  · have := o.isLt; cases s <;> simp [kindNum] <;> omega
  · simp [kindNum]; omega
  · have := v.isLt; cases b <;> simp [kindNum] <;> omega

theorem kindNum_inj : Function.Injective (kindNum (m := m)) := by
  rintro (⟨s, o⟩ | _ | ⟨v, b⟩) (⟨s', o'⟩ | _ | ⟨v', b'⟩) e
  · have := o.isLt; have := o'.isLt
    cases s <;> cases s' <;> simp [kindNum] at e ⊢ <;> omega
  · have := o.isLt; cases s <;> simp [kindNum] at e <;> omega
  · have := o.isLt; cases s <;> simp [kindNum] at e <;> omega
  · have := o'.isLt; cases s' <;> simp [kindNum] at e <;> omega
  · rfl
  · simp [kindNum] at e; omega
  · have := o'.isLt; cases s' <;> simp [kindNum] at e <;> omega
  · simp [kindNum] at e; omega
  · cases b <;> cases b' <;> simp [kindNum] at e ⊢ <;> omega

theorem nodeNum_lt (x : Node (Fin n) (Fin m) (m+1) h W) : nodeNum x < total m n h W := by
  unfold total
  rcases x with (v | ⟨i, _ | s⟩) | ⟨⟨i, κ⟩, k⟩ | ⟨i, o⟩
  · have := v.isLt; simp only [nodeNum]; omega
  · have := i.isLt; simp only [nodeNum]; omega
  · have := i.isLt; cases s <;> simp [nodeNum] <;> omega
  · have a := radix_lt (kindNum_lt κ) i.isLt
    have b := radix_lt k.isLt a
    simp only [nodeNum, midNum]; omega
  · have a := radix_lt o.isLt i.isLt
    simp only [nodeNum, leafNum]; omega

theorem nodeNum_inj : Function.Injective (nodeNum (m := m) (n := n) (h := h) (W := W)) := by
  have base (b : Base (Fin n) (Fin m)) : nodeNum (h := h) (W := W) (.inl b) < m+3*n := by
    rcases b with v | ⟨i, _ | s⟩
    · have := v.isLt; simp only [nodeNum]; omega
    · have := i.isLt; simp only [nodeNum]; omega
    · have := i.isLt; cases s <;> simp [nodeNum] <;> omega
  have inner (i : Fin n) (κ : Kind (Fin m) (m+1)) (k : Fin (2*h)) : 2*h*((4*m+3)*i + kindNum κ) + k < 2*h*((4*m+3)*n) :=
    radix_lt k.isLt (radix_lt (kindNum_lt κ) i.isLt)
  rintro (b | ⟨⟨i, κ⟩, k⟩ | ⟨i, o⟩) (b' | ⟨⟨i', κ'⟩, k'⟩ | ⟨i', o'⟩) e
  · congr 1
    rcases b with v | ⟨i, _ | s⟩ <;> rcases b' with v' | ⟨i', _ | s'⟩ <;> simp only [nodeNum] at e
    · rw [Fin.ext e]
    · have := v.isLt; omega
    · have := v.isLt; omega
    · have := v'.isLt; omega
    · rw [show i = i' from Fin.ext (by omega)]
    · cases s' <;> simp at e <;> omega
    · have := v'.isLt; omega
    · cases s <;> simp at e <;> omega
    · have : i = i' ∧ s = s' := by cases s <;> cases s' <;> simp [Fin.ext_iff] at e ⊢ <;> omega
      rw [this.1, this.2]
  · have := base b; simp only [nodeNum, midNum] at e this; omega
  · have := base b; simp only [nodeNum, leafNum] at e this; omega
  · have := base b'; simp only [nodeNum, midNum] at e this; omega
  · simp only [nodeNum, midNum] at e
    obtain ⟨p, q⟩ := radix k.isLt k'.isLt (Nat.add_left_cancel e)
    obtain ⟨r, s⟩ := radix (kindNum_lt κ) (kindNum_lt κ') p
    rw [Fin.ext q, Fin.ext r, kindNum_inj s]
  · have := inner i κ k; simp only [nodeNum, midNum, leafNum] at e; omega
  · have := base b'; simp only [nodeNum, leafNum] at e this; omega
  · have := inner i' κ' k'; simp only [nodeNum, midNum, leafNum] at e; omega
  · simp only [nodeNum, leafNum] at e
    obtain ⟨p, q⟩ := radix o.isLt o'.isLt (Nat.add_left_cancel e)
    rw [Fin.ext p, Fin.ext q]

theorem node_card : Fintype.card (Node (Fin n) (Fin m) (m+1) h W) = total m n h W := by
  simp [Node, Base, Path, Kind, total]; ring

/-! ## The order of the list -/

def kinds (m : ℕ) : List (Kind (Fin m) (m+1)) :=
  ([false, true].flatMap fun s => (finRange (m+1)).map fun o => .inl (s, o)) ++
  (.inr (.inl ()) :: (finRange m).flatMap fun v => [.inr (.inr (v, false)), .inr (.inr (v, true))])

def lines (m n h W : ℕ) : List (Line (Fin n) (Fin m) (m+1) h W) :=
  ((finRange n).flatMap fun i => (finRange W).map fun o => .inl (i, o)) ++
  (finRange n).flatMap fun i => (kinds m).flatMap fun κ => (finRange (2*h+1)).map fun k => .inr ((i, κ), k)

theorem kinds_mem (κ : Kind (Fin m) (m+1)) : κ ∈ kinds m := by
  rcases κ with ⟨s, o⟩ | _ | ⟨v, b⟩
  · cases s <;> simp [kinds]
  · simp [kinds]
  · cases b <;> simp [kinds]

theorem lines_mem (e : Line (Fin n) (Fin m) (m+1) h W) : e ∈ lines m n h W := by
  rcases e with ⟨i, o⟩ | ⟨⟨i, κ⟩, k⟩
  · simp [lines]
  · simp [lines, kinds_mem κ]

theorem kinds_length : (kinds m).length = 4*m+3 := by
  simp [kinds, List.length_flatMap]; ring

theorem lines_length : (lines m n h W).length = Fintype.card (Line (Fin n) (Fin m) (m+1) h W) := by
  simp [lines, List.length_flatMap, kinds_length, Line, Path, Kind]; ring

theorem lines_nodup : (lines m n h W).Nodup := by
  have c : (lines m n h W).toFinset = univ := by ext e; simp [lines_mem]
  rw [← Multiset.coe_nodup, ← Multiset.toFinset_card_eq_card_iff_nodup]
  show (lines m n h W).toFinset.card = _
  rw [c, card_univ, ← lines_length]; rfl

theorem range_eq (k : ℕ) : range k = (finRange k).map Fin.val := List.ext_getElem (by simp) (by simp)
theorem range_flat {α : Type} (k : ℕ) (f : ℕ → List α) : (range k).flatMap f = (finRange k).flatMap fun i => f i.val := by
  rw [range_eq, List.flatMap_map]
theorem range_map {α : Type} (k : ℕ) (f : ℕ → α) : (range k).map f = (finRange k).map fun i => f i.val := by
  rw [range_eq, List.map_map]; rfl

variable (S : Fin m → Fin n → Bool) (σ : ℕ → ℕ → ℕ) (hσ : ∀ v i, σ (v : Fin m) (i : Fin n) = (S v i).toNat)
include hσ

omit hσ in
theorem path_list (i : Fin n) (κ : Kind (Fin m) (m+1)) :
    ((finRange (2*h+1)).map fun k => pair nodeNum (graph (W := W) (h := h) S (.inr ((i, κ), k)))) =
      pathEdges m n h (nodeNum (h := h) (W := W) (.inl (start S (i, κ)))) (nodeNum (h := h) (W := W) (.inl (finish (i, κ)))) ((4*m+3)*i + kindNum κ) := by
  have key (k : ℕ) : nodeNum (spot S h W (i, κ) k) = spotNum m n h (nodeNum (h := h) (W := W) (.inl (start S (i, κ))))
      (nodeNum (h := h) (W := W) (.inl (finish (i, κ)))) ((4*m+3)*i + kindNum κ) k := by
    unfold spot spotNum
    by_cases z : k = 0
    · rw [if_pos z, if_pos (by omega)]
    · rw [if_neg z, if_neg (by omega)]
      by_cases l : k-1 < 2*h
      · rw [dif_pos l, if_pos l]; rfl
      · rw [dif_neg l, if_neg l]
  rw [pathEdges, range_map]
  refine List.map_congr_left fun k _ => ?_
  rw [← key, ← key]; rfl

theorem list_eq : (lines m n h W).map (fun e => pair nodeNum (graph S e)) = girthEdges m n h W σ := by
  unfold lines girthEdges
  rw [List.map_append]
  congr 1
  · rw [range_flat, List.map_flatMap]
    refine List.flatMap_congr fun i _ => ?_
    rw [range_map, List.map_map]; rfl
  · rw [range_flat, List.map_flatMap]
    refine List.flatMap_congr fun i _ => ?_
    rw [List.map_flatMap]
    simp only [List.map_map, Function.comp_def, path_list S i]
    unfold kinds rowEdges
    rw [List.flatMap_append]
    congr 1
    · rw [List.flatMap_assoc]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_map, show range 2 = [0, 1] from rfl, range_flat (m+1)]
      rfl
    · rw [List.flatMap_cons]
      congr 1
      rw [range_flat, List.flatMap_assoc]
      refine List.flatMap_congr fun v _ => ?_
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hσ]
      rfl

theorem list_numbering : ∃ l, Nonempty (Numbering (graph (t := m+1) (h := h) (W := W) S) (StarOut.table (total m n h W) (girthEdges m n h W σ) l)) := by
  have L := pair_lt (graph (t := m+1) (h := h) (W := W) S) nodeNum nodeNum_lt (lines m n h W)
  have M := tabled (graph (t := m+1) (h := h) (W := W) S) nodeNum nodeNum_inj nodeNum_lt node_card (lines m n h W) lines_nodup lines_mem L
  have e := list_eq (h := h) (W := W) S σ hσ
  revert L M
  rw [e]
  exact fun L M => ⟨L, ⟨M⟩⟩

omit hσ in
theorem size_le (hW : W = (n*(4*m+3)*(2*h+1)).choose 2 + 1) :
    total m n h W ≤ (m + 4*n + (4*m+3)*n + n*(n*(4*m+3))^2) * (4*h+2)^2 := by
  have c : W ≤ (n*(4*m+3)*(2*h+1))^2 + 1 := by
    rw [hW]
    have := Nat.choose_le_pow (n*(4*m+3)*(2*h+1)) 2
    omega
  have one : 1 ≤ (4*h+2)^2 := Nat.one_le_pow _ _ (by omega)
  have two : 2*h ≤ (4*h+2)^2 := by nlinarith
  have sq : (n*(4*m+3)*(2*h+1))^2 ≤ (n*(4*m+3))^2*(4*h+2)^2 := by
    rw [mul_pow]; gcongr <;> omega
  unfold total
  calc _ ≤ (m+3*n)*(4*h+2)^2 + (4*h+2)^2*((4*m+3)*n) + ((n*(4*m+3))^2*(4*h+2)^2 + (4*h+2)^2)*n := by
        gcongr
        · exact Nat.le_mul_of_pos_right _ one
        · exact c.trans (Nat.add_le_add sq one)
    _ = _ := by ring

omit hσ in
/-- The choice of the path length: h is at least g and the a-th power of a polynomial. -/
theorem girth_bound {a b g : ℕ} (ab : 2*a < b) (hW : W = (n*(4*m+3)*(2*h+1)).choose 2 + 1)
    (hh : g + (m + 4*n + (4*m+3)*n + n*(n*(4*m+3))^2)^a ≤ h) {k : ℕ} (hk : 4*h+2 ≤ k) :
    g ≤ k ∧ total m n h W ^ a ≤ k ^ b := by
  refine ⟨by omega, ?_⟩
  calc total m n h W ^ a ≤ ((m + 4*n + (4*m+3)*n + n*(n*(4*m+3))^2) * (4*h+2)^2)^a := Nat.pow_le_pow_left (size_le hW) a
    _ = (m + 4*n + (4*m+3)*n + n*(n*(4*m+3))^2)^a * (4*h+2)^(2*a) := by rw [mul_pow, ← pow_mul]
    _ ≤ k * k^(2*a) := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hk _)
    _ = k^(2*a+1) := by ring
    _ ≤ k^b := Nat.pow_le_pow_right (by omega) ab

/-- The listed graph lies in the class, and its threshold decides the sign table. -/
theorem list_correct {a b g : ℕ} (ab : 2*a < b) (hh : 1 ≤ h) (pos : 0 < m) (one : n = 0 → m = 1)
    (hW : W = (n*(4*m+3)*(2*h+1)).choose 2 + 1)
    (big : g + (m + 4*n + (4*m+3)*n + n*(n*(4*m+3))^2)^a ≤ h) :
    ∃ p : Plain (total m n h W) (girthEdges m n h W σ),
      HighGirth a b g (StarOut.table _ _ p.1) ∧
      (Realizable S ↔ level n m h W ≤ Kind.straight.best (StarOut.table _ _ p.1)) := by
  obtain ⟨l, ⟨M⟩⟩ := list_numbering (h := h) (W := W) S σ hσ
  have sim := graph_simple (t := m+1) (W := W) S hh
  have p := plain_of_simple l (M.simple sim)
  refine ⟨p, same_class M ⟨sim, graph_connected S ⟨0, pos⟩ (Nat.succ_pos m) fun e => ?_, graph_degenerate S hh, fun k q c => ?_⟩, ?_⟩
  · have z : n = 0 := by
      by_contra ne
      exact e.elim ⟨0, Nat.pos_of_ne_zero ne⟩
    rw [one z]; infer_instance
  · rw [node_card]
    exact girth_bound ab hW big (graph_girth S c)
  · rw [same_straight M]
    have big' : (Fintype.card (Fin n)*(4*Fintype.card (Fin m) + 3)*(2*h+1)).choose 2 < W := by
      simp only [Fintype.card_fin]; omega
    have t := threshold S hh big'
    simp only [Fintype.card_fin] at t
    have o := ETR.opt_iff (graph (t := m+1) (h := h) (W := W) S) (level n m h W : ℝ)
    simp only [Graph.actual_eq] at o
    have card : Copies (Fin m) = m+1 := by simp [Copies]
    unfold Copies at t
    rw [Fintype.card_fin] at t
    rw [t, ← o]
    exact Nat.cast_le
end
end MRCN.Girth
