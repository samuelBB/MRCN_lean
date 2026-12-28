import MRCN.WeightedBounded

/-! # A binary forest for bounded incidence
Each base point and each child triple feeds at most one consumer.
A consumer is a fork or one of four positions of a crossing test.
A bare base can go directly to a test, repeating one point in three
slots. Unused children are allowed. Levels decrease towards the tests.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace MRCN.Branch
open Incidence Incidence.Bounded Record Finset
open scoped Classical
variable {I V N : Type} {R : I → Finset V} {pos : I → V → Bool}

abbrev Input (I V N : Type) := Base I V ⊕ N × Bool
abbrev Point (I V N : Type) := Base I V ⊕ N × Option Bool × Fin 3
abbrev Index (R : I → Finset V) (N : Type) := (N × Fin 3) ⊕ (Test R × Six)
abbrev Slot := Fin 4 × Fin 3

def corner (p : Input I V N) (j : Fin 3) : Point I V N :=
  p.elim Sum.inl fun (n,b) => .inr (n,some b,j)

def origin (base : N → Base I V) : Input I V N → Base I V :=
  Sum.elim id fun p => base p.1

structure Forest (R : I → Finset V) (pos : I → V → Bool) (N : Type) where
  plug : (N ⊕ Use R) → Input I V N
  once : Function.Injective plug
  base : N → Base I V
  level : N → ℕ
  down : ∀ n m b, plug (.inl n) = .inr (m,b) → level n < level m
  same : ∀ n, origin base (plug (.inl n)) = base n
  route : ∀ u, origin base (plug (.inr u)) = pt R pos u

namespace Forest
variable (F : Forest R pos N)

def label : Index R N → Slot → Point I V N
  | .inl (n,_), (k,j) =>
    ![corner (F.plug (.inl n)) j, .inr (n,some false,j),
      .inr (n,some true,j), .inr (n,none,j)] k
  | .inr (t,_), (k,j) => corner (F.plug (.inr (t,k))) j

def bit : Index R N → Slot → Bool
  | .inl (_,r), (k,j) => ![false,decide (r ≠ j),decide (r ≠ j),decide (r = j)] k
  | .inr (_,s), (k,_) => s.val k

def rows (i : Index R N) : MRCN.Row (Point I V N) where
  k := 0
  A := fun _ => 0
  B := fun _ => 0
  R := univ.image (F.label i)
  pos := fun v => decide (∃ a, F.label i a = v ∧ bit i a = true)

theorem row_bound (i : Index R N) : (F.rows i).R.card ≤ 12 :=
  card_image_le.trans (by simp [Slot])

def Fits (z : Point I V N → Pt) (L : Index R N → Form) (i : Index R N) : Prop :=
  Source.Genuine (L i) ∧ ∀ a, Strict (bit i a) ((L i).val (z (F.label i a)))

/-- Repeated slots agree because a strict realization exists. -/
theorem signs {z L} (fit : ∀ i, F.Fits z L i) (i : Index R N) (a : Slot) :
    (F.rows i).pos (F.label i a) = bit i a := by
  simp only [rows]
  cases e : bit i a
  · apply decide_eq_false
    rintro ⟨b,eq,p⟩
    have x := (fit i).2 a
    have y := (fit i).2 b
    rw [e] at x
    rw [eq,p] at y
    exact (lt_asymm (show _ < (0:ℝ) from x) y)
  · exact decide_eq_true ⟨a,rfl,e⟩

theorem feasible [Fintype I] [Fintype V] [Fintype N] {z L} (fit : ∀ i, F.Fits z L i) :
    Weighted.Feasible F.rows := by
  refine ⟨z,L,fun i => ⟨(fit i).1,?_⟩⟩
  intro v hv
  obtain ⟨a,_,rfl⟩ := mem_image.mp hv
  rw [F.signs fit]
  exact (fit i).2 a

private def producer : Point I V N → Finset (Index R N)
  | .inl _ => ∅
  | .inr (n,_,_) => univ.image fun j => .inl (n,j)

private def consumers : N ⊕ Use R → Finset (Index R N)
  | .inl n => univ.image fun j => .inl (n,j)
  | .inr (t,_) => univ.image fun s => .inr (t,s)

private theorem unique_input {p q : Input I V N} {a b : Fin 3}
    (e : corner p a = corner q b) : p = q := by
  rcases p with x|⟨n,c⟩ <;> rcases q with y|⟨m,d⟩ <;> simp [corner] at e ⊢ <;> tauto

private theorem uses (i : Index R N) (v : Point I V N) (hv : v ∈ (F.rows i).R) :
    i ∈ producer v ∨ ∃ a j, corner (F.plug a) j = v ∧ i ∈ consumers a := by
  obtain ⟨⟨k,j⟩,_,rfl⟩ := mem_image.mp hv
  rcases i with ⟨n,r⟩|⟨t,s⟩
  · fin_cases k
    · exact .inr ⟨.inl n,j,rfl,mem_image.mpr ⟨r,mem_univ _,rfl⟩⟩
    all_goals exact .inl (mem_image.mpr ⟨r,mem_univ _,rfl⟩)
  · exact .inr ⟨.inr (t,k),j,rfl,mem_image.mpr ⟨s,mem_univ _,rfl⟩⟩

variable [Fintype I] [Fintype V] [Fintype N]
theorem occurrence (v : Point I V N) :
    (univ.filter (fun i => v ∈ (F.rows i).R)).card ≤ 9 := by
  have bound : (producer (R:=R) v).card ≤ 3 := by
    rcases v with v|⟨n,b,j⟩
    · simp [producer]
    · exact card_image_le.trans (by simp)
  by_cases h : ∃ a j, corner (F.plug a) j = v
  · obtain ⟨a,j,eq⟩ := h
    have sub : univ.filter (fun i => v ∈ (F.rows i).R) ⊆ producer v ∪ consumers a := by
      intro i hi
      rcases F.uses i v (mem_filter.mp hi).2 with x|⟨b,k,e,y⟩
      · exact mem_union_left _ x
      · have := F.once (unique_input (e.trans eq.symm))
        subst b
        exact mem_union_right _ y
    have c : (consumers a).card ≤ 6 := by
      rcases a with n|⟨t,k⟩
      · exact card_image_le.trans (by simp)
      · exact card_image_le.trans (by rw [card_univ,card_six])
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add bound c))
  · have sub : univ.filter (fun i => v ∈ (F.rows i).R) ⊆ producer v := by
      intro i hi
      exact (F.uses i v (mem_filter.mp hi).2).resolve_right fun ⟨a,j,e,_⟩ => h ⟨a,j,e⟩
    exact (card_le_card sub).trans (bound.trans (by decide))

theorem degree (x : Weighted.Node (Index R N) (Point I V N)) :
    Split.degree (Weighted.graph F.rows) x ≤ 18 := by
  rcases x with v|⟨r,(_|_)|s⟩
  · rw [Weighted.deg_wit]
    have a := F.occurrence v
    rw [card_eq_sum_ones,sum_filter] at a
    exact Nat.mul_le_mul_left 2 a
  · rw [Weighted.deg_center]
    have := F.row_bound r
    omega
  · rw [Weighted.deg_leaf]
    decide
  · have := Weighted.deg_port F.rows r s
    have := F.row_bound r
    omega

theorem order :
    Fintype.card (Weighted.Node (Index R N) (Point I V N)) =
      Fintype.card V + 4 * Fintype.card I + 21 * Fintype.card N + 24 * Fintype.card (Test R) := by
  rw [Weighted.vertices]
  simp only [Point,Index,Base,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_option,Fintype.card_bool,card_six]
  ring
end Forest
end MRCN.Branch
