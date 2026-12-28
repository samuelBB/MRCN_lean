import MRCN.IncidenceSpec

/-!
# Bounded incidence: occurrence and size bounds (Lemma C.2)

For the transformed specification `Bounded.sgn`:
* `row_le`: every row has at most `12` signed witnesses.
* `occ_le`: every witness occurs in at most `9` rows.
* `card_wit`, `card_row`, `card_test`: the output has `p + 4n + 36(n+γ)`
  witnesses and `18(n+γ)` rows, where `p = |V|`, `n = |I|` and
  `γ = ∑ |R i|`.

The counts are as in the paper. A copy row has `3+6+3` witnesses
(own, two child triples, privates), and a test row has `4·3`. A leaf
witness occurs in three copy rows and six test rows.
-/

set_option autoImplicit false
noncomputable section
namespace MRCN.Incidence.Bounded
open Finset
open scoped Classical

variable {I V : Type} [Fintype I] [Fintype V] (R : I → Finset V) (pos : I → V → Bool)

/-- The witnesses of a row. -/
def supp (r : Row R pos) : Finset (Wit R pos) := univ.filter fun w => sgn R pos r w ≠ none

/-- The rows containing a witness. -/
def occ (w : Wit R pos) : Finset (Row R pos) := univ.filter fun r => sgn R pos r w ≠ none

/-- The use at a node. -/
def useOf (n : Node R pos) : Use R :=
  ((Fintype.equivFin {u : Use R // pt R pos u = n.1}).symm n.2).1

theorem useOf_nodeOf (u : Use R) : useOf R pos (nodeOf R pos u) = u := by
  simp [useOf, nodeOf]

/-- The successor of a node in its chain. -/
def next (n : Node R pos) : Option (Node R pos) :=
  if h : n.2.val + 1 < cnt R pos n.1 then some ⟨n.1, ⟨n.2.val + 1, h⟩⟩ else none

theorem next_iff (n n' : Node R pos) :
    (n'.1 = n.1 ∧ n'.2.val = n.2.val + 1) ↔ next R pos n = some n' := by
  obtain ⟨x', m'⟩ := n'
  constructor
  · rintro ⟨e1, e2⟩
    simp only at e1 e2
    subst e1
    have h : n.2.val + 1 < cnt R pos n.1 := e2 ▸ m'.isLt
    rw [next, dif_pos h]
    congr 1
    exact Sigma.ext rfl (heq_of_eq (Fin.ext e2.symm))
  · intro h
    simp only [next] at h
    split at h
    · simp only [Option.some.injEq] at h
      rw [← h]
      exact ⟨rfl, rfl⟩
    · exact absurd h (by simp)

/-- The predecessor of a node in its chain. -/
def prev (n : Node R pos) : Option (Node R pos) :=
  if h : n.2.val ≠ 0 then some ⟨n.1, ⟨n.2.val - 1, by omega⟩⟩ else none

theorem prev_of (n n' : Node R pos) (h : next R pos n = some n') : prev R pos n' = some n := by
  obtain ⟨e1, e2⟩ := (next_iff R pos n n').2 h
  obtain ⟨x', m'⟩ := n'
  simp only at e1 e2
  subst e1
  have : m'.val ≠ 0 := by omega
  rw [prev, dif_pos this]
  congr 1
  exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp only; omega)))

theorem card_triple {α : Type} [DecidableEq α] (f : Fin 3 → α) : (univ.image f).card ≤ 3 :=
  (card_image_le).trans (by simp)

/-- Every row has at most twelve witnesses. -/
theorem row_le (r : Row R pos) : (supp R pos r).card ≤ 12 := by
  rcases r with ⟨n, r⟩ | ⟨t, s⟩
  · -- a copy row: own, leaf triple, next spine triple, privates
    let own : Finset (Wit R pos) :=
      if n.2.val = 0 then {.inl n.1} else univ.image (spine R pos n)
    let nxt : Finset (Wit R pos) :=
      match next R pos n with | some n' => univ.image (spine R pos n') | none => ∅
    have sub : supp R pos (.inl (n, r)) ⊆
        own ∪ univ.image (leaf R pos n) ∪ nxt ∪ univ.image (priv R pos n) := by
      intro w hw
      simp only [supp, mem_filter, mem_univ, true_and] at hw
      rcases w with x | ⟨n', j, c⟩
      · simp only [sgn] at hw
        split_ifs at hw with h
        · simp [own, h.1, h.2]
        · exact absurd rfl hw
      · simp only [sgn] at hw
        rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl
        · rw [if_pos rfl] at hw
          by_cases h1 : n' = n ∧ n.2.val ≠ 0
          · obtain ⟨rfl, hn⟩ := h1
            simp [own, hn, spine]
          · rw [if_neg h1] at hw
            by_cases h2 : n'.1 = n.1 ∧ n'.2.val = n.2.val + 1
            · have := (next_iff R pos n n').1 h2
              simp only [mem_union, nxt, this, mem_image, mem_univ, true_and]
              exact Or.inl (Or.inr ⟨j, rfl⟩)
            · rw [if_neg h2] at hw
              exact absurd rfl hw
        · rw [if_neg (by decide), if_pos rfl] at hw
          by_cases h : n' = n
          · subst h
            simp [leaf]
          · rw [if_neg h] at hw
            exact absurd rfl hw
        · rw [if_neg (by decide), if_neg (by decide)] at hw
          by_cases h : n' = n
          · subst h
            simp [priv]
          · rw [if_neg h] at hw
            exact absurd rfl hw
    refine (card_le_card sub).trans ?_
    have a : own.card ≤ 3 := by
      simp only [own]
      split
      · simp
      · exact card_triple _
    have b : nxt.card ≤ 3 := by
      simp only [nxt]
      split
      · exact card_triple _
      · simp
    have := card_union_le (own ∪ univ.image (leaf R pos n) ∪ nxt) (univ.image (priv R pos n))
    have := card_union_le (own ∪ univ.image (leaf R pos n)) nxt
    have := card_union_le own (univ.image (leaf R pos n))
    have := card_triple (leaf R pos n)
    have := card_triple (priv R pos n)
    omega
  · -- a test row: four leaf triples
    have sub : supp R pos (.inr (t, s)) ⊆
        (univ : Finset (Fin 4 × Fin 3)).image fun q => leaf R pos (nodeOf R pos (t, q.1)) q.2 := by
      intro w hw
      simp only [supp, mem_filter, mem_univ, true_and] at hw
      rcases w with x | ⟨n', j, c⟩
      · exact absurd rfl hw
      · simp only [sgn] at hw
        split_ifs at hw with h
        · obtain ⟨c1, k, hk⟩ := h
          subst c1 hk
          simp only [mem_image, mem_univ, true_and]
          exact ⟨(k, j), rfl⟩
        · exact absurd rfl hw
    exact (card_le_card sub).trans (card_image_le.trans (by simp))

theorem card_six : Fintype.card Six = 6 := by decide

def occWith (assign : Use R → Node R pos) (w : Wit R pos) : Finset (Row R pos) :=
  univ.filter fun r => sgnWith R pos assign r w ≠ none

/-- Every witness occurs in at most nine rows. -/
theorem occ_le_with (assign : Use R → Node R pos) (back : Node R pos → Use R)
    (left : Function.LeftInverse back assign) (w : Wit R pos) : (occWith R pos assign w).card ≤ 9 := by
  let copies : Node R pos → Finset (Row R pos) := fun n => univ.image fun r => .inl (n, r)
  have cc : ∀ n, (copies n).card ≤ 3 := fun n => card_triple _
  rcases w with x | ⟨n', j, c⟩
  · -- a base point occurs only in the copy rows of its first node
    have sub : occWith R pos assign (.inl x) ⊆
        (univ.filter fun n : Node R pos => n.1 = x ∧ n.2.val = 0).biUnion copies := by
      intro r hr
      simp only [occWith, mem_filter, mem_univ, true_and] at hr
      rcases r with ⟨n, r⟩ | ⟨t, s⟩
      · simp only [sgnWith, sgn] at hr
        split_ifs at hr with h
        · simp only [mem_biUnion, mem_filter, mem_univ, true_and, copies, mem_image]
          exact ⟨n, ⟨h.1.symm, h.2⟩, r, rfl⟩
        · exact absurd rfl hr
      · exact absurd rfl hr
    have one : (univ.filter fun n : Node R pos => n.1 = x ∧ n.2.val = 0).card ≤ 1 := by
      refine card_le_one.2 fun a ha b hb => ?_
      simp only [mem_filter, mem_univ, true_and] at ha hb
      obtain ⟨xa, ma⟩ := a
      obtain ⟨xb, mb⟩ := b
      simp only at ha hb
      obtain ⟨rfl, ha⟩ := ha
      obtain ⟨rfl, hb⟩ := hb
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (ha.trans hb.symm)))
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    calc ∑ n ∈ univ.filter (fun n : Node R pos => n.1 = x ∧ n.2.val = 0), (copies n).card
        ≤ ∑ _n ∈ univ.filter (fun n : Node R pos => n.1 = x ∧ n.2.val = 0), 3 :=
          sum_le_sum fun n _ => cc n
      _ ≤ 9 := by rw [sum_const, smul_eq_mul]; omega
  · -- node witnesses: own copy rows, the parent's copy rows, the use's test rows
    let par : Finset (Row R pos) :=
      match prev R pos n' with | some n => copies n | none => ∅
    let tests : Finset (Row R pos) := univ.image fun s : Six => .inr ((back n').1, s)
    have pc : par.card ≤ 3 := by
      simp only [par]
      split
      · exact cc _
      · simp
    have tc : tests.card ≤ 6 := card_image_le.trans (by rw [card_univ, card_six])
    have sub : occWith R pos assign (.inr (n', j, c)) ⊆
        copies n' ∪ (if c = 0 then par else if c = 1 then tests else ∅) := by
      intro r hr
      simp only [occWith, mem_filter, mem_univ, true_and] at hr
      rcases r with ⟨n, r⟩ | ⟨t, s⟩
      · simp only [sgnWith, sgn] at hr
        rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl
        · rw [if_pos rfl] at hr
          by_cases h1 : n' = n ∧ n.2.val ≠ 0
          · obtain ⟨rfl, -⟩ := h1
            simp [copies]
          · rw [if_neg h1] at hr
            by_cases h2 : n'.1 = n.1 ∧ n'.2.val = n.2.val + 1
            · have p := prev_of R pos n n' ((next_iff R pos n n').1 h2)
              simp [par, p, copies]
            · rw [if_neg h2] at hr
              exact absurd rfl hr
        · rw [if_neg (by decide), if_pos rfl] at hr
          by_cases h : n' = n
          · subst h
            simp [copies]
          · rw [if_neg h] at hr
            exact absurd rfl hr
        · rw [if_neg (by decide), if_neg (by decide)] at hr
          by_cases h : n' = n
          · subst h
            simp [copies]
          · rw [if_neg h] at hr
            exact absurd rfl hr
      · simp only [sgnWith] at hr
        split_ifs at hr with h
        · obtain ⟨c1, k, hk⟩ := h
          subst c1
          have : (back n').1 = t := by rw [← hk, left]
          simp only [mem_union, if_neg (show (1 : Fin 3) ≠ 0 by decide), if_true, tests,
            mem_image, mem_univ, true_and]
          exact Or.inr ⟨s, by rw [this]⟩
        · exact absurd rfl hr
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    have := cc n'
    split_ifs
    · omega
    · omega
    · simp only [card_empty]
      omega

theorem occ_le (w : Wit R pos) : (occ R pos w).card ≤ 9 := by
  have h := occ_le_with R pos (nodeOf R pos) (useOf R pos) (useOf_nodeOf R pos) w
  simpa only [occWith,sgnWith_nodeOf,occ] using h

/-! ## Sizes -/

theorem card_node : Fintype.card (Node R pos) = 4 * Fintype.card (Test R) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, cnt]
  rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv (pt R pos)),
    Fintype.card_prod, Fintype.card_fin, mul_comm]

theorem card_test : Fintype.card (Test R) = Fintype.card I + ∑ i, (R i).card := by
  rw [Fintype.card_sum, Fintype.card_subtype]
  congr 1
  rw [card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [card_eq_sum_ones, ← sum_filter]
  congr 1
  ext v
  simp

theorem card_wit : Fintype.card (Wit R pos) =
    Fintype.card V + 4 * Fintype.card I + 36 * Fintype.card (Test R) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_node]
  ring

theorem card_row : Fintype.card (Row R pos) = 18 * Fintype.card (Test R) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_node, card_six]
  ring

end MRCN.Incidence.Bounded
