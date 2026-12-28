import MRCN.SweepDiagram
import MRCN.WiringCommute

/-!
# Local sequences determine a raw diagram up to commutation

`cr σ ks` lists the wire pairs exchanged by the letters `ks` from ranks `σ`,
and `loc σ ks a` is wire `a`'s local sequence: the wires it crosses, in
order. Commuting far letters keeps every local sequence (`loc_farSwap`).
Conversely, two words with the same local sequences from the same start are
related by commutations (`comm_of_loc`): the first letter of one word crosses
a pair that is first in both of its wires' local sequences, so in the other
word every earlier letter avoids both wires and is far from it (`front`).
The proof does not assume either word is reduced.

Hence a raw diagram is stretched, in the paper's sense, by any generic
family of lines with the same initial order and the same local sequences,
and its graph then meets the crossing threshold (`threshold_of_lines`).
-/

set_option autoImplicit false
noncomputable section
namespace MRCN.Arrangement.Sweep.Raw
open Finset

variable {n : ℕ}

/-- Wire pairs exchanged by successive letters, lower wire first. -/
def cr : (Fin n ≃ Fin n) → List (Pos n) → List (Fin n × Fin n)
  | _, [] => []
  | σ, k :: ks => (σ.symm k.lo, σ.symm k.hi) :: cr (step σ k) ks

/-- Partner of wire `a` in an exchanged pair. -/
def pick (a : Fin n) (p : Fin n × Fin n) : Option (Fin n) :=
  if p.1 = a then some p.2 else if p.2 = a then some p.1 else none

/-- Local sequence of wire `a`: the wires it crosses, in order. -/
def loc (σ : Fin n ≃ Fin n) (ks : List (Pos n)) (a : Fin n) : List (Fin n) :=
  (cr σ ks).filterMap (pick a)

theorem cr_append : ∀ (σ : Fin n ≃ Fin n) (l₁ l₂ : List (Pos n)),
    cr σ (l₁ ++ l₂) = cr σ l₁ ++ cr (run σ l₁) l₂
  | _, [], _ => rfl
  | σ, k :: ks, l₂ => by
    simp only [List.cons_append, cr, run_cons, cr_append (step σ k) ks l₂]

theorem symm_step_of_ne (τ : Fin n ≃ Fin n) (x : Pos n) {p : Fin n} (h₁ : p.val ≠ x.1)
    (h₂ : p.val ≠ x.1 + 1) : (step τ x).symm p = τ.symm p := by
  simp only [step, Equiv.symm_trans_apply, Equiv.symm_swap]
  rw [Equiv.swap_apply_of_ne_of_ne (fun e => h₁ (congrArg Fin.val e))
    (fun e => h₂ (congrArg Fin.val e))]

theorem step_of_ne (τ : Fin n ≃ Fin n) (x : Pos n) {a : Fin n} (h₁ : (τ a).val ≠ x.1)
    (h₂ : (τ a).val ≠ x.1 + 1) : step τ x a = τ a := by
  simp only [step, Equiv.trans_apply]
  exact Equiv.swap_apply_of_ne_of_ne (fun e => h₁ (congrArg Fin.val e))
    (fun e => h₂ (congrArg Fin.val e))

theorem cr_far (τ : Fin n ≃ Fin n) {x y : Pos n} (h : Far x y) (post : List (Pos n)) :
    cr τ (x :: y :: post) = (τ.symm x.lo, τ.symm x.hi) :: (τ.symm y.lo, τ.symm y.hi) ::
        cr (step (step τ x) y) post ∧
      cr τ (y :: x :: post) = (τ.symm y.lo, τ.symm y.hi) :: (τ.symm x.lo, τ.symm x.hi) ::
        cr (step (step τ x) y) post := by
  unfold Far at h
  have l1 : (y.lo : Fin n).val = y.1 := rfl
  have l2 : (y.hi : Fin n).val = y.1 + 1 := rfl
  have l3 : (x.lo : Fin n).val = x.1 := rfl
  have l4 : (x.hi : Fin n).val = x.1 + 1 := rfl
  refine ⟨?_, ?_⟩
  · simp only [cr]
    rw [symm_step_of_ne τ x (by omega) (by omega), symm_step_of_ne τ x (by omega) (by omega)]
  · simp only [cr]
    rw [symm_step_of_ne τ y (by omega) (by omega), symm_step_of_ne τ y (by omega) (by omega),
      step_comm τ (far_symm h)]

theorem pick_disjoint (a : Fin n) {p q : Fin n × Fin n}
    (h : p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) :
    pick a p = none ∨ pick a q = none := by
  unfold pick
  by_cases a1 : p.1 = a
  · right
    have : q.1 ≠ a := fun e => h.1 (a1.trans e.symm)
    have : q.2 ≠ a := fun e => h.2.1 (a1.trans e.symm)
    simp [*]
  · by_cases a2 : p.2 = a
    · right
      have : q.1 ≠ a := fun e => h.2.2.1 (a2.trans e.symm)
      have : q.2 ≠ a := fun e => h.2.2.2 (a2.trans e.symm)
      simp [*]
    · left
      simp [*]

theorem loc_farSwap {ks ks' : List (Pos n)} (h : FarSwap ks ks') (σ : Fin n ≃ Fin n) (a : Fin n) :
    loc σ ks a = loc σ ks' a := by
  rcases h with ⟨pre, post, x, y, hf⟩
  unfold loc
  rw [cr_append, cr_append]
  obtain ⟨e1, e2⟩ := cr_far (run σ pre) hf post
  rw [e1, e2, List.filterMap_append, List.filterMap_append]
  congr 1
  have disj : ((run σ pre).symm x.lo, (run σ pre).symm x.hi).1 ≠ ((run σ pre).symm y.lo, (run σ pre).symm y.hi).1 ∧
      ((run σ pre).symm x.lo, (run σ pre).symm x.hi).1 ≠ ((run σ pre).symm y.lo, (run σ pre).symm y.hi).2 ∧
      ((run σ pre).symm x.lo, (run σ pre).symm x.hi).2 ≠ ((run σ pre).symm y.lo, (run σ pre).symm y.hi).1 ∧
      ((run σ pre).symm x.lo, (run σ pre).symm x.hi).2 ≠ ((run σ pre).symm y.lo, (run σ pre).symm y.hi).2 := by
    unfold Far at hf
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;> have := congrArg Fin.val ((run σ pre).symm.injective e) <;>
      simp only [Pos.lo, Pos.hi] at this <;> omega
  rcases pick_disjoint a disj with p | p <;> simp [List.filterMap_cons, p]

theorem loc_rtc {ks ks' : List (Pos n)} (h : Relation.ReflTransGen FarSwap ks ks')
    (σ : Fin n ≃ Fin n) (a : Fin n) : loc σ ks a = loc σ ks' a := by
  induction h with
  | refl => rfl
  | tail _ s ih => exact ih.trans (loc_farSwap s σ a)

theorem rtc_cons (x : Pos n) {l l' : List (Pos n)} (h : Relation.ReflTransGen FarSwap l l') :
    Relation.ReflTransGen FarSwap (x :: l) (x :: l') := by
  refine Relation.ReflTransGen.lift (List.cons x) (fun a b s => ?_) h
  rcases s with ⟨pre, post, u, v, hf⟩
  exact FarSwap.mk (x :: pre) post u v hf

/-- A pair crossed first by both of its wires can be commuted to the front. -/
theorem front (k : Pos n) {a b : Fin n} (ab : a ≠ b) :
    ∀ (ks : List (Pos n)) (τ : Fin n ≃ Fin n) (la lb : List (Fin n)),
      (τ a).val = k.1 → (τ b).val = k.1 + 1 →
      loc τ ks a = b :: la → loc τ ks b = a :: lb →
      ∃ rest, Relation.ReflTransGen FarSwap ks (k :: rest)
  | [], _, _, _, _, _, h, _ => by simp [loc, cr] at h
  | j :: js, τ, la, lb, ha, hb, h₁, h₂ => by
    by_cases jk : j = k
    · subst jk
      exact ⟨js, Relation.ReflTransGen.refl⟩
    have jne : j.1 ≠ k.1 := fun e => jk (Subtype.ext e)
    have pa : τ.symm k.lo = a := (Equiv.symm_apply_eq τ).2 (Fin.ext ha.symm)
    have pb : τ.symm k.hi = b := (Equiv.symm_apply_eq τ).2 (Fin.ext hb.symm)
    -- the first pair of `ks` avoids both wires
    have avoid : ∀ c, c = a ∨ c = b → (τ c).val ≠ j.1 ∧ (τ c).val ≠ j.1 + 1 := by
      have sa : pick a (τ.symm j.lo, τ.symm j.hi) = none := by
        unfold loc at h₁
        simp only [cr, List.filterMap_cons] at h₁
        unfold pick at h₁ ⊢
        by_cases e1 : τ.symm j.lo = a
        · simp only [e1, if_true, List.cons.injEq] at h₁
          have : (τ b).val = j.1 + 1 := by
            rw [← h₁.1, Equiv.apply_symm_apply]; rfl
          have : (τ a).val = j.1 := by rw [← e1, Equiv.apply_symm_apply]; rfl
          omega
        · by_cases e2 : τ.symm j.hi = a
          · simp only [e1, e2, if_true, if_false, List.cons.injEq] at h₁
            have : (τ b).val = j.1 := by rw [← h₁.1, Equiv.apply_symm_apply]; rfl
            have : (τ a).val = j.1 + 1 := by rw [← e2, Equiv.apply_symm_apply]; rfl
            omega
          · simp [e1, e2]
      have sb : pick b (τ.symm j.lo, τ.symm j.hi) = none := by
        unfold loc at h₂
        simp only [cr, List.filterMap_cons] at h₂
        unfold pick at h₂ sa ⊢
        by_cases e1 : τ.symm j.lo = b
        · simp only [e1, if_true, List.cons.injEq] at h₂
          have : τ.symm j.hi = a := h₂.1
          rw [e1, this] at sa
          simp [Ne.symm ab] at sa
        · by_cases e2 : τ.symm j.hi = b
          · simp only [e1, e2, if_true, if_false, List.cons.injEq] at h₂
            have : τ.symm j.lo = a := h₂.1
            simp [this] at sa
          · simp [e1, e2]
      intro c hc
      have s : pick c (τ.symm j.lo, τ.symm j.hi) = none := by rcases hc with rfl | rfl <;> assumption
      unfold pick at s
      constructor
      · intro e
        have : τ.symm j.lo = c := (Equiv.symm_apply_eq τ).2 (Fin.ext e.symm)
        simp [this] at s
      · intro e
        have : τ.symm j.hi = c := (Equiv.symm_apply_eq τ).2 (Fin.ext e.symm)
        by_cases e1 : τ.symm j.lo = c
        · simp [e1] at s
        · simp [e1, this] at s
    obtain ⟨a1, a2⟩ := avoid a (Or.inl rfl)
    obtain ⟨b1, b2⟩ := avoid b (Or.inr rfl)
    have far : Far j k := by
      unfold Far
      omega
    have sa : pick a (τ.symm j.lo, τ.symm j.hi) = none := by
      unfold pick
      have : τ.symm j.lo ≠ a := fun e => a1 (by rw [← e, Equiv.apply_symm_apply]; rfl)
      have : τ.symm j.hi ≠ a := fun e => a2 (by rw [← e, Equiv.apply_symm_apply]; rfl)
      simp [*]
    have sb : pick b (τ.symm j.lo, τ.symm j.hi) = none := by
      unfold pick
      have : τ.symm j.lo ≠ b := fun e => b1 (by rw [← e, Equiv.apply_symm_apply]; rfl)
      have : τ.symm j.hi ≠ b := fun e => b2 (by rw [← e, Equiv.apply_symm_apply]; rfl)
      simp [*]
    have h₁' : loc (step τ j) js a = b :: la := by
      unfold loc at h₁ ⊢
      simpa [cr, List.filterMap_cons, sa] using h₁
    have h₂' : loc (step τ j) js b = a :: lb := by
      unfold loc at h₂ ⊢
      simpa [cr, List.filterMap_cons, sb] using h₂
    obtain ⟨rest, r⟩ := front k ab js (step τ j) la lb
      (by rw [step_of_ne τ j a1 a2]; exact ha) (by rw [step_of_ne τ j b1 b2]; exact hb) h₁' h₂'
    refine ⟨j :: rest, (rtc_cons j r).tail ?_⟩
    exact FarSwap.mk [] rest j k far

/-- Equal local sequences from the same start: the words are related by commutations. -/
theorem comm_of_loc : ∀ (ks' ks : List (Pos n)) (σ : Fin n ≃ Fin n),
    (∀ a, loc σ ks a = loc σ ks' a) → Relation.ReflTransGen FarSwap ks ks'
  | [], [], _, _ => Relation.ReflTransGen.refl
  | [], k :: ks, σ, h => by
    have := h (σ.symm k.lo)
    simp [loc, cr, pick] at this
  | k :: rest', ks, σ, h => by
    have ab : σ.symm k.lo ≠ σ.symm k.hi := fun e => by
      have := congrArg Fin.val (σ.symm.injective e)
      simp only [Pos.lo, Pos.hi] at this
      omega
    have ha := h (σ.symm k.lo)
    have hb := h (σ.symm k.hi)
    simp only [loc, cr, List.filterMap_cons, pick, if_true, ab, Ne.symm ab, if_false] at ha hb
    obtain ⟨rest, r⟩ := front k ab ks σ _ _ (by simp [Pos.lo]) (by simp [Pos.hi]) ha hb
    have same : ∀ a, loc σ (k :: rest) a = loc σ (k :: rest') a := fun a =>
      (loc_rtc r σ a).symm.trans (h a)
    have tail : ∀ a, loc (step σ k) rest a = loc (step σ k) rest' a := by
      intro a
      have := same a
      unfold loc at this ⊢
      simp only [cr, List.filterMap_cons] at this
      split at this
      · exact this
      · exact (List.cons.inj this).2
    exact r.trans (rtc_cons k (comm_of_loc rest' rest (step σ k) tail))

/-- A raw diagram drawn, up to local sequences, by a generic family of lines
meets the crossing threshold. -/
theorem threshold_of_lines [NeZero n] (D : Diagram n) {L : Lines n} (G : L.Generic)
    (hi : D.initial = (Lines.diagram G).initial)
    (hl : ∀ a, loc D.initial D.word a = loc D.initial (Lines.diagram G).word a)
    (top : Fin n → Bool) :
    let W := rows (table (D.wiring top)) (upper n)
    target W ≤ (Split.opt Split.straight (Graph.ends W (.inr true) (.inr false)) : ℝ) :=
  threshold_of_equiv hi (comm_of_loc _ _ _ hl) (Lines.stretch G) top

end MRCN.Arrangement.Sweep.Raw
