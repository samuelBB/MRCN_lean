import MRCN.IncidenceTests

/-!
# Bounded incidence: composing the tests (Lemma C.2, soundness side)

`Above x T`: every form positive at the three points `T` is positive at `x`.
* `copy_sound`: a copy node turns into `Above` for each own witness and each
  child triple. Its rows give the own witnesses `---`, a child `-++, +-+, ++-`
  and three private witnesses `+--, -+-, --+`. `seven_of` assembles the
  seven patterns.
* `above_trans`: these steps compose along a path of the copy tree.
* `test_sound`: let six rows place the leaf triples of four roots on the
  sides of each bipartition other than `ab|cd`. Then the roots cross
  properly.
* `spec_sound`: let the line tests `A_iB_i × P_i⁺P_i⁻` and sign tests
  `A_iB_i × vP_i^{-s}` hold as proper crossings of the root points. Then the
  original specification is realized, with the original points and the
  joins `A_iB_i`.
-/

set_option autoImplicit false
noncomputable section
namespace MRCN.Incidence

/-- Every form positive on the triple `T` is positive at `x`. -/
def Above (x : Pt) (T : Fin 3 → Pt) : Prop :=
  ∀ g : Form, (∀ j, 0 < g.val (T j)) → 0 < g.val x

def negForm (g : Form) : Form := ⟨-g.a, -g.b, -g.c⟩

theorem negForm_val (g : Form) (x : Pt) : (negForm g).val x = -g.val x := by
  simp only [negForm, Form.val]
  ring

theorem above_neg {x : Pt} {T : Fin 3 → Pt} (h : Above x T) (g : Form)
    (hg : ∀ j, g.val (T j) < 0) : g.val x < 0 := by
  have := h (negForm g) fun j => by rw [negForm_val]; linarith [hg j]
  rw [negForm_val] at this
  linarith

theorem above_self (x : Pt) : Above x (fun _ => x) := fun _ h => h 0

theorem above_trans {x : Pt} {T T' : Fin 3 → Pt} (h : Above x T) (h' : ∀ j, Above (T j) T') :
    Above x T' := fun g hg => h g fun j => h' j g hg

/-- The seven patterns from the witnesses of a copy node. -/
theorem seven_of (f : Fin 3 → Form) (x : Pt) (hx : Pattern f (fun _ => false) x)
    (c : Fin 3 → Pt) (hc : ∀ j, Pattern f (fun i => decide (i ≠ j)) (c j))
    (q : Fin 3 → Pt) (hq : ∀ j, Pattern f (fun i => decide (i = j)) (q j)) :
    ∀ σ : Fin 3 → Bool, σ ≠ (fun _ => true) → ∃ y, Pattern f σ y := by
  intro σ ne
  have e : σ = ![σ 0, σ 1, σ 2] := by
    funext i
    fin_cases i <;> rfl
  rw [e] at ne ⊢
  generalize σ 0 = a at ne ⊢
  generalize σ 1 = b at ne ⊢
  generalize σ 2 = d at ne ⊢
  have pick : ∀ τ : Fin 3 → Bool, ∀ y, Pattern f τ y → τ = ![a, b, d] →
      ∃ y, Pattern f ![a, b, d] y := fun τ y h r => ⟨y, r ▸ h⟩
  cases a <;> cases b <;> cases d
  · exact pick _ x hx (by decide)
  · exact pick _ (q 2) (hq 2) (by decide)
  · exact pick _ (q 1) (hq 1) (by decide)
  · exact pick _ (c 0) (hc 0) (by decide)
  · exact pick _ (q 0) (hq 0) (by decide)
  · exact pick _ (c 1) (hc 1) (by decide)
  · exact pick _ (c 2) (hc 2) (by decide)
  · exact absurd (by decide) ne

/-- A copy node: each own witness lies above each child triple. -/
theorem copy_sound (f : Fin 3 → Form) (gen : Source.Genuine (f 0)) (x : Pt)
    (hx : Pattern f (fun _ => false) x)
    (c : Fin 3 → Pt) (hc : ∀ j, Pattern f (fun i => decide (i ≠ j)) (c j))
    (q : Fin 3 → Pt) (hq : ∀ j, Pattern f (fun i => decide (i = j)) (q j)) :
    Above x c := fun g hg => nest f gen (seven_of f x hx c hc q hq) x hx c hc g hg

/-- Six separating rows on the leaf triples force the roots to cross. -/
theorem test_sound (r : Fin 4 → Pt) (T : Fin 4 → Fin 3 → Pt) (ab : ∀ k, Above (r k) (T k))
    (rows : ∀ s, ¬ Excl s → ∃ g : Form, ∀ k j,
      if s k then 0 < g.val (T k j) else g.val (T k j) < 0) :
    Cross (r 0) (r 1) (r 2) (r 3) := by
  refine cross_test r fun s hs => ?_
  obtain ⟨g, hg⟩ := rows s hs
  refine ⟨g, fun k => ?_⟩
  have := hg k
  cases h : s k
  · simp only [h, Bool.false_eq_true, if_false] at this ⊢
    exact above_neg (ab k) g this
  · simp only [h, if_true] at this ⊢
    exact ab k g this

/-- Line and sign tests on the root points realize the original rows. -/
theorem spec_sound {I V : Type} (R : I → Finset V) (pos : I → V → Bool) (z : V → Pt)
    (A B Pp Pm : I → Pt) (line : ∀ i, Cross (A i) (B i) (Pp i) (Pm i))
    (sign : ∀ i, ∀ v ∈ R i, Cross (A i) (B i) (z v) (if pos i v then Pm i else Pp i)) :
    ∃ L : I → Form, ∀ i, Source.Genuine (L i) ∧
      ∀ v ∈ R i, if pos i v then 0 < (L i).val (z v) else (L i).val (z v) < 0 :=
  ⟨fun i => lineForm (A i) (B i) (Pp i), fun i =>
    ⟨(read_line (line i) true (by simpa using line i)).1,
      fun v hv => (read_line (line i) (pos i v) (sign i v hv)).2.2⟩⟩

end MRCN.Incidence
