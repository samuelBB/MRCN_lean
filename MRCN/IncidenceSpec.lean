import MRCN.IncidenceSound

/-!
# Bounded incidence: the transformed specification (Lemma C.2)

The input is a strict partial sidedness specification: rows `I`, witnesses
`V`, sign sets `R i`, signs `pos i v`. The output specification is built as
follows.

* **Base points.** Each original witness, and four witnesses `A_i, B_i,
  P_i⁺, P_i⁻` (indices 0–3) for each row.
* **Tests.** A line test `A_iB_i × P_i⁺P_i⁻` for each row, and a sign test
  `A_iB_i × vP_i^{-s}` for each specified sign. A *use* is a test with a
  position `k : Fin 4`. `pt` gives its base point.
* **Copy chains.** The uses of a base point `x` are numbered `0, …, cnt x - 1`.
  Node `(x, m)` has three copy rows. Its own witnesses are the root `x` when
  `m = 0`, and otherwise three spine witnesses; they get `---`. Its leaf
  triple gets `-++, +-+, ++-`, as does the spine triple of `(x, m+1)` when
  present. Three private witnesses get `+--, -+-, --+`. This is the paper's
  full binary tree in caterpillar shape.
* **Test rows.** Six rows per test, one for each bipartition `s` with
  `s 0 = true` other than `ab|cd`, placing the leaf triple of use `k` on
  side `s k`.

`bounded_sound`: a realization of the output gives one of the input, with
the original points as roots and the joins `A_iB_i`. Size and occurrence
bounds are a separate step; completeness is `Bounded.bounded_iff` in `IncidenceComplete`.
-/

set_option autoImplicit false
noncomputable section
namespace MRCN.Incidence.Bounded
open Finset
open scoped Classical

variable {I V : Type} [Fintype I] [Fintype V] (R : I → Finset V) (pos : I → V → Bool)

abbrev Base (I V : Type) := V ⊕ (I × Fin 4)

abbrev Test := I ⊕ {p : I × V // p.2 ∈ R p.1}

abbrev Use := Test R × Fin 4

/-- The base point of a use. -/
def pt : Use R → Base I V
  | (.inl i, k) => .inr (i, k)
  | (.inr p, k) =>
    ![.inr (p.1.1, 0), .inr (p.1.1, 1), .inl p.1.2, .inr (p.1.1, if pos p.1.1 p.1.2 then 3 else 2)] k

omit [Fintype I] [Fintype V] in
theorem pt_inj (t : Test R) (k k' : Fin 4) (h : pt R pos (t, k) = pt R pos (t, k')) : k = k' := by
  rcases t with i | p
  · simpa [pt] using h
  · cases hp : pos p.1.1 p.1.2 <;> fin_cases k <;> fin_cases k' <;> simp_all [pt]

def cnt (x : Base I V) : ℕ := Fintype.card {u : Use R // pt R pos u = x}

abbrev Node := Σ x : Base I V, Fin (cnt R pos x)

def nodeOf (u : Use R) : Node R pos :=
  ⟨pt R pos u, Fintype.equivFin {u' : Use R // pt R pos u' = pt R pos u} ⟨u, rfl⟩⟩

/-- Witnesses: base points, and spine (0), leaf (1), private (2) triples of nodes. -/
abbrev Wit := Base I V ⊕ (Node R pos × Fin 3 × Fin 3)

def spine (n : Node R pos) (j : Fin 3) : Wit R pos := .inr (n, j, 0)
def leaf (n : Node R pos) (j : Fin 3) : Wit R pos := .inr (n, j, 1)
def priv (n : Node R pos) (j : Fin 3) : Wit R pos := .inr (n, j, 2)

/-- The six tested bipartitions, normalized by `s 0 = true`. -/
abbrev Six := {s : Fin 4 → Bool // s 0 = true ∧ ¬ Excl s}

/-- Rows: three copy rows per node, six test rows per test. -/
abbrev Row := (Node R pos × Fin 3) ⊕ (Test R × Six)

/-- The sign of a witness in a row, if it occurs. -/
def sgn : Row R pos → Wit R pos → Option Bool
  | .inl (n, _), .inl x => if x = n.1 ∧ n.2.val = 0 then some false else none
  | .inl (n, r), .inr (n', j, c) =>
    if c = 0 then
      if n' = n ∧ n.2.val ≠ 0 then some false
      else if n'.1 = n.1 ∧ n'.2.val = n.2.val + 1 then some (decide (r ≠ j)) else none
    else if c = 1 then (if n' = n then some (decide (r ≠ j)) else none)
    else (if n' = n then some (decide (r = j)) else none)
  | .inr _, .inl _ => none
  | .inr (t, s), .inr (n', _, c) =>
    if h : c = 1 ∧ ∃ k, nodeOf R pos (t, k) = n' then some (s.1 h.2.choose) else none

/-- Keep the chain rows fixed and choose the leaf read by each test position. -/
def sgnWith (assign : Use R → Node R pos) : Row R pos → Wit R pos → Option Bool
  | .inl r, w => sgn R pos (.inl r) w
  | .inr _, .inl _ => none
  | .inr (t, s), .inr (n, _, c) =>
    if h : c = 1 ∧ ∃ k, assign (t,k) = n then some (s.1 h.2.choose) else none

theorem sgnWith_nodeOf : sgnWith R pos (nodeOf R pos) = sgn R pos := by
  funext r w
  cases r <;> cases w <;> rfl

/-- A realization of a specification given by signs. -/
def Realizes {Rw W : Type} (sg : Rw → W → Option Bool) : Prop :=
  ∃ (z : W → Pt) (L : Rw → Form), ∀ r, Source.Genuine (L r) ∧
    ∀ w b, sg r w = some b → if b then 0 < (L r).val (z w) else (L r).val (z w) < 0

/-- A realization of the input specification. -/
def Orig : Prop :=
  ∃ (z : V → Pt) (L : I → Form), ∀ i, Source.Genuine (L i) ∧
    ∀ v ∈ R i, if pos i v then 0 < (L i).val (z v) else (L i).val (z v) < 0

theorem base_crossings_with (assign : Use R → Node R pos)
    (base : ∀ u, (assign u).1 = pt R pos u) (z : Wit R pos → Pt) (L : Row R pos → Form)
    (hz : ∀ r, Source.Genuine (L r) ∧
      ∀ w b, sgnWith R pos assign r w = some b → if b then 0 < (L r).val (z w) else (L r).val (z w) < 0) :
    ∀ t : Test R, Cross (z (.inl (pt R pos (t,0)))) (z (.inl (pt R pos (t,1))))
      (z (.inl (pt R pos (t,2)))) (z (.inl (pt R pos (t,3)))) := by
  let f : Node R pos → Fin 3 → Form := fun n r => L (.inl (n, r))
  have pat : ∀ n (w : Wit R pos) (σ : Fin 3 → Bool),
      (∀ r, sgnWith R pos assign (.inl (n, r)) w = some (σ r)) → Pattern (f n) σ (z w) :=
    fun n w σ e r => (hz _).2 w (σ r) (e r)
  have leafP : ∀ n j, Pattern (f n) (fun i => decide (i ≠ j)) (z (leaf R pos n j)) :=
    fun n j => pat n _ _ fun r => by simp [sgnWith, sgn, leaf]
  have privP : ∀ n j, Pattern (f n) (fun i => decide (i = j)) (z (priv R pos n j)) :=
    fun n j => pat n _ _ fun r => by simp [sgnWith, sgn, priv]
  have nextP : ∀ (n n' : Node R pos), n'.1 = n.1 → n'.2.val = n.2.val + 1 →
      ∀ j, Pattern (f n) (fun i => decide (i ≠ j)) (z (spine R pos n' j)) := by
    intro n n' e1 e2 j
    refine pat n _ _ fun r => ?_
    have ne : ¬ (n' = n ∧ n.2.val ≠ 0) := fun ⟨e, _⟩ => by rw [e] at e2; omega
    simp only [sgnWith, sgn, spine, if_true, ne, if_false, e1, e2, and_self]
  have own : ∀ (n : Node R pos) (w : Wit R pos),
      (n.2.val = 0 ∧ w = .inl n.1) ∨ (n.2.val ≠ 0 ∧ ∃ j, w = spine R pos n j) →
      Pattern (f n) (fun _ => false) (z w) := by
    rintro n w (⟨h0, rfl⟩ | ⟨h0, j, rfl⟩)
    · exact pat n _ _ fun r => by simp [sgnWith, sgn, h0]
    · exact pat n _ _ fun r => by simp [sgnWith, sgn, spine, h0]
  have step : ∀ (n : Node R pos) w,
      (n.2.val = 0 ∧ w = .inl n.1) ∨ (n.2.val ≠ 0 ∧ ∃ j, w = spine R pos n j) →
      Above (z w) (fun j => z (leaf R pos n j)) ∧
        ∀ n' : Node R pos, n'.1 = n.1 → n'.2.val = n.2.val + 1 →
          Above (z w) (fun j => z (spine R pos n' j)) := by
    intro n w hw
    have g := (hz (.inl (n, 0))).1
    exact ⟨copy_sound (f n) g _ (own n w hw) _ (leafP n) _ (privP n),
      fun n' e1 e2 => copy_sound (f n) g _ (own n w hw) _ (nextP n n' e1 e2) _ (privP n)⟩
  -- the root lies above every leaf of its chain
  have chain : ∀ (x : Base I V) (m : ℕ) (hm : m < cnt R pos x),
      Above (z (.inl x)) (fun j => z (leaf R pos ⟨x, ⟨m, hm⟩⟩ j)) ∧
        (m ≠ 0 → Above (z (.inl x)) (fun j => z (spine R pos ⟨x, ⟨m, hm⟩⟩ j))) := by
    intro x m
    induction m with
    | zero =>
      intro hm
      exact ⟨(step ⟨x, ⟨0, hm⟩⟩ _ (.inl ⟨rfl, rfl⟩)).1, fun h => absurd rfl h⟩
    | succ m ih =>
      intro hm
      have hm' : m < cnt R pos x := by omega
      have sp : Above (z (.inl x)) (fun j => z (spine R pos ⟨x, ⟨m + 1, hm⟩⟩ j)) := by
        by_cases m0 : m = 0
        · subst m0
          exact (step ⟨x, ⟨0, hm'⟩⟩ _ (.inl ⟨rfl, rfl⟩)).2 _ rfl rfl
        · exact above_trans ((ih hm').2 m0) fun j =>
            (step ⟨x, ⟨m, hm'⟩⟩ _ (.inr ⟨m0, j, rfl⟩)).2 _ rfl rfl
      exact ⟨above_trans sp fun j =>
        (step ⟨x, ⟨m + 1, hm⟩⟩ _ (.inr ⟨Nat.succ_ne_zero m, j, rfl⟩)).1, fun _ => sp⟩
  have above : ∀ u : Use R,
      Above (z (.inl (pt R pos u))) (fun j => z (leaf R pos (assign u) j)) :=
    fun u => by
      rw [← base u]
      exact (chain _ _ (assign u).2.isLt).1
  -- test rows
  have choose_eq : ∀ (t : Test R) (k : Fin 4) (h : ∃ k', assign (t, k') = assign (t, k)),
      h.choose = k := fun t k h => pt_inj R pos t _ _ (by
        rw [← base, ← base, h.choose_spec])
  intro t
  refine test_sound (fun k => z (.inl (pt R pos (t, k))))
    (fun k j => z (leaf R pos (assign (t, k)) j)) (fun k => above (t, k)) ?_
  intro s hs
  have rowP : ∀ (s : Six), ∀ k j,
      sgnWith R pos assign (.inr (t, s)) (leaf R pos (assign (t, k)) j) = some (s.1 k) := by
    intro s k j
    have ex : ∃ k', assign (t, k') = assign (t, k) := ⟨k, rfl⟩
    simp only [sgnWith, leaf, true_and, dif_pos ex, choose_eq t k ex]
  by_cases h0 : s 0 = true
  · refine ⟨L (.inr (t, ⟨s, h0, hs⟩)), fun k j => ?_⟩
    exact (hz _).2 _ _ (rowP ⟨s, h0, hs⟩ k j)
  · have h0' : (fun k => !s k) 0 = true := by simpa using h0
    have hs' : ¬ Excl (fun k => !s k) := by
      simp only [Excl, Bool.not_inj_iff] at hs ⊢
      exact hs
    refine ⟨negForm (L (.inr (t, ⟨_, h0', hs'⟩))), fun k j => ?_⟩
    have := (hz _).2 _ _ (rowP ⟨_, h0', hs'⟩ k j)
    rw [negForm_val]
    cases e : s k <;> simp only [e, Bool.not_false, Bool.not_true, if_true,
      Bool.false_eq_true, if_false] at this ⊢ <;> linarith

theorem base_crossings (z : Wit R pos → Pt) (L : Row R pos → Form)
    (hz : ∀ r, Source.Genuine (L r) ∧
      ∀ w b, sgn R pos r w = some b → if b then 0 < (L r).val (z w) else (L r).val (z w) < 0) :
    ∀ t : Test R, Cross (z (.inl (pt R pos (t,0)))) (z (.inl (pt R pos (t,1))))
      (z (.inl (pt R pos (t,2)))) (z (.inl (pt R pos (t,3)))) :=
  base_crossings_with R pos (nodeOf R pos) (fun _ => rfl) z L (by rw [sgnWith_nodeOf]; exact hz)

theorem bounded_sound_with (assign : Use R → Node R pos)
    (base : ∀ u, (assign u).1 = pt R pos u) (h : Realizes (sgnWith R pos assign)) : Orig R pos := by
  obtain ⟨z,L,hz⟩ := h
  have tested := base_crossings_with R pos assign base z L hz
  -- read the original specification
  obtain ⟨L', hL'⟩ := spec_sound R pos (fun v => z (.inl (.inl v)))
    (fun i => z (.inl (.inr (i, 0)))) (fun i => z (.inl (.inr (i, 1))))
    (fun i => z (.inl (.inr (i, 2)))) (fun i => z (.inl (.inr (i, 3))))
    (fun i => tested (.inl i))
    (fun i v hv => by
      have := tested (.inr ⟨(i, v), hv⟩)
      cases e : pos i v <;> simpa [pt, e] using this)
  exact ⟨_, L', hL'⟩

theorem bounded_sound (h : Realizes (sgn R pos)) : Orig R pos :=
  bounded_sound_with R pos (nodeOf R pos) (fun _ => rfl) (by rw [sgnWith_nodeOf]; exact h)

end MRCN.Incidence.Bounded
