import MRCN.PseudolinearNP
import MRCN.ETRPackage

/-! # Existential sentences as bit lists

Formulas are written in prefix notation as lists of numbers. The notation can
be read back uniquely, so satisfiability becomes a language of bit strings.
The straight threshold of a listed graph is expressed by a formula whose
variables are numbered by positions in the edge list. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.ETR

namespace Poly
def code : Poly → List ℕ
  | var n => [0, n]
  | const c => [1, c.toNat, (-c).toNat]
  | add p q => 2 :: (p.code ++ q.code)
  | sub p q => 3 :: (p.code ++ q.code)
  | mul p q => 4 :: (p.code ++ q.code)

theorem code_unique (p q : Poly) (r s : List ℕ) (h : p.code ++ r = q.code ++ s) : p = q ∧ r = s := by
  induction p generalizing q r s with
  | var n => cases q <;> simp [code] at h ⊢; exact h
  | const c =>
    cases q <;> simp [code] at h ⊢
    exact ⟨by omega, h.2.2⟩
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb =>
    cases q <;> simp only [code, List.cons_append, List.nil_append, List.cons.injEq, List.append_assoc,
      Nat.reduceEqDiff, false_and, true_and] at h ⊢
    obtain ⟨rfl, h1⟩ := iha _ _ _ h
    obtain ⟨rfl, h2⟩ := ihb _ _ _ h1
    exact ⟨rfl, h2⟩
end Poly

namespace Form
def code : Form → List ℕ
  | eq p => 5 :: p.code
  | lt p => 6 :: p.code
  | le p => 7 :: p.code
  | and φ ψ => 8 :: (φ.code ++ ψ.code)
  | or φ ψ => 9 :: (φ.code ++ ψ.code)
  | top => [10]

theorem code_unique (φ ψ : Form) (r s : List ℕ) (h : φ.code ++ r = ψ.code ++ s) : φ = ψ ∧ r = s := by
  induction φ generalizing ψ r s with
  | eq p | lt p | le p =>
    cases ψ <;> simp only [code, List.cons_append, List.nil_append, List.cons.injEq, Nat.reduceEqDiff,
      false_and, true_and] at h ⊢
    obtain ⟨rfl, h1⟩ := Poly.code_unique _ _ _ _ h
    exact ⟨rfl, h1⟩
  | and a b iha ihb | or a b iha ihb =>
    cases ψ <;> simp only [code, List.cons_append, List.nil_append, List.cons.injEq, List.append_assoc,
      Nat.reduceEqDiff, false_and, true_and] at h ⊢
    obtain ⟨rfl, h1⟩ := iha _ _ _ h
    obtain ⟨rfl, h2⟩ := ihb _ _ _ h1
    exact ⟨rfl, h2⟩
  | top => cases ψ <;> simp [code] at h ⊢; exact h

theorem code_injective : Function.Injective code := fun φ ψ h =>
  (code_unique φ ψ [] [] (by simpa using h)).1

theorem code_all (φs : List Form) : (all φs).code = (φs.flatMap fun φ => 8 :: φ.code) ++ [10] := by
  induction φs with
  | nil => rfl
  | cons φ φs ih => simp [all, code, ih]
end Form

theorem Poly.code_sum (ps : List Poly) : (sum ps).code = (ps.flatMap fun p => 2 :: p.code) ++ [1, 0, 0] := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [sum, code, ih]

/-- Written existential sentences. -/
def bits (φ : Form) : List Bool := Incidence.Wiring.encodeFields φ.code

theorem bits_injective : Function.Injective bits := fun _ _ h => Form.code_injective (Incidence.Wiring.fields_injective h)

/-- True existential sentences over the reals, as a language of bit strings. -/
def etrLanguage (y : List Bool) : Prop := ∃ φ, y = bits φ ∧ Holds φ

theorem language_bits (φ : Form) : etrLanguage (bits φ) ↔ Holds φ :=
  ⟨fun ⟨_, e, h⟩ => bits_injective e ▸ h, fun h => ⟨φ, rfl, h⟩⟩

/-! ## Short vertex numbers -/

open Split DenseOut StarOut Split.Cert

/-- Position of the first end at v, or a number past all ends. -/
def place (es : List (ℕ × ℕ)) (v : ℕ) : ℕ := if v ∈ flat es then (flat es).idxOf v else (flat es).length + v

theorem place_injective (es : List (ℕ × ℕ)) : Function.Injective (place es) := by
  intro a b h
  unfold place at h
  split at h <;> split at h
  · rename_i ha hb
    have x := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)
    have y := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)
    rw [← x, ← y]; simp only [h]
  · rename_i ha _
    have := List.idxOf_lt_length_of_mem ha; omega
  · rename_i _ hb
    have := List.idxOf_lt_length_of_mem hb; omega
  · omega

def short (es : List (ℕ × ℕ)) : List (ℕ × ℕ) := es.map fun e => (place es e.1, place es e.2)

/-- The formula with short vertex numbers. -/
def shortFormula (es : List (ℕ × ℕ)) (K : ℕ) : Form := formula ⟨[], short es⟩ K

/-- The straight threshold does not depend on the vertex names. -/
theorem rename {N : ℕ} {es : List (ℕ × ℕ)} (g : Plain N es) {ρ : ℕ → ℕ} (inj : Function.Injective ρ) (K : ℕ)
    {J : Split.Encoded.Input} (hJ : J = ⟨(List.range N).map ρ, es.map fun e => (ρ e.1, ρ e.2)⟩)
    (wf : Arrangement.Serial.Wf J) :
    K ≤ Kind.straight.best (table N es g.1) ↔
      (K : ℝ) ≤ Split.opt Split.straight (Arrangement.Serial.graph J wf) := by
  subst hJ
  let J : Split.Encoded.Input := ⟨(List.range N).map ρ, es.map fun e => (ρ e.1, ρ e.2)⟩
  have mem (v : Fin N) : ρ v ∈ J.vertices.toFinset :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.mem_range.mpr v.isLt, rfl⟩)
  let V : Fin N ≃ {x // x ∈ J.vertices.toFinset} := Equiv.ofBijective (fun v => ⟨ρ v, mem v⟩) (by
    constructor
    · intro a b h
      exact Fin.ext (inj (congrArg Subtype.val h))
    · rintro ⟨x, hx⟩
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      exact ⟨⟨v, List.mem_range.mp hv⟩, rfl⟩)
  let M : Numbering (table N es g.1) (Arrangement.Serial.graph J wf) :=
    ⟨V, finCongr (by simp [J]), fun i => Prod.ext (Subtype.ext (by
      simp [Arrangement.Serial.graph, J, table, V])) (Subtype.ext (by
      simp [Arrangement.Serial.graph, J, table, V]))⟩
  rw [best_eq M .straight, ← Nat.cast_le (α := ℝ)]
  rfl

theorem short_correct {N : ℕ} {es : List (ℕ × ℕ)} (g : Plain N es) (K : ℕ) :
    K ≤ Kind.straight.best (table N es g.1) ↔ Holds (shortFormula es K) := by
  have wf : Arrangement.Serial.Wf ⟨(List.range N).map (place es), short es⟩ := by
    intro e he
    obtain ⟨e, m, rfl⟩ := List.mem_map.mp he
    exact ⟨List.mem_map.mpr ⟨_, List.mem_range.mpr (g.1 e m).1, rfl⟩,
      List.mem_map.mpr ⟨_, List.mem_range.mpr (g.1 e m).2, rfl⟩⟩
  exact (rename g (place_injective es) K rfl wf).trans (member _ wf K)

/-- The two descriptions of the straight threshold language agree. -/
theorem straight_language (y : List Bool) : crossLanguage .straight y ↔ plainLanguage y := by
  have key {N : ℕ} {es : List (ℕ × ℕ)} (g : Plain N es) (K : ℕ) :
      K ≤ Kind.straight.best (table N es g.1) ↔ MRCN (⟨List.range N, es⟩, K) := by
    have wf : Arrangement.Serial.Wf ⟨List.range N, es⟩ := fun e he =>
      ⟨List.mem_range.mpr (g.1 e he).1, List.mem_range.mpr (g.1 e he).2⟩
    exact (rename g (ρ := id) Function.injective_id K (by simp) wf).trans ⟨fun h => ⟨wf, h⟩, fun ⟨_, h⟩ => h⟩
  constructor
  · rintro ⟨N, K, es, g, e, le⟩
    exact ⟨N, K, es, e, g, (key g K).mp le⟩
  · rintro ⟨N, K, es, e, g, le⟩
    exact ⟨N, K, es, g, e, (key g K).mpr le⟩

/-- Large thresholds can be capped. -/
theorem cap_iff {N : ℕ} {es : List (ℕ × ℕ)} (g : Plain N es) (K : ℕ) :
    K ≤ Kind.straight.best (table N es g.1) ↔
      min K (es.length*es.length+1) ≤ Kind.straight.best (table N es g.1) := by
  have b : Kind.straight.best (table N es g.1) ≤ choose2 es.length := by
    have := opt_le_choose Split.straight (table N es g.1)
    rwa [Fintype.card_fin] at this
  have c : choose2 es.length ≤ es.length*es.length :=
    (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  omega
end MRCN.ETR
