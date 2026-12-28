import MRCN.WiringReduction

/-!
# Numbering the vertices of the bipolarized graph

For a finite sign table `s : V → I → Bool` with top cell `p`, the graph
`Graph.ends (rows s p) …` has vertices: the table cells, the two poles, and
in each row two caps of `width I V + 2` sites. Given numberings of `V` and
`I`, `vnum` lists cells first, then the poles, then the cap sites row by row.
It is a bijection onto `range N` with `N = m + 2 + 2·nI·(width I V + 2)`
(`vnum_injective`, `vnum_image`), so the graph can be written with vertex
labels `0, …, N-1`.
-/

set_option autoImplicit false
noncomputable section
namespace MRCN.Arrangement.Serial
open Finset

def bit (b : Bool) : ℕ := if b then 1 else 0

theorem bit_le (b : Bool) : bit b ≤ 1 := by cases b <;> simp [bit]

theorem bit_inj {a b : Bool} (h : bit a = bit b) : a = b := by
  cases a <;> cases b <;> simp_all [bit]

/-- Ports first (by sign), then the ordinary sites of a cap. -/
def ixNum {k : ℕ} : Ix k → ℕ
  | .inl c => bit c
  | .inr j => 2 + j.val

theorem ixNum_lt {k : ℕ} (x : Ix k) : ixNum x < k + 2 := by
  cases x with
  | inl c =>
    have := bit_le c
    simp only [ixNum]
    omega
  | inr j =>
    have := j.isLt
    simp only [ixNum]
    omega

theorem ixNum_inj {k : ℕ} {x y : Ix k} (h : ixNum x = ixNum y) : x = y := by
  cases x with
  | inl c =>
    cases y with
    | inl d =>
      simp only [ixNum] at h
      rw [bit_inj h]
    | inr j =>
      have := bit_le c
      simp only [ixNum] at h
      omega
  | inr j =>
    cases y with
    | inl d =>
      have := bit_le d
      simp only [ixNum] at h
      omega
    | inr j' =>
      simp only [ixNum] at h
      rw [Fin.ext (by omega : j.val = j'.val)]

theorem block_inj {K a a' u u' : ℕ} (hu : u < K) (hu' : u' < K) (h : a * K + u = a' * K + u') :
    a = a' ∧ u = u' := by
  have hK : 0 < K := by omega
  have d : ∀ b w, w < K → (b * K + w) / K = b ∧ (b * K + w) % K = w := fun b w hw =>
    ⟨by rw [add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hw, zero_add],
     by rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw]⟩
  obtain ⟨d1, m1⟩ := d a u hu
  obtain ⟨d2, m2⟩ := d a' u' hu'
  rw [h] at d1 m1
  exact ⟨d1.symm.trans d2, m1.symm.trans m2⟩

variable {I V : Type} [Fintype I] [Fintype V] (s : V → I → Bool) (p : V)
  {m nI : ℕ} (eV : V ≃ Fin m) (eI : I ≃ Fin nI)

/-- Cap site `x` of side `b` in row `i`, as an offset after cells and poles. -/
def site (i : I) (b : Bool) (c : ℕ) : ℕ :=
  m + 2 + (((eI i).val * 2 + bit b) * (width I V + 2) + c)

/-- Vertex numbering: table cells, then the two poles, then cap sites. -/
def vnum : Graph.Vertex (rows s p) → ℕ
  | .inl (.inl v) => (eV v).val
  | .inl (.inr b) => m + bit b
  | .inr ⟨i, b, x⟩ => site (V := V) (m := m) eI i b (ixNum x)

theorem site_lt (i : I) (b : Bool) {c : ℕ} (hc : c < width I V + 2) :
    site (V := V) (m := m) eI i b c < m + 2 + nI * 2 * (width I V + 2) := by
  have a_lt : (eI i).val * 2 + bit b < nI * 2 := by
    have := (eI i).isLt
    have := bit_le b
    omega
  have : ((eI i).val * 2 + bit b) * (width I V + 2) + c < nI * 2 * (width I V + 2) :=
    calc ((eI i).val * 2 + bit b) * (width I V + 2) + c
        < ((eI i).val * 2 + bit b) * (width I V + 2) + (width I V + 2) := by omega
      _ = ((eI i).val * 2 + bit b + 1) * (width I V + 2) := by ring
      _ ≤ nI * 2 * (width I V + 2) := Nat.mul_le_mul_right _ a_lt
  unfold site
  omega

theorem site_inj {i i' : I} {b b' : Bool} {c c' : ℕ} (hc : c < width I V + 2)
    (hc' : c' < width I V + 2)
    (h : site (V := V) (m := m) eI i b c = site (V := V) (m := m) eI i' b' c') :
    i = i' ∧ b = b' ∧ c = c' := by
  unfold site at h
  obtain ⟨h1, h2⟩ := block_inj hc hc' (Nat.add_left_cancel h)
  have := bit_le b
  have := bit_le b'
  have hi : (eI i).val = (eI i').val := by omega
  exact ⟨eI.injective (Fin.ext hi), bit_inj (by omega), h2⟩

theorem vnum_lt (x : Graph.Vertex (rows s p)) :
    vnum s p eV eI x < m + 2 + nI * 2 * (width I V + 2) := by
  rcases x with (v | b) | ⟨i, b, x⟩
  · have := (eV v).isLt
    simp only [vnum]
    omega
  · have := bit_le b
    simp only [vnum]
    omega
  · exact site_lt eI i b (ixNum_lt x)

theorem vnum_injective : Function.Injective (vnum s p eV eI) := by
  have low : ∀ (i : I) (b : Bool) (c : ℕ), m + 2 ≤ site (V := V) (m := m) eI i b c := by
    intro i b c
    unfold site
    omega
  rintro ((v | b) | ⟨i, b, x⟩) ((v' | b') | ⟨i', b', x'⟩) h
  · simp only [vnum] at h
    rw [eV.injective (Fin.ext h)]
  · have := (eV v).isLt
    simp only [vnum] at h
    omega
  · have := (eV v).isLt
    have := low i' b' (ixNum x')
    simp only [vnum] at h
    omega
  · have := (eV v').isLt
    simp only [vnum] at h
    omega
  · simp only [vnum] at h
    rw [bit_inj (by omega : bit b = bit b')]
  · have := bit_le b
    have := low i' b' (ixNum x')
    simp only [vnum] at h
    omega
  · have := (eV v').isLt
    have := low i b (ixNum x)
    simp only [vnum] at h
    omega
  · have := bit_le b'
    have := low i b (ixNum x)
    simp only [vnum] at h
    omega
  · simp only [vnum] at h
    obtain ⟨rfl, rfl, e⟩ := site_inj eI (ixNum_lt x) (ixNum_lt x') h
    rw [ixNum_inj e]

include eV eI in
theorem card_vertices :
    Fintype.card (Graph.Vertex (rows s p)) = m + 2 + nI * 2 * (width I V + 2) := by
  rw [Graph.vertex_size]
  simp only [rows, Fintype.card_sum, Fintype.card_bool, sum_const, card_univ, smul_eq_mul]
  rw [Fintype.card_congr eV, Fintype.card_congr eI, Fintype.card_fin, Fintype.card_fin]
  ring

/-- The numbering is a bijection onto `range N`. -/
theorem vnum_image :
    univ.image (vnum s p eV eI) = range (m + 2 + nI * 2 * (width I V + 2)) := by
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, -, rfl⟩ := mem_image.1 hy
    exact mem_range.2 (vnum_lt s p eV eI x)
  · rw [card_range, card_image_of_injective _ (vnum_injective s p eV eI), card_univ,
      card_vertices s p eV eI]

end MRCN.Arrangement.Serial
