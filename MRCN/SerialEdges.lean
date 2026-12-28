import MRCN.SerialVertices

/-!
# Emitting the edges of the bipolarized graph

`edgesL` lists numbered edges from plain loops over row, cap and cell
indices, reading only a table lookup `tab c i` (the normalized sign of cell
number `c` against row `i`). Under the numbering `vnum`, an edge pair occurs
in `edgesL` exactly when it is the numbered pair of ends of some edge label
(`mem_edgesL`), and the list has exactly one entry per label (`edgesL_length`):
`nI·K² + 2nI(m+2) + 1` entries with `K = width I V + 2`. Each entry costs one
table lookup and a bounded number of arithmetic operations on numbers below
the vertex count.
-/

set_option autoImplicit false
noncomputable section
namespace MRCN.Arrangement.Serial
open Finset

variable {I V : Type} [Fintype I] [Fintype V] (s : V → I → Bool) (p : V)
  {m nI : ℕ} (eV : V ≃ Fin m) (eI : I ≃ Fin nI)

/-- Cap site number from plain indices. -/
def siteN (m w i : ℕ) (b : Bool) (c : ℕ) : ℕ := m + 2 + ((i * 2 + bit b) * (w + 2) + c)

theorem site_eq (i : I) (b : Bool) (c : ℕ) :
    site (V := V) (m := m) eI i b c = siteN m (width I V) (eI i).val b c := rfl

/-- Inverse of `ixNum` below `k + 2`. -/
def ixOf (k u : ℕ) (h : u < k + 2) : Ix k :=
  if h2 : u < 2 then .inl (decide (u = 1)) else .inr ⟨u - 2, by omega⟩

theorem ixNum_ixOf (k u : ℕ) (h : u < k + 2) : ixNum (ixOf k u h) = u := by
  unfold ixOf
  split_ifs with h2
  · simp only [ixNum, bit]
    split_ifs with h3 <;> simp_all <;> omega
  · simp only [ixNum]
    omega

/-- Normalized side of vertex number `c < m + 2` against row `i`: table
cells by lookup, then the poles. -/
def posN (tab : ℕ → ℕ → Bool) (i c : ℕ) : Bool := if c < m then tab c i else decide (c = m + 1)

def coreL : List (ℕ × ℕ) :=
  (List.range nI).flatMap fun i => (List.range (width I V + 2)).flatMap fun u =>
    (List.range (width I V + 2)).map fun v =>
      (siteN m (width I V) i true u, siteN m (width I V) i false v)

def resL (tab : ℕ → ℕ → Bool) : List (ℕ × ℕ) :=
  (List.range nI).flatMap fun i => (List.range (m + 2)).flatMap fun c =>
    [false, true].map fun a => (c, siteN m (width I V) i a (bit (posN (m := m) tab i c)))

/-- All numbered edges: core edges, the pole edge, then reader edges. -/
def edgesL (tab : ℕ → ℕ → Bool) : List (ℕ × ℕ) :=
  coreL (I := I) (V := V) (m := m) (nI := nI) ++ (m + 1, m) :: resL (I := I) (V := V) (m := m) (nI := nI) tab

/-- Numbered ends of an edge label. -/
def enum (ℓ : Graph.Label (rows s p)) : ℕ × ℕ :=
  (vnum s p eV eI (Graph.ends (rows s p) (.inr true) (.inr false) ℓ).1,
   vnum s p eV eI (Graph.ends (rows s p) (.inr true) (.inr false) ℓ).2)

/-- Cell, pole or table vertex with number `c < m + 2`. -/
def vOf (c : ℕ) : V ⊕ Bool :=
  if h : c < m then .inl (eV.symm ⟨c, h⟩) else .inr (decide (c = m + 1))

theorem vnum_vOf {c : ℕ} (hc : c < m + 2) : vnum s p eV eI (.inl (vOf eV c)) = c := by
  unfold vOf
  split_ifs with h
  · simp only [vnum, Equiv.apply_symm_apply]
  · simp only [vnum, bit]
    split_ifs with h2 <;> simp_all <;> omega

theorem vnum_lt_cells (v : V ⊕ Bool) : vnum s p eV eI (.inl v) < m + 2 := by
  rcases v with c | b
  · have := (eV c).isLt
    simp only [vnum]
    omega
  · have := bit_le b
    simp only [vnum]
    omega

variable {tab : ℕ → ℕ → Bool}
  (htab : ∀ v i, tab (eV v).val (eI i).val = normalize s p v i)

include htab in
theorem pos_vnum (i : I) (v : V ⊕ Bool) :
    posN (m := m) tab (eI i).val (vnum s p eV eI (.inl v)) =
      Sum.elim (fun c => normalize s p c i) id v := by
  rcases v with c | b
  · simp only [posN, vnum, (eV c).isLt, if_true, Sum.elim_inl]
    exact htab c i
  · cases b <;> simp [posN, vnum, bit]

include htab in
theorem mem_edgesL (e : ℕ × ℕ) :
    e ∈ edgesL (I := I) (V := V) (m := m) (nI := nI) tab ↔ ∃ ℓ, enum s p eV eI ℓ = e := by
  constructor
  · intro h
    simp only [edgesL, List.mem_append, List.mem_cons, coreL, resL, List.mem_flatMap,
      List.mem_range, List.mem_map] at h
    rcases h with ⟨i, hi, u, hu, v, hv, rfl⟩ | rfl | ⟨i, hi, c, hc, a, -, rfl⟩
    · refine ⟨.inl ⟨eI.symm ⟨i, hi⟩, ixOf _ u hu, ixOf _ v hv⟩, ?_⟩
      simp only [enum, Graph.ends, vnum, site_eq, Equiv.apply_symm_apply, ixNum_ixOf]
    · exact ⟨.inr none, by simp [enum, Graph.ends, vnum, bit]⟩
    · refine ⟨.inr (some ⟨eI.symm ⟨i, hi⟩, ⟨vOf eV c, mem_univ _⟩, a⟩), ?_⟩
      have pv := pos_vnum s p eV eI htab (eI.symm ⟨i, hi⟩) (vOf eV c)
      rw [vnum_vOf s p eV eI hc, Equiv.apply_symm_apply] at pv
      simp only [enum, Graph.ends]
      rw [vnum_vOf s p eV eI hc]
      refine Prod.ext rfl ?_
      simp only [vnum, site_eq, Equiv.apply_symm_apply, Fin.val_mk, rows, ixNum, ← pv]
  · rintro ⟨ℓ, rfl⟩
    simp only [edgesL, List.mem_append, List.mem_cons, coreL, resL, List.mem_flatMap,
      List.mem_range, List.mem_map]
    rcases ℓ with ⟨i, u, v⟩ | _ | ⟨i, ⟨v, hv⟩, a⟩
    · left
      exact ⟨(eI i).val, (eI i).isLt, ixNum u, ixNum_lt u, ixNum v, ixNum_lt v, rfl⟩
    · right
      left
      simp [enum, Graph.ends, vnum, bit]
    · right
      right
      refine ⟨(eI i).val, (eI i).isLt, vnum s p eV eI (.inl v), vnum_lt_cells s p eV eI v, a,
        by cases a <;> simp, ?_⟩
      simp only [enum, Graph.ends]
      rw [pos_vnum s p eV eI htab i v]
      refine Prod.ext rfl ?_
      simp only [vnum, site_eq, rows, ixNum]

theorem edgesL_length :
    (edgesL (I := I) (V := V) (m := m) (nI := nI) tab).length =
      nI * (width I V + 2) ^ 2 + (nI * ((m + 2) * 2) + 1) := by
  simp only [edgesL, coreL, resL, List.length_append, List.length_cons, List.length_flatMap,
    List.length_map, List.length_range, List.length_cons, List.length_nil, List.map_const',
    List.sum_replicate, smul_eq_mul]
  ring

include eV eI in
theorem card_labels :
    Fintype.card (Graph.Label (rows s p)) = nI * (width I V + 2) ^ 2 + (nI * ((m + 2) * 2) + 1) := by
  rw [Graph.edge_size]
  simp only [rows, card_univ, Fintype.card_sum, Fintype.card_bool, sum_const, smul_eq_mul]
  rw [Fintype.card_congr eV, Fintype.card_congr eI, Fintype.card_fin, Fintype.card_fin]

end MRCN.Arrangement.Serial
