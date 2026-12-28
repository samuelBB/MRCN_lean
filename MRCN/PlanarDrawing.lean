import MRCN.PlanarTreewidthLower
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# Straight-line planarity and level drawings (Theorem 3.7)

`StraightDrawing 𝕜 A` is a straight-line planar drawing of `A` over any ordered
field `𝕜` (for example ℚ or ℝ):
- vertices go to distinct points;
- no vertex lies on an edge's closed segment unless it is an endpoint of that edge;
- two closed edge segments that share a point are the same edge, or the point
  is a common endpoint.

`StraightPlanar 𝕜 A := Nonempty (StraightDrawing 𝕜 A)`.

`level_planar`: proper level drawings are planar.
- Every vertex gets a natural level and a natural position. A vertex is drawn
  at the point (position, level).
- Each edge runs between consecutive levels.
- No two vertices share both a level and a position.
- Within each strip between two consecutive levels, the edges do not swap
  order. If two edges start at the same lower level and one starts strictly to
  the left of the other, it also ends weakly to the left.
-/

set_option autoImplicit false
noncomputable section
namespace MRCN.Planar

section
variable (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- `Z` lies on the closed segment from `P` to `Q`. -/
def OnSeg (P Q Z : 𝕜 × 𝕜) : Prop :=
  ∃ t : 𝕜, 0 ≤ t ∧ t ≤ 1 ∧ Z.1 = P.1 + t * (Q.1 - P.1) ∧ Z.2 = P.2 + t * (Q.2 - P.2)

/-- A straight-line planar drawing. -/
structure StraightDrawing {W : Type} (A : W → W → Prop) where
  pos : W → 𝕜 × 𝕜
  inj : Function.Injective pos
  vert : ∀ u v w, A u v → OnSeg 𝕜 (pos u) (pos v) (pos w) → w = u ∨ w = v
  cross : ∀ u v u' v' z, A u v → A u' v' → OnSeg 𝕜 (pos u) (pos v) z →
    OnSeg 𝕜 (pos u') (pos v') z →
    (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') ∨
      ∃ w, z = pos w ∧ (w = u ∨ w = v) ∧ (w = u' ∨ w = v')

/-- Straight-line planarity over `𝕜`. -/
def StraightPlanar {W : Type} (A : W → W → Prop) : Prop := Nonempty (StraightDrawing 𝕜 A)

variable {𝕜}

theorem onSeg_symm {P Q Z : 𝕜 × 𝕜} (h : OnSeg 𝕜 P Q Z) : OnSeg 𝕜 Q P Z := by
  obtain ⟨t, h0, h1, e1, e2⟩ := h
  refine ⟨1 - t, by linarith, by linarith, ?_, ?_⟩
  · rw [e1]; ring
  · rw [e2]; ring

/-- Two segments, each crossing one strip between consecutive levels, meet only at
a common endpoint or along a common segment. Coordinates: the first runs from
`(a, L)` to `(b, L + 1)` and is at parameter `s`; the second likewise. -/
theorem strip_meet {a b a' b' L L' : ℕ} {s s' : 𝕜} (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (s0' : 0 ≤ s') (s1' : s' ≤ 1)
    (hx : (a : 𝕜) + s * (b - a) = a' + s' * (b' - a')) (hy : (L : 𝕜) + s = L' + s')
    (hord : L = L' → a < a' → b ≤ b') (hord' : L = L' → a' < a → b' ≤ b) :
    (L = L' ∧ a = a' ∧ b = b') ∨ (s = 0 ∧ L = L' ∧ a = a') ∨
      (s = 0 ∧ s' = 1 ∧ L = L' + 1 ∧ a = b') ∨ (s = 1 ∧ s' = 0 ∧ L' = L + 1 ∧ b = a') ∨
      (s = 1 ∧ L = L' ∧ b = b') := by
  have c1 : ((L : ℕ) : 𝕜) ≤ ((L' + 1 : ℕ) : 𝕜) := by push_cast; linarith
  have c2 : ((L' : ℕ) : 𝕜) ≤ ((L + 1 : ℕ) : 𝕜) := by push_cast; linarith
  have n1 := Nat.cast_le.mp c1
  have n2 := Nat.cast_le.mp c2
  rcases (by omega : L = L' ∨ L' = L + 1 ∨ L = L' + 1) with hL | hL | hL
  · subst hL
    have ss : s = s' := by linarith
    subst ss
    rcases lt_trichotomy a a' with hp | hp | hp
    · have hq : ((b : ℕ) : 𝕜) ≤ b' := Nat.cast_le.mpr (hord rfl hp)
      have hp' : ((a : ℕ) : 𝕜) < a' := Nat.cast_lt.mpr hp
      have s1e : s = 1 := by
        by_contra hne
        have hlt : s < 1 := lt_of_le_of_ne s1 hne
        nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 hp'), mul_nonneg s0 (sub_nonneg.2 hq)]
      subst s1e
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by exact_mod_cast (by linarith : (b : 𝕜) = b')⟩)))
    · subst hp
      by_cases s0e : s = 0
      · exact Or.inr (Or.inl ⟨s0e, rfl, rfl⟩)
      · have hm : s * ((b : 𝕜) - b') = 0 := by linarith
        rcases mul_eq_zero.mp hm with h | h
        · exact absurd h s0e
        · exact Or.inl ⟨rfl, rfl, by exact_mod_cast (by linarith : (b : 𝕜) = b')⟩
    · have hq : ((b' : ℕ) : 𝕜) ≤ b := Nat.cast_le.mpr (hord' rfl hp)
      have hp' : ((a' : ℕ) : 𝕜) < a := Nat.cast_lt.mpr hp
      have s1e : s = 1 := by
        by_contra hne
        have hlt : s < 1 := lt_of_le_of_ne s1 hne
        nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 hp'), mul_nonneg s0 (sub_nonneg.2 hq)]
      subst s1e
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by exact_mod_cast (by linarith : (b : 𝕜) = b')⟩)))
  · subst hL
    push_cast at hy
    have e1 : s = 1 := by linarith
    have e0 : s' = 0 := by linarith
    subst e1 e0
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by exact_mod_cast (by linarith : (b : 𝕜) = a')⟩)))
  · subst hL
    push_cast at hy
    have e1 : s' = 1 := by linarith
    have e0 : s = 0 := by linarith
    subst e1 e0
    exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by exact_mod_cast (by linarith : (a : 𝕜) = b')⟩))

/-- A point of a one-strip segment at a natural level is an endpoint. -/
theorem strip_vert {L l : ℕ} {s : 𝕜} (s0 : 0 ≤ s) (s1 : s ≤ 1) (hy : (l : 𝕜) = L + s) :
    (s = 0 ∧ l = L) ∨ (s = 1 ∧ l = L + 1) := by
  have c1 : ((L : ℕ) : 𝕜) ≤ ((l : ℕ) : 𝕜) := by linarith
  have c2 : ((l : ℕ) : 𝕜) ≤ ((L + 1 : ℕ) : 𝕜) := by push_cast; linarith
  have n1 := Nat.cast_le.mp c1
  have n2 := Nat.cast_le.mp c2
  rcases (by omega : l = L ∨ l = L + 1) with h | h
  · subst h
    exact Or.inl ⟨by linarith, rfl⟩
  · subst h
    push_cast at hy
    exact Or.inr ⟨by linarith, rfl⟩

/-- **Proper level drawings are planar.** -/
theorem level_planar {W ι : Type} (A : W → W → Prop) (lo hi : ι → W) (lev p : W → ℕ)
    (hA : ∀ u v, A u v → ∃ e, (u = lo e ∧ v = hi e) ∨ (u = hi e ∧ v = lo e))
    (hstep : ∀ e, lev (hi e) = lev (lo e) + 1)
    (hinj : ∀ u v, lev u = lev v → p u = p v → u = v)
    (hord : ∀ e e', lev (lo e) = lev (lo e') → p (lo e) < p (lo e') → p (hi e) ≤ p (hi e')) :
    StraightPlanar 𝕜 A := by
  let pos : W → 𝕜 × 𝕜 := fun w => ((p w : 𝕜), (lev w : 𝕜))
  have strip : ∀ e z, OnSeg 𝕜 (pos (lo e)) (pos (hi e)) z → ∃ s : 𝕜, 0 ≤ s ∧ s ≤ 1 ∧
      z.1 = p (lo e) + s * (p (hi e) - p (lo e)) ∧ z.2 = lev (lo e) + s := by
    intro e z ⟨t, h0, h1, e1, e2⟩
    have hl : (lev (hi e) : 𝕜) = lev (lo e) + 1 := by rw [hstep]; push_cast; ring
    refine ⟨t, h0, h1, e1, ?_⟩
    rw [e2]
    simp only [pos, hl]
    ring
  have orient : ∀ u v z, A u v → OnSeg 𝕜 (pos u) (pos v) z → ∃ e,
      ((u = lo e ∧ v = hi e) ∨ (u = hi e ∧ v = lo e)) ∧ OnSeg 𝕜 (pos (lo e)) (pos (hi e)) z := by
    intro u v z h hz
    obtain ⟨e, he⟩ := hA u v h
    refine ⟨e, he, ?_⟩
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hz
    · exact onSeg_symm hz
  have meet : ∀ e e' z, OnSeg 𝕜 (pos (lo e)) (pos (hi e)) z →
      OnSeg 𝕜 (pos (lo e')) (pos (hi e')) z →
      (lo e = lo e' ∧ hi e = hi e') ∨
        ∃ w, z = pos w ∧ (w = lo e ∨ w = hi e) ∧ (w = lo e' ∨ w = hi e') := by
    intro e e' z hz hz'
    obtain ⟨s, s0, s1, x1, y1⟩ := strip e z hz
    obtain ⟨s', s0', s1', x1', y1'⟩ := strip e' z hz'
    have hh := hstep e
    have hh' := hstep e'
    have ptz : ∀ w, z.1 = p w → z.2 = lev w → z = pos w := fun w a b => Prod.ext a b
    rcases strip_meet s0 s1 s0' s1' (x1.symm.trans x1') (y1.symm.trans y1')
        (fun hL hp => hord e e' hL hp) (fun hL hp => hord e' e hL.symm hp) with
      ⟨hL, ha, hb⟩ | ⟨rfl, hL, ha⟩ | ⟨rfl, rfl, hL, ha⟩ | ⟨rfl, rfl, hL, hb⟩ | ⟨rfl, hL, hb⟩
    · exact Or.inl ⟨hinj _ _ hL ha, hinj _ _ (by omega) hb⟩
    · exact Or.inr ⟨lo e, ptz _ (by simpa using x1) (by simpa using y1), Or.inl rfl,
        Or.inl (hinj _ _ hL ha)⟩
    · exact Or.inr ⟨lo e, ptz _ (by simpa using x1) (by simpa using y1), Or.inl rfl,
        Or.inr (hinj _ _ (by omega) ha)⟩
    · refine Or.inr ⟨hi e, ptz _ (by rw [x1]; ring) (by rw [y1, hh]; push_cast; ring),
        Or.inr rfl, Or.inl (hinj _ _ (by omega) hb)⟩
    · refine Or.inr ⟨hi e, ptz _ (by rw [x1]; ring) (by rw [y1, hh]; push_cast; ring),
        Or.inr rfl, Or.inr (hinj _ _ (by omega) hb)⟩
  refine ⟨⟨pos, ?_, ?_, ?_⟩⟩
  · intro u v h
    simp only [pos, Prod.mk.injEq] at h
    exact hinj u v (by exact_mod_cast h.2) (by exact_mod_cast h.1)
  · intro u v w h hw
    obtain ⟨e, he, hz⟩ := orient u v _ h hw
    obtain ⟨s, s0, s1, x1, y1⟩ := strip e _ hz
    have hh := hstep e
    have xw : ((p w : ℕ) : 𝕜) = p (lo e) + s * (p (hi e) - p (lo e)) := x1
    have hwe : w = lo e ∨ w = hi e := by
      rcases strip_vert s0 s1 y1 with ⟨rfl, hl⟩ | ⟨rfl, hl⟩
      · have : ((p w : ℕ) : 𝕜) = p (lo e) := by rw [xw]; ring
        exact Or.inl (hinj _ _ hl (by exact_mod_cast this))
      · have : ((p w : ℕ) : 𝕜) = p (hi e) := by rw [xw]; ring
        exact Or.inr (hinj _ _ (by omega) (by exact_mod_cast this))
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hwe
    · exact hwe.symm
  · intro u v u' v' z h h' hz hz'
    obtain ⟨e, he, hz⟩ := orient u v z h hz
    obtain ⟨e', he', hz'⟩ := orient u' v' z h' hz'
    rcases meet e e' z hz hz' with ⟨h1, h2⟩ | ⟨w, hzw, hw, hw'⟩
    · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
      · exact Or.inl ⟨h2, h1⟩
    · refine Or.inr (Or.inr ⟨w, hzw, ?_, ?_⟩)
      · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hw
        · exact hw.symm
      · rcases he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hw'
        · exact hw'.symm

end

/-- Pairs `(a, c)` with `a ≤ n` encode injectively as `a + c (n + 1)`. -/
theorem enc_inj {n a a' c c' : ℕ} (ha : a ≤ n) (ha' : a' ≤ n)
    (h : a + c * (n + 1) = a' + c' * (n + 1)) : a = a' := by
  have := congrArg (· % (n + 1)) h
  simp only [Nat.add_mul_mod_self_right] at this
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this

/-- The encoding is ordered by its second coordinate first. -/
theorem enc_mono {n a a' c c' : ℕ} (ha : a ≤ n) (h : c < c') :
    a + c * (n + 1) ≤ a' + c' * (n + 1) := by
  have := Nat.mul_le_mul_right (n + 1) (show c + 1 ≤ c' from h)
  rw [Nat.add_mul, one_mul] at this
  omega

namespace Red
variable {r : ℕ} (K : ℕ) (arcs : List (Fin r × Fin r)) (loop : ∀ a ∈ arcs, a.1 ≠ a.2)

/-- Drawing levels: `x` at the bottom, then `E`, `b`, `a`, `D`, and `y` on top. -/
def levV : V → ℕ
  | .x => 0
  | .E _ => 1
  | .b _ => 2
  | .a _ => 3
  | .D _ => 4
  | .y => 5

/-- Position of `a_k`: sorted by its block vertex `b_{w(k-1)}`, then by `k`. -/
def pa (k : ℕ) : ℕ :=
  match k with
  | 0 => 0
  | k + 1 => if h : k < len arcs then (k + 1) + sym arcs ⟨k, h⟩ * (len arcs + 1) else 0

/-- Horizontal positions: `D_m` is sorted by the position of its `a` vertex, then by `m`. -/
def pV : V → ℕ
  | .x => 0
  | .y => 0
  | .E m => m
  | .b q => q
  | .a k => pa arcs k
  | .D m => if h : m < na K arcs then m + pa arcs (bA K arcs ⟨m, h⟩) * (na K arcs + 1) else 0

/-- Lower and upper endpoints of each edge. -/
def loV : Edge (na K arcs) (nb r K) (len arcs) → V
  | .inl m => .D m
  | .inr (.inl m) => .a (bA K arcs m)
  | .inr (.inr (.inl _)) => .x
  | .inr (.inr (.inr (.inl m))) => .E m
  | .inr (.inr (.inr (.inr i))) => .b (sym arcs i)

def hiV : Edge (na K arcs) (nb r K) (len arcs) → V
  | .inl _ => .y
  | .inr (.inl m) => .D m
  | .inr (.inr (.inl m)) => .E m
  | .inr (.inr (.inr (.inl m))) => .b (bB r K m)
  | .inr (.inr (.inr (.inr i))) => .a (i.val + 1)

theorem eds_lohi (e : Edge (na K arcs) (nb r K) (len arcs)) :
    eds K arcs e = (loV K arcs e, hiV K arcs e) ∨ eds K arcs e = (hiV K arcs e, loV K arcs e) := by
  rcases e with m | m | m | m | i <;> simp [eds, ends, loV, hiV]

theorem lohi_valid (loop : ∀ a ∈ arcs, a.1 ≠ a.2) (e : Edge (na K arcs) (nb r K) (len arcs)) :
    Valid K arcs (loV K arcs e) ∧ Valid K arcs (hiV K arcs e) := by
  have hv := eds_valid K arcs loop e
  rcases eds_lohi K arcs e with h | h <;> rw [h] at hv
  · exact hv
  · exact hv.symm

theorem pa_le (k : ℕ) (hk : k ≤ len arcs) : ∀ k' (hk' : k' < len arcs), k' + 1 = k →
    pa arcs k = k + sym arcs ⟨k', hk'⟩ * (len arcs + 1) := by
  intro k' hk' e
  subst e
  simp [pa, hk']

theorem pa_inj {k k' : ℕ} (hk : k ≤ len arcs) (hk' : k' ≤ len arcs) (h : pa arcs k = pa arcs k') :
    k = k' := by
  rcases k with _ | k <;> rcases k' with _ | k'
  · rfl
  · simp only [pa, dif_pos (show k' < len arcs by omega)] at h
    omega
  · simp only [pa, dif_pos (show k < len arcs by omega)] at h
    omega
  · simp only [pa, dif_pos (show k < len arcs by omega), dif_pos (show k' < len arcs by omega)] at h
    exact congrArg (· + 1) (Nat.succ_injective (enc_inj (by omega) (by omega) h))

include loop in
/-- **The output graph is planar**, with a straight-line drawing over any ordered field. -/
theorem planar (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] :
    StraightPlanar 𝕜 (Adj K arcs) := by
  have hl := len_eq arcs loop
  let lo : Edge (na K arcs) (nb r K) (len arcs) → Vx K arcs :=
    fun e => ⟨loV K arcs e, (lohi_valid K arcs loop e).1⟩
  let hi : Edge (na K arcs) (nb r K) (len arcs) → Vx K arcs :=
    fun e => ⟨hiV K arcs e, (lohi_valid K arcs loop e).2⟩
  refine level_planar (Adj K arcs) lo hi (fun v => levV v.1) (fun v => pV K arcs v.1)
    ?_ ?_ ?_ ?_
  · rintro u v ⟨-, e, he | he⟩ <;> refine ⟨e, ?_⟩ <;> rcases eds_lohi K arcs e with h | h <;>
      rw [h, Prod.mk.injEq] at he
    · exact Or.inl ⟨Subtype.ext he.1.symm, Subtype.ext he.2.symm⟩
    · exact Or.inr ⟨Subtype.ext he.1.symm, Subtype.ext he.2.symm⟩
    · exact Or.inr ⟨Subtype.ext he.2.symm, Subtype.ext he.1.symm⟩
    · exact Or.inl ⟨Subtype.ext he.2.symm, Subtype.ext he.1.symm⟩
  · intro e
    rcases e with m | m | m | m | i <;> rfl
  · rintro ⟨u, hu⟩ ⟨v, hv⟩ h1 h2
    apply Subtype.ext
    simp only at h1 h2 ⊢
    rcases u with m | m | k | q | _ | _ <;> rcases v with m' | m' | k' | q' | _ | _ <;>
      simp only [levV] at h1 <;> try omega
    all_goals simp only [pV] at h2
    · have hm : m < na K arcs := hu
      have hm' : m' < na K arcs := hv
      rw [dif_pos hm, dif_pos hm'] at h2
      rw [enc_inj (by omega) (by omega) h2]
    · rw [h2]
    · have hk : k ≤ Ln arcs := hu
      have hk' : k' ≤ Ln arcs := hv
      rw [pa_inj arcs (by omega) (by omega) h2]
    · rw [h2]
    · rfl
    · rfl
  · intro e e' hL hp
    rcases e with m | m | m | m | i <;> rcases e' with m' | m' | m' | m' | i' <;>
      simp only [lo, loV, levV] at hL <;> try omega
    all_goals simp only [lo, hi, loV, hiV, pV] at hp ⊢
    · exact le_rfl
    · rw [dif_pos m.isLt, dif_pos m'.isLt]
      exact enc_mono (by have := m.isLt; omega) hp
    · exact absurd hp (lt_irrefl 0)
    · exact bB_mono r K (le_of_lt (show m < m' from hp))
    · have h1 := pa_le arcs (i.val + 1) (by omega) i.val i.isLt rfl
      have h2 := pa_le arcs (i'.val + 1) (by omega) i'.val i'.isLt rfl
      rw [h1, h2]
      exact enc_mono (by omega) hp

end Red
end MRCN.Planar
