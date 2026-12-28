import MRCN.CellTopes
import MRCN.Proper

set_option autoImplicit false
set_option maxHeartbeats 600000
namespace MRCN.Arrangement
open Finset
variable {I V : Type}

/-- An executable row flip. The two distinguished cells remain in the table. -/
def normalize (s : V → I → Bool) (p : V) (v : V) (i : I) := s v i == s p i

theorem normalized_top (s : V → I → Bool) (p : V) (i : I) :
    normalize s p p i = true := by simp [normalize]

theorem normalized_bottom {s : V → I → Bool} {p m : V} (opp : ∀ i, s m i = !s p i) (i : I) :
    normalize s p m i = false := by simp [normalize,opp]

def flip (b : Bool) (f : Form) : Form :=
  if b then f else ⟨-f.a,-f.b,-f.c⟩

theorem flip_strict (f : Form) (x : Pt) (a b : Bool) :
    Strict (a == b) ((flip b f).val x) ↔ Strict a (f.val x) := by
  have e : (flip false f).val x = -f.val x := by simp [flip,Form.val]; ring
  cases b
  · rw [e]
    cases a <;> simp [Strict]
  · simp [flip]

theorem normalization (s : V → I → Bool) (p : V) :
    (∃ F, fits (normalize s p) F) ↔ ∃ F, fits s F := by
  constructor
  · rintro ⟨L,z,h⟩
    refine ⟨fun i => flip (s p i) (L i),z,fun v i => ?_⟩
    have a := (flip_strict (L i) (z v) (normalize s p v i) (s p i)).mpr (h v i)
    cases b : s p i <;> simpa [normalize,b] using a
  · rintro ⟨L,z,h⟩
    exact ⟨fun i => flip (s p i) (L i),z,fun v i => (flip_strict _ _ _ _).mpr (h v i)⟩

noncomputable section
variable [Fintype V] [Fintype I]

def width (I V : Type) [Fintype I] [Fintype V] := 2*(Fintype.card I*(Fintype.card V+2))+1

def rows (s : V → I → Bool) (p : V) (i : I) : Row (V ⊕ Bool) where
  k := width I V
  A _ := (0,0)
  B _ := (0,0)
  R := univ
  pos := Sum.elim (fun v => normalize s p v i) id

theorem sizes (s : V → I → Bool) (p : V) :
    let n := Fintype.card I
    let m := Fintype.card V
    let q := 2*(n*(m+2))+3
    Fintype.card (Graph.Vertex (rows s p)) = m+2+n*(2*q) ∧
    Fintype.card (Graph.Label (rows s p)) = n*q^2 + (2*(n*(m+2))+1) := by
  dsimp only
  rw [Graph.vertex_size,Graph.edge_size]
  simp only [rows,width,Fintype.card_sum,Fintype.card_bool,card_univ,sum_const,smul_eq_mul]
  exact ⟨trivial,by ring⟩

theorem poles {s : V → I → Bool} {p m : V} (opp : ∀ i, s m i = !s p i) :
    (∃ z, Realizes (rows s p) z) ↔ ∃ F, fits s F := by
  rw [← normalization s p]
  constructor
  · rintro ⟨z,L,h⟩
    exact ⟨L,fun v => z (.inl v),fun v i => h i (.inl v) (mem_univ _)⟩
  · rintro ⟨L,z,h⟩
    refine ⟨Sum.elim z (fun b => if b then z p else z m),L,?_⟩
    rintro i (v|b) _
    · exact h v i
    · cases b
      · have g := h m i
        rw [normalized_bottom opp] at g
        exact g
      · have g := h p i
        rw [normalized_top] at g
        exact g

/-- A finite reduction directly from the full marked homogeneous sign system. -/
theorem graph_iff [Nonempty I] {s : V → I → Bool} {p m : V} (h : Complete s)
    (opp : ∀ i, s m i = !s p i) :
    Graph.Simple (Graph.ends (rows s p) (.inr true) (.inr false)) ∧
    ((∃ F, homogeneous F = topes (patterns s)) ↔
      ∃ d : Graph.Vertex (rows s p) → Pt, Graph.gp d ∧
        target (rows s p) ≤ Graph.properCount (rows s p) (.inr true) (.inr false) d) := by
  have valid : ∀ i, Valid (rows s p i) (.inr true) (.inr false) := by
    intro i
    simp [Valid,rows]
  have eq : ∀ i, ((rows s p i).k : ℝ) = 2*readers (rows s p) + 1 := by
    intro i
    simp [rows,width,readers,mul_add]
  obtain ⟨simple,enc⟩ := Graph.encoding _ _ _ valid eq
  refine ⟨simple,?_⟩
  rw [← enc,poles opp]
  exact exists_congr (fun F => (h.projective F).symm)

end
end MRCN.Arrangement
