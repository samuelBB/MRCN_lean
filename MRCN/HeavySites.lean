import MRCN.DenseSites
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace MRCN.Expansion.Chart
open Strip Weighted
variable {I V : Type} [Fintype I] {H : ℕ} (C : Chart I V H)
  (W : I → Row V) (skip flip : I → Bool)

def Switched := ∀ i, skip i = false → ∀ v ∈ (W i).R,
    Record.Strict (exchange (flip i) ((W i).pos v)) (C.res i v)

def off (s : Bool) : ℝ := if s then 3 else 1

include C in
theorem two : small H 2 := by
  have a : (4:ℝ) ≤ H := by exact_mod_cast C.big
  exact ⟨by norm_num,by linarith⟩

include C in
theorem offset_ok (s : Bool) : small H (off s) ∧ Z (off s) := by
  have a : (4:ℝ) ≤ H := by exact_mod_cast C.big
  cases s
  · exact ⟨⟨le_rfl,by change (1:ℝ) ≤ H;linarith⟩,1,by simp [off]⟩
  · exact ⟨⟨by norm_num [off],by change (3:ℝ) ≤ H;linarith⟩,3,by simp [off]⟩

theorem port_sign (i : I) (s : Bool) :
    Record.Strict (!s) (det (C.left i 2) (C.right i 2) (C.right i (off s))) := by
  rw [Strip.right (T:=T H) ⟨rfl,rfl⟩ rfl]
  cases s <;> simp [Record.Strict,right,off] <;> linarith [C.ht]

def guides (fit : C.Switched W skip flip) : Guides (reduced W skip) := by
  refine ⟨T H,C.ht,fun i => C.left i 2,fun i => C.right i 2,
    fun i s => C.right i (off (exchange (flip i) s)),C.witness,
    fun i => ⟨rfl,rfl⟩,fun _ _ => rfl,C.inside,fun i v => C.nz i v C.two C.two,?_,?_,
    fun _ _ ne => C.cross ne C.two C.two C.two C.two,
    fun _ _ ne s => C.cross ne C.two C.two C.two (C.offset_ok _).1⟩
  · intro i
    dsimp only
    cases flip i
    · exact mul_neg_of_pos_of_neg (C.port_sign i false) (C.port_sign i true)
    · exact mul_neg_of_neg_of_pos (C.port_sign i true) (C.port_sign i false)
  · intro i v hv
    obtain ⟨e,t⟩ := kept hv
    have a := C.sign i v C.two C.two (fit i e v t)
    have b := C.port_sign i (exchange (flip i) ((W i).pos v))
    apply Strip.traverse C.ht ⟨rfl,rfl⟩ (C.inside v) ⟨neg_le_self C.ht.le,le_rfl⟩
    change _ * det _ _ (C.right i (off (exchange (flip i) ((W i).pos v)))) < 0
    cases he : exchange (flip i) ((W i).pos v) <;> rw [he] at a b <;>
      first | exact mul_neg_of_neg_of_pos a b | exact mul_neg_of_pos_of_neg a b

theorem heavy_pre (fit : C.Switched W skip flip) (r w : I → ℕ) :
    ∃ d : Copies.X r V → Pt, (∀ u, LargeSite H (d u)) ∧
      reference W (Copies.effective r w) ≤
        Weighted.score (Copies.edges W r) (Copies.wt W r w) d + Weighted.missing W skip (Copies.effective r w) := by
  let g := C.guides W skip flip fit
  have ok (u : Node I V) : LargeSite H (drawing g u) := by
    have f (i : I) := C.sites i C.two ⟨2,by norm_num⟩
    rcases u with v|⟨i,(_|_)|s⟩
    · exact (C.witness_ok v).large
    · exact (f i).1.large
    · exact Expansion.grow (f i).1 (f i).2
    · have a := C.offset_ok (exchange (flip i) s)
      exact (C.sites i a.1 a.2).2.large
  refine ⟨Copies.repeatDraw r (drawing g),?_,?_⟩
  · rintro (v|⟨i,_⟩)
    · exact ok v
    · exact ok (.inr (i,.inl true))
  · rw [Copies.lift_score]
    exact partial_lower W skip g _
end MRCN.Expansion.Chart
