import MRCN.Stage
set_option autoImplicit false
noncomputable section
namespace MRCN.Cells
open Bypass Projective Envelopes

def Live (h : ℕ) (gone : ℕ → Bool) (i : ℕ) := i ≤ last h ∧ gone i = false

/-- A realization of the retained tests. No points, incidences or
inequalities of the reconstructed arithmetic are given as inputs. -/
structure Program (H : ℝ) (h : ℕ) (gone : ℕ → Bool) where
  F : Frame H
  step : ∀ i, Live h gone i → Stage F
  edge : ∀ i j, Arc h i j → ∀ (u : Live h gone i) (v : Live h gone j),
    ∃ k, Comparator (step i u) (step j v) k

variable {H : ℝ} {h : ℕ} {gone : ℕ → Bool}

/-- Choose once for every surviving stage. Proof irrelevance ensures
all comparisons use exactly that same reading of a shared vertex. -/
theorem arithmetic (P : Program H h gone) :
    ∃ x : ℕ → ℝ, Squares h gone x ∧
    ∀ i, Live h gone i → 2 < x i ∧ Nonempty (Terminal H (x i)) := by
  classical
  obtain ⟨R⟩ := frame_exists P.F
  let read := fun i (l : Live h gone i) => Classical.choice (stage_exists R (P.step i l))
  let val := fun i => if l : Live h gone i then axis 0 R.p 1 (read i l).x else 0
  refine ⟨val,?_,?_⟩
  · intro i j e ui vj
    have ord := ordered e
    have u : Live h gone i := ⟨ord.1.le.trans ord.2,ui⟩
    have v : Live h gone j := ⟨ord.2,vj⟩
    obtain ⟨k,hk⟩ := P.edge i j e u v
    simp only [val,dif_pos u,dif_pos v]
    exact compare_readings R (read i u) (read j v) hk
  · intro i l
    simp only [val,dif_pos l]
    exact ⟨(read i l).start,terminal_exists R _ (read i l)⟩

theorem from_program (P : Program H h gone) (hl : loss h gone < 2^h) :
    ∃ (x : ℕ → ℝ) (u v : ℝ), Squares h gone x ∧ 2 < x 0 ∧
      Ratio H u ∧ Ratio H v ∧ x (last h) ≤ u*v := by
  have live : ¬(gone 0 = true ∨ gone (last h) = true) :=
    fun e => hl.not_ge (root_cost h gone e)
  obtain ⟨x,sq,g⟩ := arithmetic P
  obtain ⟨t⟩ := (g (last h) ⟨le_rfl,by grind⟩).2
  obtain ⟨u,v,hu,hv,ub⟩ := terminal_bound t
  exact ⟨x,u,v,sq,(g 0 ⟨Nat.zero_le _,by grind⟩).1,hu,hv,ub⟩

theorem program_bits (bits : ℕ) (P : Program ((2:ℝ)^bits) h gone) (hl : loss h gone < 2^h) :
    2^(2^h-2*loss h gone) < 22+48*bits := by
  obtain ⟨x,u,v,sq,start,r,s,e⟩ := from_program P hl
  obtain ⟨_,hu⟩ := ratio_bound r
  obtain ⟨nv,hv⟩ := ratio_bound s
  have ub : x (last h) ≤ (2^11*((2:ℝ)^bits)^24)^2 := by
    rw [pow_two]
    exact e.trans (mul_le_mul hu hv nv (by positivity))
  exact bit_cost x sq start hl bits _ (2^bits) ub (by positivity) le_rfl (by positivity) le_rfl

end MRCN.Cells
