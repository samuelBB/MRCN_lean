import MRCN.Degeneracy
import MRCN.StraightCuts
set_option autoImplicit false
noncomputable section
namespace MRCN.Split
open Finset
variable {V I : Type} [Fintype I] (G : I → Pair V)
theorem independent_cap : independent G ≤ choose2 (Fintype.card I) := by
  unfold choose2
  rw [← all_pairs]
  exact Nat.div_le_div_right (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mono (fun (e : separate (G i) (G j)) h => e.1 (congrArg (fun t => (G t).1) h)))

namespace Band
variable {s : ℕ} (hs : 3 ≤ s) (p q : V) (d : ℕ) (M : Model (Nodes V s s))

theorem separator [Fintype V] (hd : d ≤ 1) :
    let t := 3*s-1
    let f := Fintype.card I
    let v := opt M (graph hs G p q d)
    3*(choose2 t + t*mc G) + 2 ≤ 3*v + 10*t ∧
    v ≤ choose2 t + t*mc G + choose2 f + 2*(f+t) + 1 := by
  dsimp only
  have a := cubic_score G M (bridge hs p q d) hs
  dsimp only at a
  rw [Fintype.card_option,Fintype.card_fin] at a
  have r : choose2 (d+1) ≤ 1 := by
    rcases (show d = 0 ∨ d = 1 by omega) with rfl|rfl <;> decide
  have b := independent_cap G
  have c := Nat.mul_le_mul_right (Fintype.card I + (3*s-1)) (show d+1 ≤ 2 by omega)
  unfold graph
  omega

theorem structure_both (g : Graph.Simple G) (a : linked G) (h : endsOnly G p q) :
    (Graph.Simple (graph hs G p q 1) ∧ linked (graph hs G p q 1) ∧
      ∀ x, degree (graph hs G p q 1) x = 3) ∧
    (Graph.Simple (graph hs G p q 0) ∧ linked (graph hs G p q 0) ∧
      endsOnly (graph hs G p q 0) (.inl q) (right hs) ∧ degTwo (graph hs G p q 0)) :=
  ⟨⟨simple hs G p q 1 le_rfl g,connected hs G p q 1 a,full hs G p q h⟩,
    ⟨simple hs G p q 0 (by decide) g,connected hs G p q 0 a,one hs G p q h,
      sparse G hs p q a h⟩⟩
end Band
end MRCN.Split
