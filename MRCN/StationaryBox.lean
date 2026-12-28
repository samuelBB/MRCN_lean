import MRCN.Pivot
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace MRCN.Sample
open Finset Matrix
variable {U : Type} [Fintype U] [DecidableEq U] {z : U → ℝ} {C t B : ℝ}

theorem stationary_box (sta : Stationary z C t) (cap : 1 ≤ C) (i : U) (bp : 1 < B)
    (high : (Nat.factorial (Fintype.card (Basis U)):ℝ)*C^Fintype.card (Basis U) < B)
    (big : B*|z i|^Fintype.card (Basis U) ≤ t) : |z i| < B := by
  choose b f degb diag bound tri eq using pivot sta cap i
  let A : Pencil (Basis U) C := {
    c := fun m j => if m = j then 1 else -(f m j)
    p := fun m j => if m = j then 0 else b m
    q := fun m j => if m = j then 1-b m else 0
    rank := fun m => deg m.val
    diag := by simp
    bound := by
      intro m j
      split
      · simpa using cap
      · simpa using bound m j
    degree := by intro m j;split <;> omega
    tri := by
      intro m j e d
      by_cases r : m = j
      · exact Or.inl r
      · exact Or.inr (tri m j (by simpa [r] using e) (by simpa [r] using d)) }
  let v : Basis U → ℝ := fun m => mon z m.val
  have nz : v ≠ 0 := by
    let u : Basis U := ⟨0,(mem_powers _).mpr (by simp [deg])⟩
    intro e
    have d := congrFun e u
    simp [u,v,mon] at d
  apply A.force v nz _ bp high big
  funext m
  change (∑ j, A.mat t (z i) m j * v j) = 0
  have term (j : Basis U) :
      A.mat t (z i) m j*v j =
        (if m = j then mon z m.val*(z i)^(1-b m) else 0)
          - (f m j:ℝ)*mon z j.val*t^(b m) := by
    by_cases e : m = j
    · subst j
      simp [A,Pencil.mat,v,diag,mul_comm]
    · simp [A,Pencil.mat,v,e];ring
  simp only [term,sum_sub_distrib,sum_ite_eq,mem_univ,if_true,← sum_mul,eq,sub_self]
end MRCN.Sample
