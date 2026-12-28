import MRCN.GapReport
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace MRCN.Split.Chain
open Finset Band
open scoped Classical
variable {V I : Type} (G : I → Pair V)

namespace State
variable (A : State) {k m : ℕ} (hk : 1 ≤ k) (hm : 40*k ≤ m)
abbrev vertices (k m : ℕ) := Nodes A.X (blocks k m) (blocks k m)
abbrev labels (k m d : ℕ) := (A.E ⊕ Edges (blocks k m)) ⊕ Option (Fin d)
def target (d : ℕ) : A.labels k m d → Pair (A.vertices k m) :=
  graph (params hk hm).1 A.edges A.p A.q d

include hk hm in
theorem edge_bound (hf : A.size ≤ 4*m) (d : ℕ) (hd : d ≤ 1) :
    Fintype.card (A.labels k m d) ≤ 24*k*m := by
  have r := params hk hm
  simp only [labels,Fintype.card_sum,Fintype.card_option,Fintype.card_fin,Band.size r.1]
  unfold size at hf
  unfold width at r
  omega

theorem target_spec {u v c : ℕ} (hf : A.size ≤ 4*m) (gap : k*v + m ≤ k*u)
    (shift : A.val = c + (A.size-m)) (d : ℕ) (hd : d ≤ 1) (M : Model (A.vertices k m)) :
    let x := opt M (A.target hk hm d)
    let B := threshold k m A.size v
    (u ≤ c → B + 6*m*m ≤ x) ∧ (c ≤ v → x ≤ B) ∧
    ∀ z : ℝ, ratio k * x ≤ z → z ≤ x →
       (u ≤ c → (B:ℝ) < z) ∧ (c ≤ v → z ≤ B) := by
  have r := separator A.edges (params hk hm).1 A.p A.q d M hd
  exact transfer hk hm hf gap shift r.1 r.2
    (opt_cap (A.target hk hm d) M (A.edge_bound hk hm hf d hd))
end State

/-- Finite transfer from an arbitrary simple cubic source, including disconnected
sources. The graph, its two variants and the cutoff are fixed before the model
or the approximation report is chosen. -/
theorem reduction [Fintype V] [Fintype I] (i : I)
    (g : Graph.Simple G) (cub : ∀ v, degree G v = 3)
    {k u v : ℕ} (hk : 1 ≤ k) (hm : 40*k ≤ Fintype.card I)
    (gap : k*v + Fintype.card I ≤ k*u) :
    let A := build G i
    let m := Fintype.card I
    let B := threshold k m A.size v
    let J := A.target hk hm
    (Graph.Simple (J 1) ∧ linked (J 1) ∧ ∀ x, degree (J 1) x = 3) ∧
    (Graph.Simple (J 0) ∧ linked (J 0) ∧ degTwo (J 0) ∧ ∀ x, degree (J 0) x ≤ 3) ∧
    ∀ d, d ≤ 1 → Fintype.card (A.labels k m d) ≤ 24*k*m ∧
      ∀ M : Model (A.vertices k m),
      let x := opt M (J d)
      (u ≤ mc G → B + 6*m*m ≤ x) ∧ (mc G ≤ v → x ≤ B) ∧
      ∀ z : ℝ, ratio k * x ≤ z → z ≤ x →
       (u ≤ mc G → (B:ℝ) < z) ∧ (mc G ≤ v → z ≤ B) := by
  obtain ⟨a,b,_,hf,shift,_⟩ := preprocess G i g cub
  let A := build G i
  obtain ⟨r,s,t,w,z⟩ := structure_both A.edges (params hk hm).1 A.p A.q a.simple b a.ends
  refine ⟨r,⟨s,t,z,?_⟩,fun d hd => ⟨A.edge_bound hk hm hf d hd,
    A.target_spec hk hm hf gap shift d hd⟩⟩
  intro x
  have h := w x
  exact le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) h.le)
end MRCN.Split.Chain
