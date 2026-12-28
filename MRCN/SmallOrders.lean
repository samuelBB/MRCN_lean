import MRCN.BlockCuts
import Mathlib.Data.Finset.Sort
set_option autoImplicit false
noncomputable section
namespace MRCN.Split
open Finset Lattice
open scoped Classical

variable {X I : Type}

private theorem curve_sign {r : X → ℕ} {d : X → Pt} (g : curve r d)
    (inj : Function.Injective r) (a b c : X) :
    0 < det (d a) (d b) (d c) ↔
      (r a < r b ∧ r b < r c) ∨ (r b < r c ∧ r c < r a) ∨ (r c < r a ∧ r a < r b) := by
  by_cases ab : a = b
  · subst b
    simp [det,join,Form.val,mul_comm]; omega
  by_cases bc : b = c
  · subst c
    simp; omega
  by_cases ac : a = c
  · subst c
    simp; omega
  have p := inj.ne ab
  have q := inj.ne bc
  have s := inj.ne ac
  have swap (u v t : Pt) : det u t v = -det u v t := by
    rw [det_rotate,det_swap,← det_rotate]
  rcases (show (r a < r b ∧ r b < r c) ∨ (r b < r c ∧ r c < r a) ∨
      (r c < r a ∧ r a < r b) ∨ (r a < r c ∧ r c < r b) ∨
      (r b < r a ∧ r a < r c) ∨ (r c < r b ∧ r b < r a) by omega)
    with h|h|h|h|h|h
  · exact iff_of_true (g a b c h.1 h.2) (Or.inl h)
  · rw [det_rotate (d a) (d b) (d c)]
    exact iff_of_true (g b c a h.1 h.2) (Or.inr (.inl h))
  · rw [← det_rotate (d c) (d a) (d b)]
    exact iff_of_true (g c a b h.1 h.2) (Or.inr (.inr h))
  · have t := g a c b h.1 h.2
    rw [swap] at t
    exact iff_of_false (by linarith only [t]) (by omega)
  · have t := g b a c h.1 h.2
    rw [det_swap] at t
    exact iff_of_false (by linarith only [t]) (by omega)
  · have t := g c b a h.1 h.2
    rw [det_rotate (d c) (d b) (d a),det_swap (d b) (d a) (d c)] at t
    exact iff_of_false (by linarith only [t]) (by omega)

theorem geom_eq_of_curve {r : X → ℕ} {d e : X → Pt}
    (hd : curve r d) (he : curve r e) (inj : Function.Injective r) :
    geom d = geom e := by
  have pos (a b c : X) : (0 < det (d a) (d b) (d c)) ↔ 0 < det (e a) (e b) (e c) :=
    (curve_sign hd inj a b c).trans (curve_sign he inj a b c).symm
  have neg (a b c : X) : (det (d a) (d b) (d c) < 0) ↔ det (e a) (e b) (e c) < 0 := by
    have h := pos b a c
    rwa [det_swap (d b) (d a),det_swap (e b) (e a),neg_pos,neg_pos] at h
  funext x y
  apply propext
  simp only [geom,Cross,mul_neg_iff,pos,neg]

/-- A positive orientation in cyclic rank order. A repeated rank gives false
in both orientations, as needed for pairs sharing an endpoint. -/
def ccwRanks (a b c : ℕ) : Bool :=
  decide ((a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b))

def crossRanks (a b c d : ℕ) : Bool :=
  ((ccwRanks a b c && ccwRanks b a d) || (ccwRanks b a c && ccwRanks a b d)) &&
    ((ccwRanks c d a && ccwRanks d c b) || (ccwRanks d c a && ccwRanks c d b))

theorem crossRanks_iff {r : X → ℕ} {d : X → Pt} (g : curve r d)
    (inj : Function.Injective r) (a b c u : X) :
    crossRanks (r a) (r b) (r c) (r u) = true ↔ geom d (a,b) (c,u) := by
  simp only [crossRanks,Bool.and_eq_true,Bool.or_eq_true,ccwRanks,decide_eq_true_eq,
    ← curve_sign g inj,det_swap (d b) (d a),det_swap (d u) (d c),neg_pos,geom,Cross,mul_neg_iff]

private theorem rank_perm [Fintype X] (r : X → ℕ) (inj : Function.Injective r) :
    ∃ σ : Equiv.Perm X, ∀ a b, r a < r b ↔ rank (σ a) < rank (σ b) := by
  letI : LinearOrder X := LinearOrder.lift' r inj
  let e : X ≃o Fin (Fintype.card X) := (Fintype.orderIsoFinOfCardEq X rfl).symm
  let σ := e.toEquiv.trans (Fintype.equivFin X).symm
  refine ⟨σ,fun a b => ?_⟩
  change a < b ↔ rank (σ a) < rank (σ b)
  have eq (v : X) : rank (σ v) = (e v).val := by
    simp [σ,rank]
  rw [eq,eq]
  exact e.lt_iff_lt.symm

variable [Fintype I] (G : I → Pair X)

/-- Every vertex that occurs as an endpoint, with isolates omitted. -/
def endpoints : Finset X :=
  (univ.image fun i => (G i).1) ∪ (univ.image fun i => (G i).2)

theorem endpoints_card : (endpoints G).card ≤ 2 * Fintype.card I := by
  unfold endpoints
  calc
    _ ≤ (univ.image fun i => (G i).1).card + (univ.image fun i => (G i).2).card :=
      card_union_le _ _
    _ ≤ _ := by
      have p : (univ.image fun i => (G i).1).card ≤ (univ : Finset I).card := card_image_le
      have q : (univ.image fun i => (G i).2).card ≤ (univ : Finset I).card := card_image_le
      simpa [two_mul] using add_le_add p q

def endpointGraph (i : I) : Pair (endpoints G) :=
  (⟨(G i).1,mem_union_left _ (mem_image_of_mem _ (mem_univ i))⟩,
   ⟨(G i).2,mem_union_right _ (mem_image_of_mem _ (mem_univ i))⟩)

theorem endpoint_order_count :
    Fintype.card (Equiv.Perm (endpoints G)) ≤ (2 * Fintype.card I).factorial := by
  rw [Fintype.card_perm,Fintype.card_coe]
  exact Nat.factorial_le (endpoints_card G)

def orderScore (σ : Equiv.Perm (endpoints G)) : ℕ :=
  score (endpointGraph G) (geom (parabola (fun v => rank (σ v))))

theorem orderScore_rank (σ : Equiv.Perm (endpoints G)) :
    orderScore G σ = (∑ i, ∑ j,
      (crossRanks (rank (σ (endpointGraph G i).1)) (rank (σ (endpointGraph G i).2))
        (rank (σ (endpointGraph G j).1)) (rank (σ (endpointGraph G j).2))).toNat) / 2 := by
  unfold orderScore score pairs tally
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  let r (v : endpoints G) := rank (σ v)
  have h := crossRanks_iff (parabolic r) (rank_inj.comp σ.injective)
    (endpointGraph G i).1 (endpointGraph G i).2 (endpointGraph G j).1 (endpointGraph G j).2
  simp only [Prod.eta] at h
  change tick (geom (parabola r) (endpointGraph G i) (endpointGraph G j)) = _
  rw [tick,← h]
  split <;> simp_all [r]

variable [Fintype X]

/-- Place isolates after the chosen endpoint order, with distinct ranks. -/
def extendOrder (σ : Equiv.Perm (endpoints G)) (v : X) : ℕ :=
  if h : v ∈ endpoints G then rank (σ ⟨v,h⟩) else (endpoints G).card + rank v

theorem extendOrder_inj (σ : Equiv.Perm (endpoints G)) : Function.Injective (extendOrder G σ) := by
  intro a b e
  have inc (v : X) (h : v ∈ endpoints G) : extendOrder G σ v = rank (σ ⟨v,h⟩) := by
    rw [extendOrder,dif_pos h]
  have exc (v : X) (h : v ∉ endpoints G) : extendOrder G σ v = (endpoints G).card + rank v := by
    rw [extendOrder,dif_neg h]
  by_cases ha : a ∈ endpoints G <;> by_cases hb : b ∈ endpoints G
  · rw [inc a ha,inc b hb] at e
    exact congrArg Subtype.val (σ.injective (rank_inj e))
  · rw [inc a ha,exc b hb] at e
    have h := rank_lt (σ ⟨a,ha⟩)
    rw [Fintype.card_coe] at h
    omega
  · rw [exc a ha,inc b hb] at e
    have h := rank_lt (σ ⟨b,hb⟩)
    rw [Fintype.card_coe] at h
    omega
  · rw [exc a ha,exc b hb] at e
    exact rank_inj (Nat.add_left_cancel e)

theorem score_extendOrder (σ : Equiv.Perm (endpoints G)) :
    score G (geom (parabola (extendOrder G σ))) = orderScore G σ := by
  have h (v : endpoints G) : extendOrder G σ v.val = rank (σ v) := by
    simp [extendOrder,v.property]
  have edge₁ (i : I) := h (endpointGraph G i).1
  have edge₂ (i : I) := h (endpointGraph G i).2
  simp only [endpointGraph] at edge₁ edge₂
  simp only [orderScore,score,pairs,tally,geom,endpointGraph,parabola,edge₁,edge₂]

theorem orderScore_le_opt (σ : Equiv.Perm (endpoints G)) : orderScore G σ ≤ opt convex G := by
  let r := extendOrder G σ
  obtain ⟨y,gy,p,_,_,h⟩ := Sample.universal (parabola r)
  have c : curve r y := fun a b c ab bc => (p a b c).1 (parabolic r a b c ab bc)
  have b := (h I G (fun _ => 1)).1
  rw [counted,counted,score_extendOrder G σ] at b
  exact (Nat.cast_le.mp b).trans (le_opt convex G ⟨y,⟨gy,r,extendOrder_inj G σ,c⟩,rfl⟩)

theorem orderScore_attains (R : Test X) (adm : convex.adm R) :
    ∃ σ, orderScore G σ = score G R := by
  obtain ⟨d,⟨_,r,inj,hd⟩,rfl⟩ := adm
  obtain ⟨σ,hσ⟩ := rank_perm (fun v : endpoints G => r v.val) (inj.comp Subtype.val_injective)
  let q (v : endpoints G) := rank (σ v)
  have h : curve q (fun v : endpoints G => d v.val) := fun a b c ab bc =>
    hd a.val b.val c.val ((hσ a b).mpr ab) ((hσ b c).mpr bc)
  refine ⟨σ,?_⟩
  unfold orderScore
  rw [geom_eq_of_curve (parabolic q) h (rank_inj.comp σ.injective)]
  rfl

def smallScore : ℕ := univ.sup (orderScore G)

theorem smallScore_eq_opt : smallScore G = opt convex G := by
  apply le_antisymm (Finset.sup_le fun σ _ => orderScore_le_opt G σ)
  obtain ⟨R,adm,h⟩ := attained convex G
  obtain ⟨σ,k⟩ := orderScore_attains G R adm
  rw [← h,← k]
  exact Finset.le_sup (mem_univ σ)

theorem smallScore_attained :
    ∃ σ, score G (geom (parabola (extendOrder G σ))) = smallScore G := by
  obtain ⟨σ,_,h⟩ := exists_mem_eq_sup (univ : Finset (Equiv.Perm (endpoints G)))
    ⟨Equiv.refl _,mem_univ _⟩ (orderScore G)
  exact ⟨σ,(score_extendOrder G σ).trans h.symm⟩

namespace Mass

variable {Ω : Type} [Fintype Ω]

end Mass
end MRCN.Split
