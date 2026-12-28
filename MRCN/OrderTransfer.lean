import MRCN.OrderBridge
import MRCN.AllCubic

set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace MRCN.Split.Pseudolinear
open Chain Band
open scoped Classical
variable {V I Q : Type} [Fintype V] [Fintype I]

/-- External geometric inputs for an admissible family of graph drawings. -/
structure Family (G : I → Pair V) (allowed : (I → unitInterval → Q) → Prop) : Prop where
  forward : ∀ t : Turns V, t.Acyclic → Represents G allowed t
  backward : ∀ a, allowed a → Completes G a

def Best (G : I → Pair V) (allowed : (I → unitInterval → Q) → Prop) (x : ℝ) :=
  IsGreatest {z : ℝ | ∃ a, allowed a ∧ arcTotal G a (fun _ => 1) = z} x

theorem star_bounds (G : I → Pair V) (t : ℕ)
    {allowed : (I ⊕ Fin t → unitInterval → Q) → Prop}
    (a : Family (star G t) allowed) :
    ∃ x : ℕ, Best (star G t) allowed x ∧
      t*mc G ≤ x ∧ x ≤ t*mc G + independent G ∧
      (independent G < t → x / t = mc G) ∧
      ∀ {ρ h l N z : ℝ} {L : ℕ}, 0 < L → 1 ≤ N → 0 ≤ ρ →
        t = L*(independent G + 1) → ρ*x ≤ z → z ≤ x →
        (h*N ≤ mc G → ρ*h ≤ z/(t*N)) ∧ ((mc G:ℝ) ≤ l*N → z/(t*N) < l+1/(L:ℝ)) := by
  obtain ⟨lo,hi⟩ := star_interval G t abstractOrders
  refine ⟨_,characterization _ _ a.forward a.backward,lo,hi,star_recover G t abstractOrders,?_⟩
  intro ρ h l N z L hp hn pos size lb ub
  exact star_report G t abstractOrders hp hn pos size ⟨lb,ub⟩

/-- Both degree targets share the threshold. The estimate can be any real
number in the one-sided approximation interval. -/
theorem cubic (G : I → Pair V) (i : I) (g : Graph.Simple G) (cub : ∀ v, degree G v = 3)
    {k : ℕ} (hk : 1 ≤ k) {u v : ℝ} (hv : 0 ≤ v)
    (gap : (k:ℝ)*v + Fintype.card I ≤ k*u) :
    let A := build (copies G (40*k)) (first i hk)
    let m := Fintype.card (Fin (40*k) × I)
    let B := threshold k m A.size (40*k*⌊v⌋₊)
    let J := A.target hk (scale_size i k)
    (Graph.Simple (J 1) ∧ linked (J 1) ∧ ∀ x, degree (J 1) x = 3) ∧
    (Graph.Simple (J 0) ∧ linked (J 0) ∧ degTwo (J 0) ∧ ∀ x, degree (J 0) x ≤ 3) ∧
    Fintype.card (A.vertices k m) ≤ 1920*k*k*Fintype.card I ∧
    ∀ d, d ≤ 1 → Fintype.card (A.labels k m d) ≤ 960*k*k*Fintype.card I ∧
      ∀ allowed : (A.labels k m d → unitInterval → Q) → Prop, Family (J d) allowed →
      ∃ x : ℕ, Best (J d) allowed x ∧
        (u ≤ mc G → B + 6*m*m ≤ x) ∧ ((mc G:ℝ) ≤ v → x ≤ B) ∧
        ∀ z : ℝ, ratio k * x ≤ z → z ≤ x →
          (u ≤ mc G → (B:ℝ) < z) ∧ ((mc G:ℝ) ≤ v → z ≤ B) := by
  obtain ⟨one,zero,sz,targets⟩ := Chain.all_sizes G i g cub hk hv gap
  refine ⟨one,zero,sz,fun d hd => ⟨(targets d hd).1,?_⟩⟩
  intro allowed f
  exact ⟨_,characterization _ _ f.forward f.backward,(targets d hd).2 abstractOrders⟩

end MRCN.Split.Pseudolinear
