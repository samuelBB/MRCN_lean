import MRCN.OneCutCount
import MRCN.FairBits
import MRCN.CutRounding
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace MRCN.Split.OneCut
open Finset Fold Block Mass
open scoped Classical

/-! # One cut and one random order give the ratio 11/25
The hub set consists of the vertices of degree at least 7/8 of the edge count
if there is one, and otherwise of those of degree at least 1/10000 of it. -/

/-- The bound when no hub dominates. The ratio 3323/7500 is the exact value
7/15 times 0.878 plus 1/30. Write b1 and b2 for twice the numbers of independent
pairs of spokes and of light edges, y and z for the busy and other spokes, i for
the light edges, k for the largest cut and q for the expected one. -/
theorem balance {b1 b2 y z i k q n h m s C : ℝ}
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hi : 0 ≤ i) (hn : 0 ≤ n) (hm : 0 ≤ m)
    (b0 : 0 ≤ b1) (b1y : y^2 - (2*i+n)*y ≤ b1) (b2i : i^2 - 2*(m/10000)*i ≤ b2)
    (qk : 0.878*k ≤ q) (qi : q ≤ i) (k0 : 0 ≤ k) (ki : k ≤ i) (im : i ≤ m) (ym : y ≤ m)
    (upper : 2*C ≤ b1 + 2*(y+z)*k + i*k + 2*h*m)
    (lay : b1/4 + b2/4 + (y-2*n)*q/2 + z*q - i*(i-q)/6 ≤ s) :
    3323/7500*C - (3323/7500*h*m + 2*n*m + m^2/20000) ≤ s := by
  -- The weighted light loss is paid for by i²/12, plus spoke pairs once y exceeds 2i.
  have main : 0 ≤ (1/2-3323/7500)*b1/2 + i^2/12 + y*(0.439-3323/7500)*k +
      i*k*(0.878/6-3323/15000) + (1/2-3323/7500)*n*y/2 := by
    by_cases c : y ≤ 2*i
    · have p1 := mul_nonneg (sub_nonneg.mpr c) k0
      have p2 := mul_nonneg hi (sub_nonneg.mpr ki)
      have p3 := mul_nonneg hn hy
      linarith only [p1,p2,p3,b0]
    · have c' : 0 ≤ y - 2*i := by linarith
      have p1 := mul_nonneg c' (show 0 ≤ y - 2*k by linarith)
      have p2 := mul_nonneg hi (sub_nonneg.mpr ki)
      have p4 := mul_nonneg c' hy
      nlinarith only [p1,p2,p4,b1y]
  have e1 := mul_le_mul_of_nonneg_left qk hy
  have e2 := mul_le_mul_of_nonneg_left qk hz
  have e3 := mul_le_mul_of_nonneg_left qk hi
  have e4 := mul_le_mul_of_nonneg_left (qi.trans im) hn
  have e5 := mul_nonneg hz k0
  have e6 := mul_le_mul_of_nonneg_left im hm
  have e7 := mul_le_mul_of_nonneg_left ym hn
  have e8 := mul_nonneg hn hm
  linarith only [main,e1,e2,e3,e4,e5,e6,e7,e8,b2i,upper,lay]

/-- The bound when one hub meets at least 7/8 of the edges. -/
theorem dominated {b1 b2 y z i k q m s C : ℝ}
    (hz : 0 ≤ z) (hi : 0 ≤ i) (b0 : 0 ≤ b1) (b2n : 0 ≤ b2) (hy : 0 ≤ y)
    (qk : 0.878*k ≤ q) (qi : q ≤ i) (k0 : 0 ≤ k) (ik : i ≤ 2*k)
    (size : m = y + z + i) (small : 8*i ≤ m) (yi : y ≤ 2*i) (big : 1000 ≤ m)
    (upper : 2*C ≤ b1 + 2*(y+z)*k + i*k)
    (lay : b1/4 + b2/4 + (y-2)*q/2 + z*q - i*(i-q)/6 ≤ s) :
    0.45*C ≤ s := by
  have q0 : 0 ≤ q := le_trans (by positivity) qk
  have zm : 5/8*m ≤ z := by linarith
  have a1 := mul_le_mul_of_nonneg_left qk hz
  have a2 := mul_le_mul_of_nonneg_right zm k0
  have a3 := mul_le_mul_of_nonneg_left ik hi
  have a4 := mul_le_mul_of_nonneg_right small k0
  have a5 := mul_le_mul_of_nonneg_right big k0
  have a6 := mul_nonneg hy q0
  have a7 := mul_nonneg hi q0
  have a8 := mul_nonneg hi k0
  have a9 : (y+z)*k = m*k - i*k := by rw [size]; ring
  nlinarith only [a1,a2,a3,a4,a5,a6,a7,a8,a9,qi,ik,upper,lay,b0,b2n]

variable {X I Ω : Type} [Fintype I] [Fintype Ω] (G : I → Pair X) [Fintype X]

def topHubs : Finset X := univ.filter fun v => 7/8*(Fintype.card I:ℝ) ≤ deg G v
def allHubs : Finset X := univ.filter fun v => (Fintype.card I:ℝ)/10000 ≤ deg G v
def hubs : Finset X := if (topHubs G).Nonempty then topHubs G else allHubs G

theorem deg_total (S : Finset X) : ∑ v ∈ S, deg G v ≤ 2*(Fintype.card I:ℝ) := by
  rw [← handshake G]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => deg_nonneg G v

/-- Averages over the seeds of the cut algorithm. -/
def seedMean {G : I → Pair X} (O : CutOracle (Ω:=Ω) G) (f : Ω → ℝ) : ℝ := ∑ ω, O.weight ω * f ω

omit [Fintype X] [Fintype I] in
theorem seedMean_mono {G : I → Pair X} (O : CutOracle (Ω:=Ω) G) {f h : Ω → ℝ} (le : ∀ ω, f ω ≤ h ω) :
    seedMean O f ≤ seedMean O h :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (le ω) (O.nonnegative ω)

omit [Fintype X] [Fintype I] in
theorem seedMean_affine {G : I → Pair X} (O : CutOracle (Ω:=Ω) G) (a b : ℝ) (f : Ω → ℝ) :
    seedMean O (fun ω => a + b*f ω) = a + b*seedMean O f := by
  unfold seedMean
  simp_rw [mul_add,mul_left_comm (O.weight _) b]
  rw [sum_add_distrib,← sum_mul,← mul_sum,O.normalized,one_mul]

/-- The one cut that the algorithm asks for. -/
def side (O : CutOracle (Ω:=Ω) G) (ω : Ω) : X → Bool :=
  O.run (outsideEdges G fun v => v ∈ hubs G) ω

def color (O : CutOracle (Ω:=Ω) G) (ω : Ω) : X → Tint := tint G (hubs G) (side G O ω)

/-- The expected score of the one block order, over the seed and the order. -/
def score1 (O : CutOracle (Ω:=Ω) G) : ℝ := seedMean O fun ω => mean (color G O ω) G

theorem layout_mean (g : Graph.Simple G) (O : CutOracle (Ω:=Ω) G) :
    ∃ k q : ℝ, (∀ s, cutSum G (hubs G) s ≤ k) ∧ 0.878*k ≤ q ∧ q ≤ lightSum G (hubs G) ∧
      0 ≤ k ∧ k ≤ lightSum G (hubs G) ∧ lightSum G (hubs G) ≤ 2*k ∧
      spokePairs G (hubs G)/4 + lightPairs G (hubs G)/4 +
        (innerSum G (hubs G) - 2*(hubs G).card)*q/2 +
        (spokeSum G (hubs G) - innerSum G (hubs G))*q -
        lightSum G (hubs G)*(lightSum G (hubs G) - q)/6 ≤ score1 G O := by
  let H := hubs G
  let E := outsideEdges G fun v => v ∈ H
  have eq (s : X → Bool) : (cut (restrictEdges G E) s:ℝ) = cutSum G H s := by
    rw [cutSum_eq]; exact cut_restrict G (fun v => v ∈ H) s
  obtain ⟨t,ht⟩ := best (restrictEdges G E)
  have count : (Fintype.card E:ℝ) = lightSum G H := by
    rw [Fintype.card_coe]
    simp only [E,outsideEdges,lightSum,lights,mark,card_filter]
    push_cast
    exact sum_congr rfl fun i _ => by congr
  refine ⟨mc (restrictEdges G E),seedMean O fun ω => cutSum G H (side G O ω),?_,?_,?_,
    Nat.cast_nonneg _,?_,?_,?_⟩
  · intro s; rw [← eq]; exact_mod_cast le_mc _ s
  · have r := O.ratio E t
    rw [ht] at r
    simpa only [eq] using r
  · have h := seedMean_mono O fun ω => cutSum_le G H (side G O ω)
    have c := seedMean_affine O (lightSum G H) 0 (fun _ => 0)
    simp only [zero_mul,add_zero] at c
    rwa [c] at h
  · rw [← ht,eq]; exact cutSum_le G H t
  · rw [← count]
    exact_mod_cast Ascent.half_cut (restrictEdges G E) (restrict_simple G g E).1
  · let a := spokePairs G H/4 + lightPairs G H/4 - lightSum G H*lightSum G H/6
    let b := (innerSum G H - 2*H.card)/2 + (spokeSum G H - innerSum G H) + lightSum G H/6
    have h := seedMean_mono O fun ω => show a + b*cutSum G H (side G O ω) ≤
        mean (color G O ω) G by
      have k := layout_cut G H g (side G O ω)
      dsimp only [a,b,color]
      linarith only [k]
    rw [seedMean_affine] at h
    dsimp only [a,b] at h
    unfold score1
    linarith only [h]

/-- The one block order against every crossing test that is not too sparse. -/
theorem ratio_margin (g : Graph.Simple G) (O : CutOracle (Ω:=Ω) G) (T : Test X) (a : Law T)
    (big : 10^13 ≤ Fintype.card I) (dense : (independent G:ℝ)/3 ≤ score G T) :
    (44022/100000:ℝ)*score G T ≤ score1 G O := by
  obtain ⟨k,q,hk,qk,qi,k0,ki,ik,lay⟩ := layout_mean G g O
  have M : (10:ℝ)^13 ≤ Fintype.card I := by exact_mod_cast big
  have C0 : (0:ℝ) ≤ score G T := Nat.cast_nonneg _
  have nn (w : I → ℝ) (h : ∀ i, 0 ≤ w i) : 0 ≤ ∑ i, w i := sum_nonneg fun i _ => h i
  have y0 : 0 ≤ innerSum G (hubs G) := nn _ fun _ => mark_nn _
  have i0 : 0 ≤ lightSum G (hubs G) := nn _ fun _ => mark_nn _
  have h0 : 0 ≤ coreSum G (hubs G) := nn _ fun _ => mark_nn _
  have yz : innerSum G (hubs G) ≤ spokeSum G (hubs G) := sum_le_sum fun i _ => inners_le G _ i
  have b10 : 0 ≤ spokePairs G (hubs G) := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (mark_nn _) (mark_nn _)) (mark_nn _)
  have b20 : 0 ≤ lightPairs G (hubs G) := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (mark_nn _) (mark_nn _)) (mark_nn _)
  have size := size_eq G (hubs G)
  have up := crossing_upper G (hubs G) T a k hk
  have low := spokePairs_lower G (hubs G) g
  have core := core_total G (hubs G) g
  have degs := hub_degrees G (hubs G)
  have inn := inner_total G (hubs G) g
  by_cases top : (topHubs G).Nonempty
  · have e : hubs G = topHubs G := if_pos top
    have each : ∀ v ∈ hubs G, 7/8*(Fintype.card I:ℝ) ≤ deg G v := by
      rw [e]; exact fun v hv => (mem_filter.mp hv).2
    have sum := sum_le_sum each
    rw [sum_const,nsmul_eq_mul] at sum
    have tot := deg_total G (hubs G)
    have pos : 1 ≤ (hubs G).card := by rw [e]; exact card_pos.mpr top
    have le2 : (hubs G).card ≤ 2 := by
      by_contra n
      have : (3:ℝ) ≤ (hubs G).card := by exact_mod_cast (show 3 ≤ (hubs G).card by omega)
      nlinarith
    have one : (hubs G).card = 1 := by
      by_contra n
      have two : (hubs G).card = 2 := by omega
      rw [two] at sum core
      push_cast at sum core
      linarith
    rw [one] at sum core inn lay
    push_cast at sum core inn lay
    have zero : coreSum G (hubs G) = 0 := by
      have nat : coreSum G (hubs G) =
          ((univ.filter fun i => (G i).1 ∈ hubs G ∧ (G i).2 ∈ hubs G).card:ℝ) := by
        simp only [coreSum,cores,mark,card_filter]; push_cast
        exact sum_congr rfl fun i _ => by congr
      rw [nat] at core ⊢
      have : 2*(univ.filter fun i => (G i).1 ∈ hubs G ∧ (G i).2 ∈ hubs G).card ≤ 1 := by
        exact_mod_cast (by linarith : 2*((univ.filter fun i => (G i).1 ∈ hubs G ∧ (G i).2 ∈ hubs G).card:ℝ) ≤ 1)
      exact_mod_cast (by omega : (univ.filter fun i => (G i).1 ∈ hubs G ∧ (G i).2 ∈ hubs G).card = 0)
    rw [zero] at size up degs
    have r := dominated (b1 := spokePairs G (hubs G)) (b2 := lightPairs G (hubs G))
      (y := innerSum G (hubs G)) (z := spokeSum G (hubs G) - innerSum G (hubs G))
      (i := lightSum G (hubs G)) (k := k) (q := q) (m := Fintype.card I) (s := score1 G O)
      (C := score G T) (by linarith) i0 b10 b20 y0 qk qi k0 ik (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith only [up]) (by linarith only [lay])
    linarith only [r,C0]
  · have e : hubs G = allHubs G := if_neg top
    have each : ∀ v ∈ hubs G, (Fintype.card I:ℝ)/10000 ≤ deg G v := by
      rw [e]; exact fun v hv => (mem_filter.mp hv).2
    have cap : ∀ v ∉ hubs G, deg G v ≤ (Fintype.card I:ℝ)/10000 := by
      rw [e]; intro v hv
      by_contra n
      exact hv (mem_filter.mpr ⟨mem_univ _,(not_le.mp n).le⟩)
    have under (v : X) : deg G v ≤ 7/8*(Fintype.card I:ℝ) := by
      by_contra n
      exact top ⟨v,mem_filter.mpr ⟨mem_univ _,(not_le.mp n).le⟩⟩
    have sum := sum_le_sum each
    rw [sum_const,nsmul_eq_mul] at sum
    have tot := deg_total G (hubs G)
    have n0 : (0:ℝ) ≤ (hubs G).card := Nat.cast_nonneg _
    have few : ((hubs G).card:ℝ) ≤ 20000 := by
      by_contra n
      have p := mul_lt_mul_of_pos_right (not_le.mp n) (show (0:ℝ) < Fintype.card I by linarith)
      linarith
    have coreBound : coreSum G (hubs G) ≤ 2/100000*(Fintype.card I:ℝ) := by
      have p := mul_le_mul few few n0 (by norm_num)
      nlinarith only [p,core,M]
    have light := lightPairs_lower G (hubs G) _ cap
    -- The squares of the degrees leave a constant fraction of independent pairs.
    have sq := square_budget G
    rw [← sum_add_sum_compl (hubs G) (fun v => deg G v * deg G v)] at sq
    have s1 := cap_sq G (hubs G) _ fun v _ => under v
    have s2 := cap_sq G (hubs G)ᶜ _ fun v hv => cap v (mem_compl.mp hv)
    have s3 := mul_le_mul_of_nonneg_left (deg_total G (hubs G)ᶜ)
      (show 0 ≤ (Fintype.card I:ℝ)/10000 by positivity)
    rw [degs] at s1
    have s4 : spokeSum G (hubs G) + 2*coreSum G (hubs G) ≤
        (Fintype.card I:ℝ) + 2/100000*(Fintype.card I:ℝ) := by linarith
    have s5 := mul_le_mul_of_nonneg_left s4 (show 0 ≤ 7/8*(Fintype.card I:ℝ) by positivity)
    have many : (2079/100000:ℝ)*(Fintype.card I:ℝ)^2 ≤ score G T := by
      linarith only [sq,s1,s2,s3,s5,dense,sq_nonneg (Fintype.card I:ℝ)]
    have r := balance (b1 := spokePairs G (hubs G)) (b2 := lightPairs G (hubs G))
      (y := innerSum G (hubs G)) (z := spokeSum G (hubs G) - innerSum G (hubs G))
      (i := lightSum G (hubs G)) (k := k) (q := q) (n := (hubs G).card) (h := coreSum G (hubs G))
      (m := Fintype.card I) (s := score1 G O) (C := score G T)
      y0 (by linarith) i0 n0 (by linarith) b10 low light qk qi k0 ki (by linarith) (by linarith)
      (by linarith only [up]) (by linarith only [lay])
    have t1 := mul_le_mul_of_nonneg_right coreBound (show 0 ≤ (Fintype.card I:ℝ) by linarith)
    have t2 := mul_le_mul_of_nonneg_right few (show 0 ≤ (Fintype.card I:ℝ) by linarith)
    have t3 := mul_le_mul_of_nonneg_right M (show 0 ≤ (Fintype.card I:ℝ) by linarith)
    linarith only [r,t1,t2,t3,many,sq_nonneg (Fintype.card I:ℝ)]

omit [Fintype Ω] in
/-- Some convex order has at least a third of the independent pairs. -/
theorem random_test (g : Graph.Simple G) :
    ∃ T : Test X, Law T ∧ (independent G:ℝ)/3 ≤ score G T := by
  obtain ⟨σ,_,h⟩ := exists_max_image (univ : Finset (Equiv.Perm X))
    (fun σ => Precision.crossings G (parabola (fun v : X => rank v) ∘ σ)) ⟨Equiv.refl _,mem_univ _⟩
  refine ⟨geom (parabola (fun v : X => rank v) ∘ σ),geom_law _,?_⟩
  rw [← counted]
  refine random_bound G g (parabolic _) rank_inj ?_
  calc
    _ ≤ ∑ _τ : Equiv.Perm X, Precision.crossings G (parabola (fun v : X => rank v) ∘ σ) :=
      sum_le_sum fun τ _ => h τ (mem_univ _)
    _ = _ := by simp

theorem ratio_uniform (g : Graph.Simple G) (O : CutOracle (Ω:=Ω) G) (T : Test X) (a : Law T)
    (big : 10^13 ≤ Fintype.card I) : (44022/100000:ℝ)*score G T ≤ score1 G O := by
  by_cases d : (independent G:ℝ)/3 ≤ score G T
  · exact ratio_margin G g O T a big d
  · obtain ⟨S,b,h⟩ := random_test G g
    have r := ratio_margin G g O S b big h
    linarith only [r,h,not_le.mp d]

/-- The score of one seed and one order. -/
def drawScore (O : CutOracle (Ω:=Ω) G) (ω : Ω) (σ : Equiv.Perm X) : ℝ :=
  Precision.crossings G (draw (color G O ω) σ)

theorem drawScore_nonneg (O : CutOracle (Ω:=Ω) G) (ω : Ω) (σ : Equiv.Perm X) :
    0 ≤ drawScore G O ω σ := by
  unfold drawScore; rw [counted]; exact Nat.cast_nonneg _

open FairBits in
/-- The order comes from fair bits. A rejected word uses a fixed order. -/
def fairScore (O : CutOracle (Ω:=Ω) G) (ω : Ω) : ℝ :=
  cappedMean (Fintype.card X).factorial
    (fun j => drawScore G O ω (shuffleOn X (choiceIndex _ j)))
    (drawScore G O ω (Equiv.refl X))

open FairBits in
theorem fairScore_lower (O : CutOracle (Ω:=Ω) G) (ω : Ω) :
    (9999/10000:ℝ)*mean (color G O ω) G ≤ fairScore G O ω := by
  have h := cappedMean_lower (Nat.factorial_pos _)
    (fun j => drawScore G O ω (shuffleOn X (choiceIndex _ j)))
    (fun _ => drawScore_nonneg G O _ _) (drawScore_nonneg G O ω (Equiv.refl X))
  rw [Equiv.sum_comp (choiceIndex (Fintype.card X))
    (fun c => drawScore G O ω (shuffleOn X c)),
    Equiv.sum_comp (shuffleOn X) (drawScore G O ω)] at h
  have e : Fintype.card (Equiv.Perm X) = (Fintype.card X).factorial := Fintype.card_perm
  unfold mean
  rw [e]
  exact h

/-- One cut and one order drawn from fair bits have expected score at least
11/25 of the count of any crossing test, once there are 10^13 edges. -/
theorem large (g : Graph.Simple G) (O : CutOracle (Ω:=Ω) G) (T : Test X) (a : Law T)
    (big : 10^13 ≤ Fintype.card I) :
    (11/25:ℝ)*score G T ≤ seedMean O (fairScore G O) := by
  have h := seedMean_mono O (fairScore_lower G O)
  have e := seedMean_affine O 0 (9999/10000:ℝ) (fun ω => mean (color G O ω) G)
  simp only [zero_add] at e
  rw [e] at h
  have r := ratio_uniform G g O T a big
  unfold score1 at r
  linarith only [h,r,Nat.cast_nonneg (α:=ℝ) (score G T)]

end MRCN.Split.OneCut
