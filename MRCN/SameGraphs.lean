import MRCN.Prototypes
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace MRCN.Template
open Slots Bypass Source Graph Band Record Size
variable {h : ℕ} (B : Bank (capacity h))

def plainGraph := ends (dense B) (spec B).p (spec B).m
def splitCount := Band.extra (spec B) h
def heavyGraph := Copies.edges (light B) (splitCount B)
def weights := Copies.wt (light B) (splitCount B) (Weighted.fee (spec B) h)

def Plain :=
  let N := Fintype.card (Vertex (dense B))
  Simple (plainGraph B) ∧ (2^h)^3 ≤ N^2 ∧ N^2 ≤ 10^16*(2^h)^3 ∧
  ∃ d₀, gp d₀ ∧ target (dense B) ≤ Precision.crossings (plainGraph B) d₀ ∧
    ∀ n : ℕ, n ≤ h → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → Tolerance h n δ →
      ∀ d, (1-δ)*Precision.crossings (plainGraph B) d₀ ≤ Precision.crossings (plainGraph B) d →
      ∀ b, Grid d b → 2^(2^n/2) < 22+48*b

def Heavy :=
  let N := Fintype.card (Copies.X (splitCount B) (Lab h))
  Simple (heavyGraph B) ∧ 2^h ≤ N ∧ N ≤ 50037*2^h ∧
  Fintype.card (Copies.E (light B) (splitCount B)) ≤ 60037*N ∧
  (∀ e, 0 < weights B e ∧ weights B e ≤ 10^12*N^2) ∧
  ∃ d₀, gp d₀ ∧ Weighted.reference (light B) (whole (spec B) h) ≤
    Weighted.score (heavyGraph B) (weights B) d₀ ∧
    ∀ n : ℕ, n ≤ h → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → Tolerance h n δ →
      ∀ d, (1-δ)*Weighted.score (heavyGraph B) (weights B) d₀ ≤
        Weighted.score (heavyGraph B) (weights B) d →
      ∀ b, Grid d b → 2^(2^n/2) < 22+48*b

theorem all_rows : Realizes (dense B) (withPoles B full) := by
  have s : Retains B full (fun _ => false) :=
    fun i j e _ => link B (show full i < full j from (ordered e).1)
  refine ⟨normal B full,fun i => (both_rows B full s i ?_).2⟩
  rcases i with a|k|⟨j,a|_⟩ <;> rfl

theorem plain_lower : Plain B := by
  let D := spec B
  have c : LinearSize D h := Slots.small (original B)
  obtain ⟨d,g,u⟩ := attainable (dense B) D.p D.m (valid D h (reversal B)) ⟨_,all_rows B⟩
  obtain ⟨lo,hi⟩ := order_band (counts c (reversal B)) c.labels
  refine ⟨simple (dense B) D.p D.m D.ne,?_,?_,d,g,u,?_⟩
  · exact_mod_cast lo
  · exact_mod_cast hi
  intro n size δ nn le tol y near b grid
  exact plain_bits c (Slots.layout (original B)) (reversal B) size nn tol y
    ((mul_le_mul_of_nonneg_left u (sub_nonneg.mpr le)).trans near) b grid

theorem heavy_lower : Heavy B := by
  let D := spec B
  have c : LinearSize D h := Slots.small (original B)
  have fit : realizable D := Slots.realized (original B)
  obtain ⟨d,g,u⟩ := Copies.attain (light B) (splitCount B) (Weighted.fee D h) fit
  obtain ⟨lo,hi,ed⟩ := Weighted.order c
  have s := sum_extra D h c.loads
  have sz := Copies.size (V:=Lab h) (splitCount B)
  have num := Copies.count (light B) (splitCount B)
  change Fintype.card (Weighted.Label (light B)) ≤ _ at ed
  change (∑ i, splitCount B i) ≤ _ at s
  refine ⟨Copies.simple _ _,?_,?_,?_,limits c,d,g,u,?_⟩
  · omega
  · omega
  · omega
  intro n size δ nn le tol y near b grid
  exact heavy_bits c fit (Slots.layout (original B)) size nn tol y
    ((mul_le_mul_of_nonneg_left u (sub_nonneg.mpr le)).trans near) b grid

def Compressed (K : ℕ) (p : Plan h) (g : ℕ → Bool) :=
  Stock B p (capacity K) ∧ (K+1)*loss h g ≤ 2*2^h*h ∧
  (∀ i, 0 < (normal B p i).val B.P ∧ (normal B p i).val B.M < 0) ∧
  ∀ i, omitRow g i = false →
    Realized (light B i) (pointAt B p) (lineAt B p i) ∧
    Realized (dense B i) (withPoles B p) (normal B p i)

/-- One bank defines both fixed graphs before choosing the accuracy band. -/
theorem fixed_graphs (h : ℕ) :
    ∃ B : Bank (capacity h), Plain B ∧ Heavy B ∧
      (∀ j, ((spec B).used (cmp j)).card ≤ 45) ∧
      ∀ K ≤ h, ∃ p g, Compressed B K p g := by
  obtain ⟨B,_,bands⟩ := reuse h
  refine ⟨B,plain_lower B,heavy_lower B,used_le (original B),?_⟩
  intro K e
  obtain ⟨p,g,b,_,s,bill⟩ := bands K e
  exact ⟨p,g,stock B p b,bill,poles_fixed B p,both_rows B p s⟩
end MRCN.Template
