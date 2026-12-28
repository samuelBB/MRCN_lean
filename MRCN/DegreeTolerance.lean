import Mathlib.Data.Nat.Log
import MRCN.ForestSize
import MRCN.Prices
import MRCN.Simultaneous

/-! # Relative precision at degree 18 with varying core weights

For every lower size cutoff, exhibit one simple weighted graph above it,
one general-position reference drawing and one exponent k ≥ N/9200000.
Every grid drawing within the stated relative error of that score requires
at least 2^k bits. This includes drawings meeting the same fraction of
the optimum, since the reference is attained and δ ≤ 1. Use the explicit
forest routing, the summed price bound and local decoding after failures.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace MRCN.Branch
open Weighted Slots Record Bypass
open scoped Classical

def tolerance (N : ℕ) (δ : ℝ) :=
  0 ≤ δ ∧ 10^33 * δ * (N:ℝ)^2 * ((Nat.log 2 N:ℝ)+1)^2 ≤ 1

def DegreeWitness (bound : ℕ) : Prop :=
  ∃ (X E : Type) (_ : Fintype X) (_ : Fintype E) (G : E → X × X) (w : E → ℕ),
    let N := Fintype.card X
    Graph.Simple G ∧ bound < N ∧ (∀ x, Split.degree G x ≤ 18) ∧
    (∀ e, 0 < w e ∧ w e ≤ 10^17 * N^2) ∧
    ∃ (k : ℕ) (d₀ : X → Pt), N ≤ 9200000*k ∧ Graph.gp d₀ ∧
      ∀ δ, tolerance N δ → ∀ d bits, Grid d bits →
        (1-δ)*Weighted.score G w d₀ ≤ Weighted.score G w d → 2^k ≤ bits

private theorem scale {h N : ℕ} {δ : ℝ} (lo : 2^h ≤ N) (e : tolerance N δ) :
    affordable h 20000000 δ := by
  have a : (2:ℝ)^h ≤ N := by exact_mod_cast lo
  have b : (h:ℝ)+1 ≤ (Nat.log 2 N:ℝ)+1 := by
    exact_mod_cast Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide : 1 < 2) lo)
  have c := mul_le_mul (pow_le_pow_left₀ (by positivity) a 2)
    (pow_le_pow_left₀ (by positivity) b 2) (by positivity) (by positivity)
  refine ⟨e.1,?_⟩
  have p := e.1
  have q := mul_le_mul_of_nonneg_left c (show (0:ℝ) ≤ 10^33*δ by positivity)
  unfold reserve
  push_cast
  linarith only [e.2,q,show 0 ≤ δ*((2:ℝ)^h)^2*(h+1:ℝ)^2 by positivity]

variable {h : ℕ}

private theorem cap {J V : Type} (W : J → Row V) (bill : J → ℕ)
    (b : ∀ i, (W i).R.card ≤ 12) {n : ℕ} (lo : 2^h ≤ n)
    (e : Weighted.Label W) :
    weights W (tariff h 20000000 bill) e ≤ 10^17 * n^2 := by
  have a := Nat.pow_le_pow_left lo 2
  have p : 0 < ((2:ℕ)^h)^2 := by positivity
  rcases e with i|⟨i,(_|s)|_⟩
  · change 32 * 20000000^2 * 2^h * price h (bill i) ≤ _
    have z := Nat.mul_le_mul_left (2^h) (Weighted.price_cap h (bill i))
    rw [← sq (2^h)] at z
    rw [mul_assoc]
    omega
  · change 1 ≤ _
    omega
  · change (W i).R.card+1 ≤ _
    have := b i
    omega
  · change 1 ≤ _
    omega

private def estimates (X : Type) {J L : Type} [Fintype X] [Fintype J] [Fintype L]
    (h : ℕ) (bill : J → ℕ) (light : L → ℕ) : Prop :=
  2^h ≤ Fintype.card X ∧ Fintype.card X ≤ 2300000 * 2^h ∧
  Weighted.mass light ≤ 20000000 * (2:ℝ)^h ∧
  (∑ i, price h (bill i)) ≤ 310000 * (2^h*(h+1))

private theorem transfer {X J L : Type} {x x' : Fintype X} {j j' : Fintype J}
    {l l' : Fintype L} {bill : J → ℕ} {light : L → ℕ}
    (p : @estimates X J L x j l h bill light) :
    @estimates X J L x' j' l' h bill light := by
  rw [Subsingleton.elim x' x, Subsingleton.elim j' j, Subsingleton.elim l' l]
  exact p

private theorem from_forest {I V N : Type} [Fintype I] [Fintype V] [Fintype N]
    {R : I → Finset V} {pos : I → V → Bool}
    (F : Forest R pos N) (bill : Index R N → ℕ) (fit : Incidence.Bounded.Orig R pos)
    (decodeGrid : ∀ m, 4 * loss h m ≤ 2^h → ∀ d,
      (∀ i, m (bill i) = false → Weighted.seen F.rows d i) →
      ∀ bits, Grid d bits → 2^(2^h / 2) < 22+48*bits)
    (bounds : estimates (Weighted.Node (Index R N) (Point I V N)) h bill (rate F.rows))
    {bound : ℕ} (out : bound < 2^h) (big : 32 ≤ 2^h) : DegreeWitness bound := by
  obtain ⟨lo,hi,light,load⟩ := bounds
  let w := tariff h 20000000 bill
  have pos (i) : 0 < w i := by
    have := Bypass.positive (h:=h) (i:=bill i)
    unfold w tariff
    positivity
  obtain ⟨d₀,gp,att⟩ := F.attainable fit w
  refine ⟨Weighted.Node (Index R N) (Point I V N),Weighted.Label F.rows,inferInstance,inferInstance,graph F.rows,
    weights F.rows w,Weighted.simple _,out.trans_le lo,F.degree,
    fun e => ⟨Weighted.positive F.rows w pos e,cap F.rows bill F.row_bound lo e⟩,2^h/2-7,d₀,
    by omega,gp,?_⟩
  intro δ tol d bits grid near
  have upto : (∑ i, price h (bill i)) ≤ 20000000 * 2^h * (h+1) := by
    rw [mul_assoc]
    omega
  obtain ⟨m,budget,pass⟩ := failed_budget F.rows h 20000000 bill (by decide)
    light upto d₀ d att (scale lo tol) near
  have e := decodeGrid m budget d pass bits grid
  have eq : 2^h/2 = (2^h/2-7)+7 := by omega
  rw [eq,pow_add] at e
  have : 0 < 2^(2^h/2-7) := Nat.two_pow_pos _
  omega

set_option synthInstance.maxSize 512 in
theorem degree_tolerance (bound : ℕ) : DegreeWitness bound := by
  let h := bound + 5
  obtain ⟨A⟩ := Model.atlas h
  have costs : estimates (Vertex A) h (invoice A) (rate (network A).rows) :=
    ⟨(sizes A).1,(sizes A).2.1,light_bound A,invoice_bound A⟩
  have out : bound < 2^h := (show bound < h by unfold h; omega).trans Nat.lt_two_pow_self
  have big : 32 ≤ 2^h := le_trans (by decide : 32 ≤ 2^5)
    (Nat.pow_le_pow_right (by decide) (by unfold h; omega))
  exact from_forest (h := h) (network A) (invoice A) (realized A)
    (local_precision A (network A) (invoice A) (routed A)) (transfer costs) out big
end MRCN.Branch
