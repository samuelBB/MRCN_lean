import MRCN.UniformMargin
import MRCN.Weighted

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace MRCN.WeightedBounded
open Weighted Record Finset
open scoped Classical
variable {I V : Type} [Fintype I] [Fintype V]

/-- Extract backed lines from a drawing in which every transformed row passes. -/
theorem decoded_of_seen (D : Source.Raw I V)
    (d : Node (Incidence.Bounded.Row D.used D.pos) (Incidence.Bounded.Wit D.used D.pos) → Pt)
    (passes : ∀ i, seen (rows D.used D.pos) d i)
    (bits : ℕ) (grid : Grid d bits) :
    Nonempty (Decoded (Source.rawSheet D) ((2:ℝ)^bits) (fun _ => false)) := by
  let W := rows D.used D.pos
  have H (i) : Source.Genuine (support d i) ∧
      ∀ v s, Incidence.Bounded.sgn D.used D.pos i v = some s →
        Strict s ((support d i).val (z d v)) := by
    obtain ⟨g,sign⟩ := exact_read W d (passes i)
    refine ⟨g,fun v s e => ?_⟩
    have hv : v ∈ (W i).R := mem_filter.mpr ⟨mem_univ _,by simp [e]⟩
    have ss := sign v hv
    cases s <;> simpa [W,rows,e,Strict] using ss
  have test := Incidence.Bounded.base_crossings D.used D.pos (z d) (support d) H
  let Z := fun v : V => z d (.inl (.inl v))
  let A := fun i : I => z d (.inl (.inr (i,0)))
  let B := fun i : I => z d (.inl (.inr (i,1)))
  let Pp := fun i : I => z d (.inl (.inr (i,2)))
  let Pm := fun i : I => z d (.inl (.inr (i,3)))
  have line (i : I) : Cross (A i) (B i) (Pp i) (Pm i) := test (.inl i)
  refine ⟨⟨fun i => Incidence.lineForm (A i) (B i) (Pp i),Z,?_,?_⟩⟩
  · intro i _
    have small (v : Incidence.Bounded.Wit D.used D.pos) : Cells.Small ((2:ℝ)^bits) (z d v) :=
      rational_point (grid (.inl v)).1 (grid (.inl v)).2
    refine Cells.backing (small (.inl (.inr (i,0)))) (small (.inl (.inr (i,1)))) (fun x => ?_)
    change det (A i) (B i) x = 0 ↔ (Incidence.lineForm (A i) (B i) (Pp i)).val x = 0
    rw [Incidence.lineForm_val,mul_eq_zero]
    simp [Incidence.det_ne_of_cross (line i)]
  · intro i _ v b hv
    rcases hv with ⟨mem, rfl⟩
    have hit : Cross (A i) (B i) (Z v) (if D.pos i v then Pm i else Pp i) := by
      have ht := test (.inr ⟨(i,v),mem⟩)
      cases e : D.pos i v <;> simpa [Incidence.Bounded.pt,A,B,Z,Pm,Pp,e] using ht
    exact (Incidence.read_line (line i) _ hit).2.2

/-- At the uniform-weight threshold every transformed row is read in place.
The original supports join two actual base witnesses, so no coordinate
estimates for auxiliary intersections are needed at this stage. -/
theorem decoded (D : Source.Raw I V)
    (d : Node (Incidence.Bounded.Row D.used D.pos) (Incidence.Bounded.Wit D.used D.pos) → Pt)
    (high : reference (rows D.used D.pos) (wt D.used D.pos) ≤
      Weighted.score (graph (rows D.used D.pos)) (weights (rows D.used D.pos) (wt D.used D.pos)) d)
    (bits : ℕ) (grid : Grid d bits) :
    Nonempty (Decoded (Source.rawSheet D) ((2:ℝ)^bits) (fun _ => false)) := by
  let W := rows D.used D.pos
  let w := wt D.used D.pos
  have passes (i) : seen W d i := by
    by_contra bad
    have q := summand _ (charge_nn W w d) (mem_univ i)
    have f : charge W w d i = (w i:ℝ) := if_neg bad
    have big : mass (rate W)^2 < (w i:ℝ) := uniform_ok W
    linarith only [q,high,f,big,deficit W w d]
  exact decoded_of_seen D d passes bits grid

private theorem empty_loss (h : ℕ) : Bypass.loss h (fun _ => false) = 0 := by
  have q (n : ℕ) : Bypass.charge n (fun _ _ => 0) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [Bypass.charge,ih]
  exact q h

theorem grid_at_threshold (D : Source.Raw I V) {h : ℕ} (layout : Layout (Source.rawSheet D) h)
    (d : Node (Incidence.Bounded.Row D.used D.pos) (Incidence.Bounded.Wit D.used D.pos) → Pt)
    (high : reference (rows D.used D.pos) (wt D.used D.pos) ≤
      Weighted.score (graph (rows D.used D.pos)) (weights (rows D.used D.pos) (wt D.used D.pos)) d)
    (bits : ℕ) (grid : Grid d bits) : 2^(2^h) < 22+48*bits := by
  have positive : (0:ℕ) < 2^h := by positivity
  obtain ⟨backing⟩ := decoded D d high bits grid
  simpa [empty_loss] using Cells.program_bits bits (assemble layout backing)
    (by rw [empty_loss]; exact positive)

private theorem graph_size {D : Source.Raw I V} {h : ℕ} (sz : Source.LinearSize D h) :
    let N := Fintype.card (Node (Incidence.Bounded.Row D.used D.pos) (Incidence.Bounded.Wit D.used D.pos))
    2^h ≤ N ∧ N ≤ 2210000*2^h := by
  dsimp only
  rw [card_vertices]
  have lo : 2^h ≤ Fintype.card I := by exact_mod_cast sz.rows
  have hi : Fintype.card I ≤ 10000*2^h := by exact_mod_cast sz.upper
  have labels : Fintype.card V ≤ 10000*2^h := by exact_mod_cast sz.labels
  have γ : (∑ i, (D.used i).card) ≤ 10000*2^h := by
    have he : (∑ i, ((D.used i).card:ℝ)) ≤ 10000*(2:ℝ)^h := by
      apply le_trans _ sz.signs
      exact sum_le_sum (fun _ _ => le_add_of_nonneg_right (by norm_num))
    exact_mod_cast he
  omega

omit [Fintype I] [Fintype V] in
private theorem absorb_constants {e b : ℕ} (lo : 14 ≤ e) (h : 2^e < 22+48*b) :
    2^(e-7) ≤ b := by
  have eq : e = (e-7)+7 := by omega
  rw [eq,pow_add] at h
  have p : 0 < (2:ℕ)^(e-7) := by positivity
  omega

/-- The exact-optimum coordinate conclusion of C.3 for the gadget of Proposition C.1.
The quantified bound on the graph order gives unbounded orders. -/
def PrecisionWitness (bound : ℕ) : Prop :=
    ∃ (X E : Type) (_ : Fintype X) (_ : Fintype E) (G : E → X × X) (w : E → ℕ),
      let N := Fintype.card X
      Graph.Simple G ∧ bound < N ∧ (∀ x, Split.degree G x ≤ 18) ∧
      ∃ (W k : ℕ) (K : ℝ) (d₀ : X → Pt),
        W ≤ 2601*N^2+1 ∧ (∀ e, 0 < w e ∧ (w e = W ∨ w e ≤ 13)) ∧
        N ≤ 4420000*k ∧ Graph.gp d₀ ∧ K ≤ Weighted.score G w d₀ ∧
        ∀ (d : X → Pt) bits, Grid d bits → K ≤ Weighted.score G w d → 2^k ≤ bits

/-- The same threshold and a relative guarantee for the very same graph,
with a single common core weight. -/
def RelativeWitness (bound : ℕ) : Prop :=
    ∃ (X E : Type) (_ : Fintype X) (_ : Fintype E) (G : E → X × X) (w : E → ℕ),
      let N := Fintype.card X
      Graph.Simple G ∧ bound < N ∧ (∀ x, Split.degree G x ≤ 18) ∧
      ∃ (W k : ℕ) (K : ℝ) (d₀ : X → Pt),
        W ≤ 2601*N^2+1 ∧ (∀ e, 0 < w e ∧ (w e = W ∨ w e ≤ 13)) ∧
        N ≤ 4420000*k ∧ Graph.gp d₀ ∧ K ≤ Weighted.score G w d₀ ∧
        (∀ (d : X → Pt) bits, Grid d bits → K ≤ Weighted.score G w d → 2^k ≤ bits) ∧
        ∀ δ : ℝ, 0 ≤ δ → 10408*δ*(N:ℝ)^4 ≤ 1 →
          ∀ (d : X → Pt) bits, Grid d bits →
            (1-δ)*Weighted.score G w d₀ ≤ Weighted.score G w d → 2^k ≤ bits

private theorem precision_of_source (D : Source.Raw I V) {h bound : ℕ}
    (sz : Source.LinearSize D h) (layout : Layout (Source.rawSheet D) h)
    (fit : Incidence.Bounded.Orig D.used D.pos) (big : 16 ≤ (2:ℕ)^h)
    (out : bound < (2:ℕ)^h) : RelativeWitness bound := by
  let W := rows D.used D.pos
  let X := Weighted.Node (Incidence.Bounded.Row D.used D.pos) (Incidence.Bounded.Wit D.used D.pos)
  let G := graph W
  let w := weights W (wt D.used D.pos)
  obtain ⟨simple,positive,degree,weight,feeBound,_,_⟩ := weighted_bounded D.used D.pos
  obtain ⟨d₀,gp,att⟩ := (threshold_iff D.used D.pos).mpr fit
  obtain ⟨lo,hi⟩ := graph_size sz
  refine ⟨X,Label W,inferInstance,inferInstance,G,w,simple,out.trans_le lo,degree,
    fee D.used D.pos,2^h-7,reference W (wt D.used D.pos),d₀,feeBound,
    fun e => ⟨positive e,weight e⟩,?_,gp,att,?_,?_⟩
  · dsimp only [X]
    omega
  · intro d bits grid score
    exact absorb_constants (by omega) (grid_at_threshold D layout d score bits grid)

  · intro δ nn tol d bits grid near
    have passes := all_seen_near D.used D.pos d₀ d att nn tol near
    obtain ⟨backing⟩ := decoded_of_seen D d passes bits grid
    have positive : (0:ℕ) < 2^h := by positivity
    apply absorb_constants (by omega)
    simpa [empty_loss] using Cells.program_bits bits (assemble layout backing)
      (by rw [empty_loss]; exact positive)

theorem precision_relative (bound : ℕ) : RelativeWitness bound := by
  let h := bound+4
  obtain ⟨S⟩ := Model.atlas h
  have big : 16 ≤ (2:ℕ)^h := Nat.pow_le_pow_right (n:=2) (by decide) (show 4 ≤ h by unfold h; omega)
  have out : bound < (2:ℕ)^h := (show bound < h by unfold h; omega).trans Nat.lt_two_pow_self
  exact precision_of_source (Slots.data S) (Slots.small S) (Slots.layout S) (Slots.realized S) big out

theorem precision (bound : ℕ) : PrecisionWitness bound := by
  obtain ⟨X,E,x,e,G,w,s,b,d,W,k,K,d₀,cap,weights,size,gp,att,hard,_⟩ := precision_relative bound
  exact ⟨X,E,x,e,G,w,s,b,d,W,k,K,d₀,cap,weights,size,gp,att,hard⟩

end MRCN.WeightedBounded
