import MRCN.RequestPrices

/-! # Linear size and total price of the explicit network -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 512
noncomputable section
namespace MRCN.Branch
open Slots Incidence.Bounded Finset Bypass
open scoped Classical
variable {h : ℕ}

theorem shared_bound (h : ℕ) : Fintype.card (SharedPt h) ≤ 226 := by
  let f : (Shared ⊕ Bool) ⊕ (((Fin 8 × Side) ⊕ Fin 5) × Fin 4) → SourcePt h
    | .inl (.inl a) => .inl (.inl (.inl a))
    | .inl (.inr a) => .inl (.inr a)
    | .inr (.inl a,k) => .inr (.inl a,k)
    | .inr (.inr a,k) => .inr (.inr (.inl a),k)
  unfold SharedPt
  rw [Fintype.card_subtype]
  have sub : univ.filter (fun x : SourcePt h => home x = none) ⊆ univ.image f := by
    rintro ( ((a|a)|a) | ⟨a|a|a,k⟩ ) m
    · exact mem_image.mpr ⟨.inl (.inl a),mem_univ _,rfl⟩
    · simp [home,site] at m
    · exact mem_image.mpr ⟨.inl (.inr a),mem_univ _,rfl⟩
    · exact mem_image.mpr ⟨.inr (.inl a,k),mem_univ _,rfl⟩
    · exact mem_image.mpr ⟨.inr (.inr a,k),mem_univ _,rfl⟩
    · simp [home,Slots.own] at m
  exact (card_le_card sub).trans (card_image_le.trans (by simp [Shared,Grid9,Side]))

theorem hub_count (h : ℕ) : Fintype.card (Hub h) ≤ 1808 * 2^h := by
  have b := Fintype.card_le_of_injective entry (entry_inj h)
  unfold Slots.Id at b
  rw [Fintype.card_fin] at b
  have v := vertex_count h
  simp only [Hub,Fintype.card_prod,Fintype.card_bool]
  apply (Nat.mul_le_mul_right _ (shared_bound h)).trans
  omega

variable (A : Atlas h)
private theorem sum_transfer {T : Type} {a b : Fintype T} {f : T → ℕ} {k : ℕ}
    (p : (∑ t ∈ @Finset.univ T a, f t) ≤ k) :
    (∑ t ∈ @Finset.univ T b, f t) ≤ k := by
  rw [Subsingleton.elim b a]
  exact p

private theorem checks_for (inst : Fintype (Check A)) :
    (∑ t ∈ @Finset.univ _ inst, price h (focus A t)) ≤ 10000 * (2^h*(h+1)) :=
  sum_transfer (f := fun t => price h (focus A t)) (check_sum A)

theorem invoice_bound :
    (∑ i, price h (invoice A i)) ≤ 310000 * (2^h*(h+1)) := by
  have p : (∑ u : Request A, price h (requestKey A u)) ≤ 80000 * (2^h*(h+1)) := by
    apply (sum_le_sum (s:=univ) fun u _ => request_bound A u).trans
    rw [Fintype.sum_prod_type]
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum]
    apply (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left 2 (checks_for A _))).trans
    apply le_of_eq
    ring
  have q : (∑ n : Hub h, price h (key n.2.1)) ≤ 904 * (2^h*(h+1)) := by
    simp only [Hub,Fintype.sum_prod_type,sum_const,card_univ,smul_eq_mul,
      Fintype.card_bool,← mul_sum]
    have a := place_sum h
    rw [mul_assoc 2 (2^h)] at a
    apply (Nat.mul_le_mul (shared_bound h) (Nat.mul_le_mul_left 2 a)).trans
    omega
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_sum_type,
    Fintype.sum_prod_type (f:=fun i : Check A × Six => price h (invoice A (.inr i)))]
  simp only [invoice,dest_price,sum_const,card_univ,smul_eq_mul,Fintype.card_fin,card_six,← mul_sum]
  apply (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 q) (Nat.mul_le_mul_left 3 p))
    (Nat.mul_le_mul_left 6 (checks_for A _))).trans
  omega

abbrev Vertex := Weighted.Node (Ticket A (Fork A)) (Point (Line h) (Lab h) (Fork A))

private theorem count_arith {r i v t g : ℕ} (a : r ≤ i) (b : i ≤ 10000*r) (c : v ≤ 10000*r)
    (d : t ≤ 10000*r) (e : g ≤ 1808*r) :
    let tests := i+t
    let forks := g+tests*4
    let n := v+4*i+21*forks+24*tests
    r ≤ n ∧ n ≤ 2300000*r ∧ forks*3+tests*6 ≤ 370000*r := by
  dsimp
  omega

private theorem use_card {I V : Type} [Fintype I] [Fintype V] (R : I → Finset V) :
    Fintype.card (Use R) = Fintype.card (Test R)*4 := by
  rw [Fintype.card_prod,Fintype.card_fin]

private theorem ticket_card {I V N : Type} [Fintype I] [Fintype V] [Fintype N]
    (R : I → Finset V) :
    Fintype.card (Index R N) = Fintype.card N*3 + Fintype.card (Test R)*6 := by
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,card_six]

private theorem count_forest {I V G : Type} [Fintype I] [Fintype V] [Fintype G]
    {D : Source.Raw I V} (s : Source.LinearSize D h)
    (g : Fintype.card G ≤ 1808 * 2^h) :
    let N := G ⊕ Use D.used
    let n := Fintype.card (Weighted.Node (Index D.used N) (Point I V N))
    2^h ≤ n ∧ n ≤ 2300000 * 2^h ∧ Fintype.card (Index D.used N) ≤ 370000 * 2^h := by
  have lo : 2^h ≤ Fintype.card I := by exact_mod_cast s.rows
  have hi : Fintype.card I ≤ 10000 * 2^h := by exact_mod_cast s.upper
  have lab : Fintype.card V ≤ 10000 * 2^h := by exact_mod_cast s.labels
  have tot : (∑ i, (D.used i).card) ≤ 10000 * 2^h := by
    have t : (∑ i, ((D.used i).card:ℝ)) ≤ 10000 * (2:ℝ)^h := by
      apply le_trans _ s.signs
      exact sum_le_sum (fun _ _ => le_add_of_nonneg_right (by norm_num))
    exact_mod_cast t
  dsimp only
  rw [Forest.order,ticket_card,Fintype.card_sum,use_card,card_test]
  exact count_arith lo hi lab tot g

-- The generic subtype uses classical membership. The concrete atlas has
-- decidable equality on its labels, so its enumeration can be different.
private theorem change_counts {X J : Type} {x : Fintype X} {j : Fintype J}
    (b : 2^h ≤ @Fintype.card X x ∧ @Fintype.card X x ≤ 2300000 * 2^h ∧
      @Fintype.card J j ≤ 370000 * 2^h) (x' : Fintype X) (j' : Fintype J) :
    2^h ≤ @Fintype.card X x' ∧ @Fintype.card X x' ≤ 2300000 * 2^h ∧
      @Fintype.card J j' ≤ 370000 * 2^h := by
  rw [Subsingleton.elim x' x, Subsingleton.elim j' j]
  exact b

theorem sizes :
    2^h ≤ Fintype.card (Vertex A) ∧ Fintype.card (Vertex A) ≤ 2300000 * 2^h ∧
    Fintype.card (Ticket A (Fork A)) ≤ 370000 * 2^h :=
  change_counts (X := Vertex A) (J := Ticket A (Fork A))
    (count_forest (D := data A) (G := Hub h) (small A) (hub_count h)) _ _

private theorem light_of_rows {J V : Type} [Fintype J] (W : J → MRCN.Row V)
    (n : Fintype.card J ≤ 370000 * 2^h) (b : ∀ i, (W i).R.card ≤ 12) :
    Weighted.mass (Weighted.rate W) ≤ 20000000 * (2:ℝ)^h := by
  have t : (∑ i, (W i).R.card) ≤ Fintype.card J * 12 := by
    simpa only [sum_const,card_univ,smul_eq_mul] using sum_le_sum (s:=univ) fun i _ => b i
  rw [Weighted.light_mass,readers]
  exact_mod_cast (show 4 * (∑ i, (W i).R.card) + 3 * Fintype.card J ≤ 20000000 * 2^h by omega)

theorem light_bound : Weighted.mass (Weighted.rate (network A).rows) ≤ 20000000 * (2:ℝ)^h :=
  light_of_rows (network A).rows (sizes A).2.2 (network A).row_bound
end MRCN.Branch
