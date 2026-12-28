import MRCN.DistributionPaths

/-! # The two endpoint charges of a test
A point shared across stages is copied down a distribution tree.
A local witness stays at its own terminal even on a comparator test.
The tail price of an arc is at most twice its head price. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace MRCN.Branch
open Incidence.Bounded Slots Bypass Finset
open scoped Classical
variable {h i j : ℕ}

theorem price_zero (h : ℕ) : price h 0 = 2^h := by cases h <;> simp [price]
theorem price_last (h : ℕ) : price h (last h) = 2^h := by cases h <;> simp [price]

theorem arc_price (a : Arc h i j) : price h i ≤ 2 * price h j := by
  induction a with
  | bypass h => rw [price_zero,price_last]; omega
  | enter h => rw [price_zero,leftPrice (Nat.zero_le _),price_zero,pow_succ]; omega
  | link h => rw [leftPrice le_rfl,rightPrice (Nat.zero_le _),price_last,price_zero]; omega
  | leave h => rw [rightPrice le_rfl,price_last,price_last,pow_succ]; omega
  | left a ih =>
    have o := ordered a
    rwa [leftPrice (o.1.le.trans o.2),leftPrice o.2]
  | right a ih =>
    have o := ordered a
    rwa [rightPrice (o.1.le.trans o.2),rightPrice o.2]

private theorem local_site (j : Id h) (k : Reg) (v : Lab h)
    (mem : v ∈ mask (.inr (.inr (j,k)))) :
    price h ((site v).getD j.val) ≤ 2 * price h j.val := by
  cases k with
  | inl a =>
    simp only [mask,commons,group,mem_union,mem_image] at mem
    rcases mem with ⟨x,_,rfl⟩|⟨x,_,rfl⟩ <;> simp [site] <;> omega
  | inr u =>
    cases u
    rcases read_iff.mp mem with ⟨w,rfl⟩|⟨w,rfl⟩|⟨w,rfl⟩|⟨i,e,w,rfl⟩
    · simp [framePt,site]; omega
    · simp [framePt,site]; omega
    · simp [localPt,site]; omega
    · exact arc_price e

variable (A : Atlas h)
theorem request_bound (u : Request A) :
    price h (requestKey A u) ≤ 2 * price h (focus A u.1) := by
  rw [local_price]
  rcases u with ⟨i|⟨⟨i,v⟩,e⟩,k⟩
  · change price h ((Slots.own i).getD ((Slots.own i).getD 0)) ≤ 2 * price h ((Slots.own i).getD 0)
    cases Slots.own i <;> simp <;> omega
  · let t : Check A := .inr ⟨(i,v),e⟩
    have row : price h ((Slots.own i).getD (focus A t)) ≤ 2 * price h (focus A t) := by
      simp only [t,focus]
      cases Slots.own i <;> simp <;> omega
    fin_cases k
    · exact row
    · exact row
    · change price h ((site v).getD (focus A t)) ≤ 2 * price h (focus A t)
      rcases i with a|a|⟨j,k⟩
      · simp only [t,focus,Slots.own,Option.getD_none]
        cases site v <;> simp <;> omega
      · simp only [t,focus,Slots.own,Option.getD_none]
        cases site v <;> simp <;> omega
      · exact local_site j k v (mem_filter.mp e).1
    · exact row

private theorem lab_sum (h : ℕ) :
    (∑ v : Lab h, price h ((site v).getD 0)) ≤ 154 * (2^h*(h+1)) := by
  have e : 2^h ≤ 2^h*(h+1) := by simp [mul_add]
  simp only [Lab,Fintype.sum_sum_type,Fintype.sum_prod_type,site,Option.getD_none,
    Option.getD_some,price_zero,sum_const,card_univ,smul_eq_mul]
  have c : Fintype.card Shared = 76 := by simp [Shared,Grid9]
  have d : Fintype.card Local = 38 := by simp [Local,Grid9]
  rw [c,d,← mul_sum,id_sum,Fintype.card_bool,mul_assoc 2 (2^h)]
  omega

def testPrice (h : ℕ) (i : Line h) (v : Lab h) :=
  price h ((Slots.own i).getD ((site v).getD 0))

theorem check_sum :
    (∑ t : Check A, price h (focus A t)) ≤ 10000 * (2^h*(h+1)) := by
  let B := 2^h*(h+1)
  have e : 2^h ≤ B := by simp [B,mul_add]
  let table := (data A).used
  let cost (i : Line h) := price h ((Slots.own i).getD 0) + ∑ v ∈ table i, testPrice h i v
  have eq : (∑ t : Check A, price h (focus A t)) = ∑ i, cost i := by
    rw [Fintype.sum_sum_type]
    let s := univ.filter fun p : Line h × Lab h => p.2 ∈ table p.1
    have t := s.sum_subtype (F:=inferInstance) (p:=fun p => p.2 ∈ table p.1) (by simp [s])
      (fun p => testPrice h p.1 p.2)
    unfold s at t
    rw [sum_filter,Fintype.sum_prod_type] at t
    simp only [cost,sum_add_distrib,focus]
    congr 1
    have y : (∑ i, ∑ v ∈ table i, testPrice h i v) =
        (∑ i, ∑ v, if v ∈ table i then testPrice h i v else 0) := by
      simp
    exact t.symm.trans y.symm
  have shared (i : Line h) (a : Slots.own i = none) : cost i ≤ 155*B := by
    have m := sum_le_sum_of_subset (f:=testPrice h i) (subset_univ (table i))
    simp only [testPrice,a,Option.getD_none] at m
    have q := m.trans (lab_sum h)
    simp only [cost,testPrice,a,Option.getD_none,price_zero]
    unfold B at *
    omega
  have ordinary (j : Id h) (k : Reg) : cost (.inr (.inr (j,k))) ≤ 115*price h j.val := by
    let i : Line h := .inr (.inr (j,k))
    have n : (table i).card ≤ 114 := by
      apply (card_le_card (filter_subset _ _)).trans
      apply (limited i).trans
      cases k <;> simp [i,ceiling]
    simp only [cost,testPrice,Slots.own,Option.getD_some,sum_const,smul_eq_mul]
    have m := Nat.mul_le_mul_right (price h j.val) n
    change price h j.val + (table i).card * price h j.val ≤ _
    omega
  rw [eq,Fintype.sum_sum_type,Fintype.sum_sum_type]
  have l := sum_le_sum (s:=univ) fun i _ => shared (.inl i) rfl
  have r := sum_le_sum (s:=univ) fun i _ => shared (.inr (.inl i)) rfl
  have q := sum_le_sum (s:=univ) fun (i : Id h × Reg) _ => ordinary i.1 i.2
  apply (Nat.add_le_add l (Nat.add_le_add r q)).trans
  have k : Fintype.card Reg = 17 := by simp [Reg,Side]
  simp only [Fintype.sum_prod_type,sum_const,card_univ,smul_eq_mul,k,← mul_sum,id_sum,
    Fintype.card_prod,Fintype.card_fin,Side,Fintype.card_bool,mul_assoc 2 (2^h)]
  unfold B
  omega
end MRCN.Branch
