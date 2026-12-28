import MRCN.HeavySites
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace MRCN.Template
open Slots Bypass Expansion Lattice
variable {h K H : ℕ} (B : Bank (capacity h))
abbrev USize := Fintype.card (Graph.Vertex (dense B))
abbrev WSize := Fintype.card (Copies.X (splitCount B) (Lab h))
abbrev Model (h H : ℕ) := Expansion.Chart (Line h) (Lab h) H

def CopiesSigns (p : Plan h) (C : Model h H) :=
  ∀ i v b, Record.Strict b ((normal B p i).val (withPoles B p v)) → Record.Strict b (C.res i v)

theorem fits {g : ℕ → Bool} {p : Plan h} {C : Model h H}
    (q : Compressed B K p g) (e : CopiesSigns B p C) :
    C.Fits (dense B) (omitRow g) ∧ C.Switched (light B) (omitRow g) (reversal B) := by
  have d : C.Fits (dense B) (omitRow g) := fun i k v m => e i v _ ((q.2.2.2 i k).2 v m)
  refine ⟨d,?_⟩
  intro i k v m
  change v ∈ (spec B).used i at m
  obtain ⟨ep,em⟩ := Source.away (spec B) m
  have a := d i k v (by simp [dense,Source.rows,m])
  simpa only [dense,Source.rows,if_neg ep,if_neg em,Weighted.exchange,light,Weighted.table] using a

theorem sizes :
    (1 ≤ USize B ∧ USize B ≤ 2^(54+3*h)) ∧ (1 ≤ WSize B ∧ WSize B ≤ 2^(54+3*h)) := by
  have a : (2^h)^3 ≤ (USize B)^2 := (plain_lower B).2.1
  have b : (USize B)^2 ≤ 10^16*(2^h)^3 := (plain_lower B).2.2.1
  have c : 2^h ≤ WSize B := (heavy_lower B).2.1
  have d : WSize B ≤ 50037*2^h := (heavy_lower B).2.2.1
  have e : 1 ≤ (2^h:ℕ) := Nat.one_le_pow _ _ (by decide)
  have f : 1 ≤ (2^h:ℕ)^3 := Nat.one_le_pow _ _ e
  have u : 1 ≤ USize B := by by_contra! x; rw [show USize B = 0 by omega] at a;omega
  rw [pow_add,mul_comm 3 h,pow_mul]
  refine ⟨⟨u,le_trans (Nat.le_self_pow (by decide) _) (b.trans
    (Nat.mul_le_mul_right _ (by decide)))⟩,e.trans c,d.trans ?_⟩
  exact Nat.mul_le_mul (by decide) (Nat.le_self_pow (by decide) _)

theorem widths (large : USize B ≤ H) (i : Line h) : (dense B i).k+2 ≤ H := by
  have t := Finset.single_le_sum (f:=fun j => 2*((dense B j).k+2))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  unfold USize at large
  rw [Graph.vertex_size] at large
  exact le_trans (show (dense B i).k+2 ≤ 2*((dense B i).k+2) by omega)
    (t.trans ((Nat.le_add_left _ _).trans large))

def Good {X : Type} [Fintype X] (d : X → Pt) (b : ℕ) :=
  Generic d ∧ (∀ u, Integral (d u)) ∧ Record.Grid d (Expansion.bits b (54+3*h))

def AttainBoth (b : ℕ) (cost : ℝ) :=
  (∃ d, Good (h:=h) d b ∧ target (dense B) ≤ Precision.crossings (plainGraph B) d + cost) ∧
  (∃ d, Good (h:=h) d b ∧ Weighted.reference (light B) (Band.whole (spec B) h) ≤
    Weighted.score (heavyGraph B) (weights B) d + cost)

theorem expand {b : ℕ} {g : ℕ → Bool} {p : Plan h} {C : Model h H}
    (q : Compressed B K p g) (e : CopiesSigns B p C)
    (large : USize B ≤ H) (small : H ≤ 2^b) :
    AttainBoth B b (10^14*(2:ℝ)^h*loss h g) := by
  obtain ⟨f,s⟩ := fits B q e
  obtain ⟨⟨a,c⟩,u,v⟩ := sizes B
  constructor
  · obtain ⟨d,ok,r⟩ := C.preliminary (dense B) (omitRow g) _ _
      (Source.valid (spec B) h (reversal B)) (widths B large) f
    obtain ⟨y,t,j,k,m⟩ := finish d C.big small a c ok
    refine ⟨y,⟨t,j,k⟩,r.trans (add_le_add (m _ (plainGraph B) (fun _ => 1)).1 ?_)⟩
    exact cost_sum g (fun i => ownMax (dense B i)) (dense_cost B)
  · obtain ⟨d,ok,r⟩ := C.heavy_pre (light B) (omitRow g) (reversal B) s
      (splitCount B) (Weighted.fee (spec B) h)
    obtain ⟨y,t,j,k,m⟩ := finish d C.big small u v ok
    refine ⟨y,⟨t,j,k⟩,r.trans (add_le_add (m _ (heavyGraph B) (weights B)).2 ?_)⟩
    simp only [Weighted.missing,mul_ite,mul_zero]
    exact cost_sum g (fun i => (Band.whole (spec B) h i:ℝ)*(light B i).R.card) (heavy_cost B)
end MRCN.Template
