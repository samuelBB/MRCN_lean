import MRCN.ForestRead
import MRCN.PrunedPath

/-! # From local copy paths to precision on the bypass atlas
The routing check is purely combinatorial. In a sign test the ancestors
of either endpoint are allowed. A line test has just the row endpoint.
For protected endpoints only the root is available. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace MRCN.Branch
open Incidence Incidence.Bounded Record Bypass Slots
open scoped Classical
variable {h : ℕ} {N : Type} (A : Atlas h)

abbrev Network (N : Type) := Forest (data A).used (data A).pos N
abbrev Ticket (N : Type) := Index (data A).used N
abbrev Drawing (N : Type) := Weighted.Node (Ticket A N) (Point (Line h) (Lab h) N) → Pt

def site : Lab h → Option ℕ
  | .inl (.inr (j,_)) => some j.val
  | _ => none

def chain (h : ℕ) : Option ℕ → Finset ℕ
  | none => {0}
  | some v => ancestors h v

def scope : Test (data A).used → Finset ℕ
  | .inl i => chain h (Slots.own i)
  | .inr p => chain h (Slots.own p.1.1) ∪ chain h (site p.1.2)

def LocalRouting (F : Network A N) (bill : Ticket A N → ℕ) :=
  ∀ t, F.Routed (fun i => bill i ∈ scope A t) t

private theorem clear_chain {m : ℕ → Bool} (root : m 0 = false)
    {o : Option ℕ} (r : Ready (pruned h m) o) : ∀ v ∈ chain h o, m v = false := by
  cases o with
  | none => simpa [chain] using root
  | some v => exact clear_iff.mp r

private theorem site_ready (g : ℕ → Bool) (v : Lab h) (p : present g v) :
    Ready g (site v) := by
  rcases v with (v|⟨j,v⟩)|v <;> exact p

theorem decode (F : Network A N) (bill : Ticket A N → ℕ)
    (route : LocalRouting A F bill) (m : ℕ → Bool) (root : m 0 = false)
    (d : Drawing A N) (pass : ∀ i, m (bill i) = false → Weighted.seen F.rows d i)
    (bits : ℕ) (grid : Grid d bits) :
    Nonempty (Decoded (retained A (pruned h m)) ((2:ℝ)^bits) (pruned h m)) := by
  let z := Weighted.z d
  let z₀ := fun v : Lab h => z (.inl (.inl v))
  let p := fun (i : Line h) (k : Fin 4) => z (.inl (.inr (i,k)))
  have test (t : Test (data A).used) (ok : ∀ v ∈ scope A t, m v = false) :=
    F.read_crossing (realized A) t (route t) d (fun i hi => pass i (ok _ hi))
  have line (i : Line h) (r : Ready (pruned h m) (Slots.own i)) :
      Cross (p i 0) (p i 1) (p i 2) (p i 3) :=
    test (.inl i) (clear_chain root r)
  refine ⟨⟨fun i => lineForm (p i 0) (p i 1) (p i 2),z₀,?_,?_⟩⟩
  · intro i ri
    have small (k : Fin 4) : Cells.Small ((2:ℝ)^bits) (p i k) :=
      rational_point (grid (.inl (.inl (.inr (i,k))))).1 (grid (.inl (.inl (.inr (i,k))))).2
    refine Cells.backing (small 0) (small 1) (fun x => ?_)
    rw [lineForm_val,mul_eq_zero]
    simp [det_ne_of_cross (line i ri)]
  · intro i ri v b hv
    rcases hv with ⟨⟨mem,rfl⟩,live⟩
    have hit : Cross (p i 0) (p i 1) (z₀ v) (if (data A).pos i v then p i 3 else p i 2) := by
      have ht := test (.inr ⟨(i,v),mem⟩) (by
        intro u hu
        rcases Finset.mem_union.mp hu with x|x
        · exact clear_chain (h:=h) root (o:=Slots.own i) ri u x
        · exact clear_chain root (site_ready _ v live) u x)
      cases e : (data A).pos i v <;> simpa [pt,p,z₀,z,e] using ht
    exact (read_line (line i ri) _ hit).2.2

theorem local_precision (F : Network A N) (bill : Ticket A N → ℕ)
    (route : LocalRouting A F bill) (m : ℕ → Bool) (budget : 4 * loss h m ≤ 2^h)
    (d : Drawing A N) (pass : ∀ i, m (bill i) = false → Weighted.seen F.rows d i)
    (bits : ℕ) (grid : Grid d bits) : 2^(2^h / 2) < 22+48*bits := by
  have root : m 0 = false := by
    by_contra bad
    have := root_cost h m (.inl (by simpa using bad))
    have := Nat.two_pow_pos h
    omega
  obtain ⟨D⟩ := decode A F bill route m root d pass bits grid
  exact pruned_bits A m bits D budget
end MRCN.Branch
