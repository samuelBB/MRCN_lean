import MRCN.PairTally
import Mathlib.Data.Nat.Find
set_option autoImplicit false
noncomputable section
namespace MRCN.Split
open Finset
open scoped Classical
variable {X I V : Type}
def rank (i : X) [Fintype X] : ℕ := (Fintype.equivFin X i).val
theorem rank_lt [Fintype X] (i : X) : rank i < Fintype.card X :=
  (Fintype.equivFin X i).isLt
theorem rank_inj [Fintype X] : Function.Injective (fun i : X => rank i) :=
  fun _ _ e => (Fintype.equivFin X).injective (Fin.ext e)

def alt (r : X → ℕ) (e f : Pair X) :=
  r e.1 < r f.1 ∧ r f.1 < r e.2 ∧ r e.2 < r f.2

/-- Upper condition: every crossing partner belongs to one cut.
Lower condition: an arbitrary order of vertices can be drawn as convex arcs. -/
structure Model (X : Type) where
  adm : Test X → Prop
  laws : ∀ R, adm R → Law R
  realize : ∀ r : X → ℕ, Function.Injective r → ∃ R, adm R ∧
    ∀ e f, alt r e f ∨ alt r e f.swap → R e f

variable [Fintype I]
def cut (G : I → Pair V) (u : V → Bool) := ∑ i, tick (u (G i).1 ≠ u (G i).2)
def mc (G : I → Pair V) :=
  Nat.findGreatest (fun k => ∃ u, cut G u = k) (Fintype.card I)

theorem cut_le (G : I → Pair V) (u : V → Bool) : cut G u ≤ Fintype.card I := by
  simpa using sum_le_sum (s:=univ) (fun i _ => unit (u (G i).1 ≠ u (G i).2))

theorem best (G : I → Pair V) : ∃ u, cut G u = mc G :=
  Nat.findGreatest_spec (P:=fun k => ∃ u, cut G u = k) (cut_le G (fun _ => false)) ⟨fun _ => false,rfl⟩
theorem le_mc (G : I → Pair V) (u : V → Bool) : cut G u ≤ mc G :=
  Nat.le_findGreatest (cut_le G u) ⟨u,rfl⟩

def opt (M : Model X) (G : I → Pair X) :=
  Nat.findGreatest (fun k => ∃ R, M.adm R ∧ score G R = k) (choose2 (Fintype.card I))

theorem maximum (M : Model X) (G : I → Pair X) {R} (a : M.adm R) :
    ∃ T, M.adm T ∧ score G T = opt M G := by
  exact Nat.findGreatest_spec (P:=fun k => ∃ R, M.adm R ∧ score G R = k) (cap G (M.laws _ a)) ⟨R,a,rfl⟩

theorem attained [Fintype X] (M : Model X) (G : I → Pair X) :
    ∃ R, M.adm R ∧ score G R = opt M G := by
  obtain ⟨R,a,_⟩ := M.realize _ rank_inj
  exact maximum M G a

theorem le_opt (M : Model X) (G : I → Pair X) {R} (a : M.adm R) :
    score G R ≤ opt M G :=
  Nat.le_findGreatest (cap G (M.laws _ a)) ⟨R,a,rfl⟩

def lift (G : I → Pair V) (ι : V → X) := fun i => (ι (G i).1,ι (G i).2)
theorem lift_cap (G : I → Pair V) (ι : V → X) {R : Test X} (a : Law R) :
    score (lift G ι) R ≤ independent G := by
  apply Nat.div_le_div_right
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => mono fun h => ?_
  obtain ⟨x,y,z,w⟩ := a.disjoint _ _ h
  exact ⟨fun e => x (congrArg ι e),fun e => y (congrArg ι e),
    fun e => z (congrArg ι e),fun e => w (congrArg ι e)⟩

theorem across {J : Type} [Fintype J] (G : I → Pair V) (ι : V → X)
    (S : J → Pair X) {R : Test X} (a : Law R) :
    mixed (lift G ι) S R ≤ Fintype.card J * mc G := by
  have b (j) : (∑ i, tick (R (S j) (lift G ι i))) ≤ mc G := by
    obtain ⟨u,s⟩ := a.slice (S j)
    exact le_trans (sum_le_sum fun i _ => mono (s (lift G ι i))) (le_mc G (u ∘ ι))
  simpa [mixed] using sum_le_sum (s:=univ) fun j _ => b j

omit [Fintype I] in
theorem simple_lift {Y : Type} (G : I → Pair V) (ι : V → Y) (inj : Function.Injective ι) :
    Function.Injective G → Function.Injective (lift G ι) := by
  intro g i j e
  exact g (Prod.ext (inj (congrArg Prod.fst e)) (inj (congrArg Prod.snd e)))
end MRCN.Split
