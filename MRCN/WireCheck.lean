import MRCN.WireSample
import MRCN.OrderVerifier

/-! # Verifying a table by bounded scans
Count one visit per local tuple check. A fall is tested by scanning all
candidate transition columns and all sample columns for each candidate.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace MRCN.Split.Pseudolinear.Wire
open Finset OrderVerifier
variable {n m : ℕ}

abbrev Check := Bool × ℕ
def test (p : Prop) [Decidable p] : Check := (decide p,1)
def both (a b : Check) : Check := (a.1 && b.1,a.2+b.2)
def either (a b : Check) : Check := (a.1 || b.1,a.2+b.2)
def all {A : Type} [Fintype A] (f : A → Check) : Check :=
  (decide (∀ a, (f a).1 = true),∑ a, (f a).2)
def someCheck {A : Type} [Fintype A] (f : A → Check) : Check :=
  (decide (∃ a, (f a).1 = true),∑ a, (f a).2)

def checkFall (N : ℕ) (u v : ℕ → ℕ) : Check :=
  someCheck fun k : Fin (N+1) =>
    both (test (0 < k.val ∧ (v k < u k ∨ (v k = u k ∧ k.val < N))))
      (all fun i : Fin (N+1) =>
        test ((i.val < k.val → u i < v i) ∧ (k.val < i.val → v i < u i)))

def checkPair (N : ℕ) (u v : ℕ → ℕ) : Check :=
  either (all fun i : Fin (N+1) => test (u i = v i))
    (either (checkFall N u v) (checkFall N v u))

theorem checkFall_iff (N : ℕ) (u v : ℕ → ℕ) :
    (checkFall N u v).1 = true ↔ falls N u v := by
  simp only [checkFall,someCheck,both,test,all,decide_eq_true_eq,Bool.and_eq_true,
    and_assoc,Fin.forall_iff,Fin.exists_iff,exists_prop,falls]

theorem checkPair_iff (N : ℕ) (u v : ℕ → ℕ) :
    (checkPair N u v).1 = true ↔ profile N u v := by
  simp only [checkPair,either,all,test,Bool.or_eq_true,decide_eq_true_eq,
    checkFall_iff,Fin.forall_iff,profile]

def validate (T : Table n) : Check :=
  both (all fun a => test (0 < col T a ∧ col T a ≤ n)) <|
  both (all fun a => all fun b => test (col T a = col T b → a = b)) <|
  both (all fun e => all fun i : Fin (n+2) => test (ht T (Prod.swap e) i = ht T e i)) <|
  both (all fun e => test (atVertex T e e.1 = y T e.1)) <|
  both (all fun a => all fun b => all fun c =>
    test ([a,b,c].Nodup → atVertex T (a,b) c ≠ y T c))
    (all fun e => all fun f => checkPair (n+1) (ht T e) (ht T f))

theorem validate_iff (T : Table n) : (validate T).1 = true ↔ Valid T := by
  simp only [validate,both,all,test,decide_eq_true_eq,Bool.and_eq_true,checkPair_iff,Fin.forall_iff,Valid]

def run (G : Fin m → Row n) (k : ℕ) (T : Table n) : Check :=
  let w := scan fun p : Fin m × Fin m => hit T (G p.1) (G p.2)
  both (validate T) (decide (2*k ≤ w.1),w.2)

theorem visits (G : Fin m → Row n) (k : ℕ) (T : Table n) :
    (run G k T).2 = n + n^2 + n^2*(n+2) + n^2 + n^3 +
      n^4*((n+2) + 2*(n+2)*(n+3)) + m^2 := by
  simp only [run,validate,both,all,test,checkPair,checkFall,either,someCheck,scan_spec,
    sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Row,Pair,smul_eq_mul]
  ring

theorem correct (G : Fin m → Row n) (k : ℕ) (T : Table n)
    {M : XCross (Fin n)} (h : Matches T M) :
    (run G k T).1 = true ↔ Valid T ∧ k ≤ score G M.chart.crosses := by
  have eq : (scan fun p : Fin m × Fin m => hit T (G p.1) (G p.2)).1 =
      2 * score G M.chart.crosses := by
    rw [scan_spec,double _ M.chart.crossing_law]
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases z : M.chart.crosses (G i) (G j)
    · rw [if_pos ((h.test _ _).mpr z),yes z]
    · rw [if_neg (mt (h.test _ _).mp z),no z]
  simp only [run,both,Bool.and_eq_true,validate_iff,decide_eq_true_eq,eq]
  exact and_congr_right fun _ => by omega

theorem threshold (G : Fin m → Row n) (simple : Graph.Simple G) (k : ℕ) :
    (∃ T : Table n, (∀ a, T a ≤ (n+1)^2) ∧ (run G k T).1 = true) ↔
      ∃ a, crossDrawn G a ∧ (k : ℝ) ≤ arcTotal G a (fun _ => 1) := by
  constructor
  · rintro ⟨T,_,pass⟩
    have valid : Valid T := (validate_iff T).mp (Bool.and_eq_true_iff.mp pass).1
    have le := ((correct G k T (build_matches T valid)).mp pass).2
    obtain ⟨ext⟩ := (build T valid).extension G simple (uniform T valid)
    exact ⟨_,⟨build T valid,uniform T valid,rfl⟩,by rw [cross_arcCount ext]; exact Nat.cast_le.mpr le⟩
  · rintro ⟨_,⟨M,u,rfl⟩,le⟩
    obtain ⟨T,b,v,h⟩ := discretize M u
    obtain ⟨ext⟩ := M.extension G simple u
    rw [cross_arcCount ext] at le
    exact ⟨T,b,(correct G k T h).mpr ⟨v,Nat.cast_le.mp le⟩⟩

end MRCN.Split.Pseudolinear.Wire
