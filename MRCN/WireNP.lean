import MRCN.WireCheck
import MRCN.NPPackage
import MRCN.PlanarConstants

/-! # NP membership for the uniform XCross drawing threshold
In the declared tuple-visit model, charge one visit per decoded bit, graph
simplicity check, local table test and ordered edge pair. The proof uses
piecewise linear reconstruction and sampling, independently of a general
order-type representation theorem.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace MRCN.Split.Pseudolinear.Wire
open Finset ETR
variable {n m : ℕ}

def slots (n : ℕ) := n + n*n*(n+2)
def width (n : ℕ) := slots n * (n+1)^2

def position (n : ℕ) : Slot n ≃ Fin (slots n) :=
  ((Equiv.refl _).sumCongr ((finProdFinEquiv.prodCongr (Equiv.refl _)).trans
    finProdFinEquiv)).trans finSumFinEquiv

def address (n : ℕ) : (Slot n × Fin ((n+1)^2)) ≃ Fin (width n) :=
  ((position n).prodCongr (Equiv.refl _)).trans finProdFinEquiv

def pack (T : Table n) : List Bool :=
  List.ofFn fun i : Fin (width n) =>
    let p := (address n).symm i
    decide (p.2.val < T p.1)

def unpack (n : ℕ) (w : List Bool) : Table n := fun a =>
  ∑ i : Fin ((n+1)^2), if w.getD (address n (a,i)).val false then 1 else 0

theorem length_pack (T : Table n) : (pack T).length = width n := by simp [pack]

theorem unpack_bound (w : List Bool) (a : Slot n) : unpack n w a ≤ (n+1)^2 := by
  unfold unpack
  refine le_trans (sum_le_sum (g:=fun _ => 1) fun _ _ => ?_) (by simp)
  split <;> simp

theorem unpack_pack (T : Table n) (h : ∀ a, T a ≤ (n+1)^2) : unpack n (pack T) = T := by
  funext a
  unfold unpack
  rw [← Planar.count_lt _ _ (h a)]
  simp [pack,List.getD_eq_getElem?_getD]

def graphCheck (G : Fin m → Row n) : Check :=
  both (all fun i => test ((G i).1 ≠ (G i).2))
    (all fun i => all fun j => both (test (G i = G j → i = j)) (test (G i ≠ (G j).swap)))

theorem graphCheck_iff (G : Fin m → Row n) : (graphCheck G).1 = true ↔ Graph.Simple G := by
  simp only [graphCheck,both,all,test,Bool.and_eq_true,decide_eq_true_eq,
    Graph.Simple,Function.Injective,forall_and]

def verify (G : Fin m → Row n) (k : ℕ) (w : List Bool) : Check :=
  both (true,width n) (both (graphCheck G) (run G k (unpack n w)))

theorem verify_iff (G : Fin m → Row n) (k : ℕ) :
    (∃ w : List Bool, w.length ≤ width n ∧ (verify G k w).1 = true) ↔
      Graph.Simple G ∧ ∃ a, crossDrawn G a ∧ (k : ℝ) ≤ arcTotal G a (fun _ => 1) := by
  simp only [verify,both,Bool.and_eq_true,true_and,graphCheck_iff]
  constructor
  · rintro ⟨w,_,s,ok⟩
    exact ⟨s,(threshold G s k).mp ⟨_,unpack_bound w,ok⟩⟩
  · rintro ⟨s,h⟩
    obtain ⟨T,b,ok⟩ := (threshold G s k).mpr h
    exact ⟨pack T,(length_pack _).le,s,by rwa [unpack_pack T b]⟩

theorem cost (G : Fin m → Row n) (k : ℕ) (w : List Bool) :
    (verify G k w).2 = width n + (m + 2*m^2) +
      (n + n^2 + n^2*(n+2) + n^2 + n^3 + n^4*((n+2) + 2*(n+2)*(n+3)) + m^2) := by
  simp only [verify,both,graphCheck,all,test,visits,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul]
  ring

theorem polynomial (G : Fin m → Row n) (k : ℕ) (w : List Bool) {s : ℕ}
    (hn : n ≤ s) (hm : m ≤ s) :
    width n ≤ 32*(s+1)^6 ∧ (verify G k w).2 ≤ 32*(s+1)^6 := by
  rw [cost]
  suffices width n + (m + 2*m^2) +
      (n + n^2 + n^2*(n+2) + n^2 + n^3 + n^4*((n+2) + 2*(n+2)*(n+3)) + m^2)
      ≤ 32*(s+1)^6 from ⟨by omega,this⟩
  refine le_trans (b:=width s + (s + 2*s^2) +
      (s + s^2 + s^2*(s+2) + s^2 + s^3 + s^4*((s+2) + 2*(s+2)*(s+3)) + s^2)) ?_ ?_
  · unfold width slots
    gcongr
  · unfold width slots
    ring_nf
    omega

def problem (a : Inst) : Prop :=
  Graph.Simple a.2.2.1 ∧ ∃ b, crossDrawn a.2.2.1 b ∧
    (a.2.2.2 : ℝ) ≤ arcTotal a.2.2.1 b (fun _ => 1)

theorem member : NPMember problem asize := by
  refine ⟨fun a => verify a.2.2.1 a.2.2.2,32,6,?_,?_⟩
  · rintro ⟨n,m,G,k⟩
    let s := asize ⟨n,m,G,k⟩
    have hn : n ≤ s := by unfold s asize; simp; omega
    have hm : m ≤ s := by unfold s asize; simp; omega
    change (Graph.Simple G ∧ ∃ a, crossDrawn G a ∧ (k:ℝ) ≤ arcTotal G a (fun _ => 1)) ↔
      ∃ w : List Bool, w.length ≤ 32*(s+1)^6 ∧ (verify G k w).1 = true
    constructor
    · intro h
      obtain ⟨w,len,ok⟩ := (verify_iff G k).mpr h
      exact ⟨w,len.trans (polynomial G k w hn hm).1,ok⟩
    · rintro ⟨w,_,ok⟩
      simp only [verify,both,Bool.and_eq_true,true_and,graphCheck_iff] at ok
      exact ⟨ok.1,(threshold G ok.1 k).mp ⟨_,unpack_bound w,ok.2⟩⟩
  · rintro ⟨n,m,G,k⟩ w
    exact (polynomial G k w (s:=asize ⟨n,m,G,k⟩) (by simp [asize]; omega)
      (by simp [asize]; omega)).2

end MRCN.Split.Pseudolinear.Wire
