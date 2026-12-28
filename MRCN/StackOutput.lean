import MRCN.StackAccepted
import MRCN.StackPublish
import MRCN.StackDecoder

/-! The accepted branch of the binary reduction. Width is a proof parameter. -/
set_option autoImplicit false
namespace MRCN.Machines.Wire
open Reg Prog Incidence.Compute Incidence.Wiring Arrangement.Sweep.Raw Gadget

def bitsOf (m : ℕ) := fieldWidth (3*m+2)
def widthOf (m : ℕ) := 2*bitsOf m + 4

private theorem room (m : ℕ) : capacity m < 2^bitsOf m := by
  have hm : m+1 ≤ 2^m := Nat.lt_two_pow_self
  have ht : testLimit m ≤ 2^(2*m) := by
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul (by omega) hm
  have ha : 2^(4*m+24) ≤ (2:ℕ)^bitsOf m :=
    Nat.pow_le_pow_right (by decide) (by unfold bitsOf fieldWidth; omega)
  apply lt_of_lt_of_le _ ha
  have hb : 2^(4*m+24) = ((2:ℕ)^(2*m))^2 * 16777216 := by
    rw [pow_add, show 4*m = 2*m*2 by omega, pow_mul]
    rfl
  rw [hb]
  have hl : m+1 ≤ 2^(2*m) := hm.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hs := Nat.pow_le_pow_left ht 2
  have hj := Nat.le_mul_self (2^(2*m))
  unfold capacity Gadget.allowance
  rw [mul_pow, sq (testLimit m), sq (2^(2*m))]
  rw [sq, sq] at hs
  omega

def deliver : Machine Unit := ((acceptedRows ;; weigh) ;; cutoff) ;; publish

def deliveryTime (m : ℕ) :=
  let w := widthOf m
  (stageCost w m + (7*w+24) + (5*(18*testLimit m)+35*w+80))*unit w +
    ((18*(504*testLimit m)+12)*unit w + 7*sweepLength m + 3)

theorem deliver_runs {n : ℕ} (d : Diagram n) :
    ∃ s, Runs deliver (enc (checked n (ranks d.initial ++ d.word.map Subtype.val))) () s
      (deliveryTime (diagramBits d).length) ∧
      s (.inr 2) = word (outputBits (compile (source d))) := by
  let m := (diagramBits d).length
  let w := widthOf m
  let a := source d
  let r := (table a).length
  let s := weightSum (table a)
  let c := coreWeight (table a)
  let b := 2^bitsOf m
  have big : 2^w = b*b*16 := by unfold w widthOf b; rw [pow_add,two_mul,pow_add]; rfl
  have hb := Nat.le_mul_self b
  have cap : capacity m < b := room m
  have ht : (tests a).length ≤ testLimit m := by rw [test_count]; exact (test_limits d).1
  have hr : r ≤ 18*testLimit m := (table_count a).le.trans (Nat.mul_le_mul_left _ ht)
  have hs : s ≤ 12*r := table_signs_le a
  have hc : c ≤ b := by
    have he : c ≤ (918*testLimit m)^2+1 := by
      unfold c coreWeight
      gcongr
      change 4*s+3*r ≤ _
      omega
    unfold capacity at cap
    omega
  have hcc := Nat.mul_le_mul hc hc
  have hv := volume_le d _ ((diagram_lower d).trans_lt Nat.lt_two_pow_self)
  obtain ⟨v,t,e⟩ := output_fields a (compile_reduction _ (source_wf d) (source_unique d)).1 _
    (Nat.lt_trans (Nat.lt_succ_self _) hv)
  change twiceThreshold r s c < b at t
  have small : ∀ y ∈ (compile a).vertices :: (compile a).twiceCutoff :: pack id (compile a).edges, y < 2^w := by
    intro y hy
    apply lt_trans _ (show b < 2^w by omega)
    simp only [List.mem_cons,pack,List.mem_flatMap,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl | ⟨x,hx,rfl | rfl | rfl⟩
    · exact v
    · exact t
    · exact (e x hx).1
    · exact (e x hx).2.1
    · exact (e x hx).2.2
  obtain ⟨rr,ss,oo,ee,ff,hh,uu⟩ := finish_eq a
  have j := acceptedRows_does (w := w) d (show capacity m < 2^w by omega)
  have ce : c = (4*s+3*r)*(4*s+3*r)+1 := by unfold c coreWeight; rw [sq]
  have k := weigh_does (w := w) rr ss (by change 2*((4*s+3*r)*(4*s+3*r))+2 < _; omega)
  let p := Function.update (finished a) H [c]
  have kp : Does w weigh (finished a) () p (7*w+24) := by rw [hh] at k; exact k
  have l := cutoff_does (w := w) (v := p) (r := r) (s := s) (c := c) (l := []) (k := []) (m := [])
    (by simp [p,rr,r]) (by simp [p,ss,s]) (by simp [p])
    (by have := Nat.le_mul_self (4*s+3*r); omega) (by omega)
  have pub := publish_runs (v := Function.update p U (twiceThreshold r s c :: p U))
    (o := compile a) (by simp [p,ff]) (by simp [p,uu]; rfl) (by simp [p,oo]) (by simp [p,ee]) small
  refine ⟨_, (((j.andThen kp).andThen l).run.andThen pub).mono ?_, by simp [word,a]⟩
  have he : (compile a).edges.length ≤ 504*testLimit m :=
    (edge_count_le a).trans (Nat.mul_le_mul_left _ (test_limits d).1)
  have hl := sweepLength_le d
  rw [reduce_eq] at hl
  change (outputBits (compile a)).length ≤ sweepLength m at hl
  unfold deliveryTime
  dsimp only
  gcongr

end MRCN.Machines.Wire
