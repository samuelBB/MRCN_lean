import MRCN.CubicLinks
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace MRCN.Split.Band
open Finset
open scoped Classical
variable {V I : Type} [Fintype I] {s : ℕ} (hs : 3 ≤ s)
  (G : I → Pair V) (p q : V)

theorem off : tick False = 0 := no id

def endsOnly := ∀ x, degree G x + tick (p=x) + tick (q=x) = 3

theorem base_source (v : V) : degree (core G s) (.inl v) = degree G v := by
  rw [core,degree_split]
  simp [degree,off,touches,src,lift,strip,fan,joiner]

theorem base_left (i : Fin s) :
    degree (core G s) (.inr (.inl i)) + tick ((left hs : Nodes V s s) = .inr (.inl i)) = 3 := by
  rw [core,degree_split]
  have r := top_degrees hs i
  have e : zeroIndex hs = i ↔ i.val = 0 := by
    rw [Fin.ext_iff];exact eq_comm
  simp [degree,touches,off,src,lift,strip,fan,joiner,left,e]
  simpa [eq_comm] using r

theorem base_right (i : Fin s) :
    degree (core G s) (.inr (.inr i)) + tick ((right hs : Nodes V s s) = .inr (.inr i)) = 3 := by
  rw [core,degree_split]
  have r := bot_degrees hs i
  have e : zeroIndex hs = i ↔ i.val = 0 := by
    rw [Fin.ext_iff];exact eq_comm
  simp [degree,touches,off,src,lift,strip,fan,joiner,right,e]
  simpa [eq_comm] using r

theorem bridge_one (x : Nodes V s s) :
    degree (bridge hs p q 0) x = tick (.inl p = x) + tick (left hs = x) := by
  rcases x with v|a|b <;>
    simp [degree,touches,bridge,left,right,tick]

theorem bridge_two (x : Nodes V s s) :
    degree (bridge hs p q 1) x = degree (bridge hs p q 0) x + tick (.inl q = x) + tick (right hs = x) := by
  rcases x with v|a|b <;>
    simp [degree,Fintype.sum_option,touches,bridge,left,right,tick]

theorem full (h : endsOnly G p q) (x : Nodes V s s) : degree (graph hs G p q 1) x = 3 := by
  rw [graph,output,degree_split,bridge_two,bridge_one]
  rcases x with v|a|b
  · rw [base_source]
    simpa [tick,left,right,add_assoc] using h v
  · simpa [tick,left,right] using base_left hs G a
  · simpa [tick,left,right] using base_right hs G b

theorem one (h : endsOnly G p q) :
    endsOnly (graph hs G p q 0) (.inl q) (right hs) := by
  intro x
  have u := full hs G p q h x
  rw [graph,output,degree_split,bridge_two] at u
  rw [graph,output,degree_split]
  omega
end MRCN.Split.Band
