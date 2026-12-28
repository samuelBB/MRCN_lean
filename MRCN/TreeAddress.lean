import MRCN.ForestPrice

/-! # Addresses of the bypass tree
Charge both terminals at a node to the entry. Forward addresses are
used for arithmetic. The network stores them in reverse order so the
parent and branch are recovered by removing the first bit. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Branch
open Bypass Finset Slots
open scoped Classical

def turn (h : ℕ) (b : Bool) := if b then R h else L

def addr : ℕ → List Bool → ℕ
  | 0,_ => 0
  | _+1,[] => 0
  | h+1,b::s => turn h b (addr h s)

def path : ℕ → ℕ → List Bool
  | 0,_ => []
  | h+1,v =>
    if v = 0 ∨ v = last (h+1) then []
    else if v ≤ last h + 1 then false :: path h (v-1)
    else true :: path h (v-(last h+2))

theorem addr_le {h : ℕ} {p : List Bool} (len : p.length ≤ h) : addr h p ≤ last h := by
  induction h generalizing p with
  | zero => simp [addr]
  | succ h ih =>
    cases p with
    | nil => simp [addr]
    | cons b s =>
      have q := ih (p:=s) (by simpa using len)
      cases b <;> simp [addr,turn,L,R,last] <;> omega

theorem addr_inj {h : ℕ} {p q : List Bool} (lp : p.length ≤ h) (lq : q.length ≤ h)
    (e : addr h p = addr h q) : p = q := by
  induction h generalizing p q with
  | zero => simp_all
  | succ h ih =>
    cases p with
    | nil => cases q with
      | nil => rfl
      | cons b s => cases b <;> simp [addr,turn,L,R] at e <;> omega
    | cons b s =>
      cases q with
      | nil => cases b <;> simp [addr,turn,L,R] at e
      | cons c t =>
        simp only [List.length_cons,Nat.succ_le_succ_iff] at lp lq
        have u := addr_le lp
        have v := addr_le lq
        specialize ih lp lq
        cases b <;> cases c <;> simp [addr,turn,L,R] at e ⊢ <;> first | exact ih e | omega

theorem path_len (h v : ℕ) : (path h v).length ≤ h := by
  induction h generalizing v with
  | zero => simp [path]
  | succ h ih => rw [path]; split_ifs <;> simp [ih]

theorem path_price (h v : ℕ) : price h (addr h (path h v)) = price h v := by
  induction h generalizing v with
  | zero => simp [price]
  | succ h ih =>
    rw [path]
    split_ifs with a b
    · simp [addr,price,a]
    · rw [addr,show turn h false = L from rfl,leftPrice (addr_le (path_len _ _)),ih]
      rw [price,if_neg a,if_pos b]
    · rw [addr,show turn h true = R h from rfl,rightPrice (addr_le (path_len _ _)),ih]
      rw [price,if_neg a,if_neg b]

theorem prefix_mem (h v : ℕ) (p t : List Bool) (e : path h v = p ++ t) :
    addr h p ∈ ancestors h v := by
  induction h generalizing v p with
  | zero => simp [ancestors,addr]
  | succ h ih =>
    cases p with
    | nil => rw [ancestors]; split_ifs <;> simp [addr]
    | cons b p =>
      rw [path] at e
      rw [ancestors]
      split_ifs at e ⊢ with a c
      · simp at e
      · simp only [List.cons_append,List.cons.injEq] at e
        rw [addr,← e.1]
        exact mem_insert_of_mem (mem_image_of_mem L (ih _ _ e.2))
      · simp only [List.cons_append,List.cons.injEq] at e
        rw [addr,← e.1]
        exact mem_insert_of_mem (mem_image_of_mem (R h) (ih _ _ e.2))

abbrev Place (h : ℕ) := {p : List Bool // p.length ≤ h}
def key {h : ℕ} (p : Place h) := addr h p.val.reverse
theorem key_le {h : ℕ} (p : Place h) : key p ≤ last h :=
  addr_le (by simpa using p.property)
theorem key_inj (h : ℕ) : Function.Injective (@key h) := by
  intro p q e
  apply Subtype.ext
  apply List.reverse_injective
  exact addr_inj (by simpa using p.property) (by simpa using q.property) e

def entry {h : ℕ} (p : Place h) : Id h := ⟨key p,Nat.lt_succ_of_le (key_le p)⟩
theorem entry_inj (h : ℕ) : Function.Injective (@entry h) :=
  fun _ _ e => key_inj h (congrArg Fin.val e)
noncomputable instance (h : ℕ) : Fintype (Place h) := Fintype.ofInjective entry (entry_inj h)

def dest (h v : ℕ) : Place h := ⟨(path h v).reverse,by simpa using path_len h v⟩
theorem dest_price (h v : ℕ) : price h (key (dest h v)) = price h v := by
  simpa [key,dest] using path_price h v

theorem id_sum (h : ℕ) : (∑ i : Id h, price h i.val) = 2*2^h*(h+1) := by
  rw [← Finset.sum_range (fun i => price h i)]
  exact (sum_charge h (fun _ s => s)).trans (Bypass.mass h)

theorem place_sum (h : ℕ) : (∑ p : Place h, price h (key p)) ≤ 2*2^h*(h+1) := by
  rw [← id_sum]
  have e := sum_le_sum_of_subset (f:=fun i : Id h => price h i.val) (subset_univ (univ.image (@entry h)))
  rw [sum_image (entry_inj h).injOn] at e
  exact e
end MRCN.Branch
