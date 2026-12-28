import MRCN.StackDecode

/-! The whole diagram check. From the reversed field list it accepts
exactly the lists that spell a diagram, in a quadratic number of number
operations, and leaves the header, the number of swaps and the table bits. -/
set_option autoImplicit false
namespace MRCN.Machines.Wire
open Prog Incidence.Wiring Arrangement.Sweep.Raw
open Reg

def blank : Regs Reg := fun _ => []

/-- The checks after the ranks and the word have been separated. -/
def prep : Machine Unit := flip Q P ;; flip F D ;; reset C ;; zero A

def verdict : Machine Bool :=
  prep ;; cover.bind fun b1 => cut.bind fun _ =>
    twin ;; reset C ;; (each D letter true).bind fun b2 => (cmp C A).bind fun o =>
      (each P turnBody true).bind fun b3 => ret (b1 && b2 && (o = .eq) && b3)

def diagram : Machine Bool :=
  flip F D ;; (more D).bind fun b => if b = false then ret false else
    mv D N ;; zero C ;; split ;; (cmp C N).bind fun o => if o = .lt then ret false else verdict

/-- Registers after a successful check. -/
def checked (n : ℕ) (ys : List ℕ) : Regs Reg
  | N => [n]
  | C => [n.choose 2]
  | A => [n.choose 2]
  | B => (digits (tableRows n ys)).reverse
  | _ => []

/-- Registers when the verdict program starts. -/
def parted (n : ℕ) (ps ks : List ℕ) : Regs Reg
  | N => [n]
  | C => [n]
  | Reg.Q => ps.reverse
  | F => ks.reverse
  | _ => []

/-- Registers during the verdict program. -/
def mid (n : ℕ) (p s c a b d : List ℕ) : Regs Reg
  | N => [n]
  | P => p
  | S => s
  | C => c
  | A => a
  | B => b
  | D => d
  | _ => []

variable {w : ℕ}

open Classical in
theorem verdict_does {n M L : ℕ} {ys : List ℕ} (hn : n ≤ ys.length) (hx : ∀ y ∈ ys, y ≤ M)
    (hl : ys.length ≤ L) (hL : L ≤ M) (hM : (M+2)*(M+2) ≤ 2^w) :
    ∃ v', Does w verdict (parted n (ys.take n) (ys.drop n)) (decide (Spells n ys)) v' (20*(L*L) + 70*L + 40) ∧
      (Spells n ys → v' = checked n ys) := by
  have hnL : n ≤ L := hn.trans hl
  have hnM : n ≤ M := hnL.trans hL
  have nn : n*n ≤ L*L := Nat.mul_le_mul hnL hnL
  have nm : L*L ≤ M*M := Nat.mul_le_mul hL hL
  have ex : (M+2)*(M+2) = M*M + 4*M + 4 := by ring
  have hp : ∀ y ∈ ys.take n, y ≤ M := fun y h => hx y (List.mem_of_mem_take h)
  have hk : ∀ y ∈ ys.drop n, y ≤ M := fun y h => hx y (List.mem_of_mem_drop h)
  have lp : (ys.take n).length = n := by simp [hn]
  have lk : (ys.drop n).length ≤ L := by simp; omega
  have lt : ∀ y, y ≤ M → y < 2^w := fun y h => by omega
  have ch := choose_two_le n
  have spell : Spells n ys ↔ (∀ c < n, c ∈ ys.take n) ∧ (∀ k ∈ ys.drop n, k + 1 < n) ∧
      (ys.drop n).length = n.choose 2 ∧
      ∀ z ∈ (ys.take n).zip (replay (ys.take n) (ys.drop n)), z.1 + z.2 + 1 = n :=
    ⟨fun h => ⟨h.covers, h.range, h.count, h.turned⟩, fun h => ⟨hn, h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩
  have rows : tableRows n ys = (List.range n).map (cutRow (ys.take n)) ++ [cutRow (ys.take n) n] ++
      eventRows (ys.take n) (ys.drop n) := by simp [tableRows, List.range_succ]
  have fin (v' : Regs Reg) (h : v' = mid n [] [] [(ys.drop n).length] [n.choose 2]
      (digits (tableRows n ys)).reverse []) (g : Spells n ys) : v' = checked n ys := by
    rw [h, g.count]; funext k; cases k <;> rfl
  generalize ys.take n = ps at *
  generalize ys.drop n = ks at *
  have hq : ∀ q ∈ replay ps ks, q ≤ M + 1 := replay_le (fun p h => (hp p h).trans (Nat.le_succ _)) hk
  have r1 : Does w prep (parted n ps ks) () (mid n ps [] [0] [0] [] ks) (6*L + 7) := by
    refine Does.to (p := prep) ((flip_does (a := Q) (b := P) (by decide) ps.reverse rfl (fun y h => lt y (hp y (List.mem_reverse.mp h)))).andThen
      ((flip_does (a := F) (b := D) (by decide) ks.reverse (by simp [parted]) (fun y h => lt y (hk y (List.mem_reverse.mp h)))).andThen
      ((reset_does (a := C) (x := n) (l := []) (by simp [parted]) (lt n hnM)).andThen (zero_does A _)))) rfl ?_ (by simp; omega)
    funext k; cases k <;> simp [parted, mid]
  have r2 : Does w cover (mid n ps [] [0] [0] [] ks) (decide (∀ c < n, c ∈ ps))
      (mid n ps [] [n] [n.choose 2] (digits ((List.range n).map (cutRow ps))).reverse ks) ((9*n + 10)*n + 2) := by
    refine Does.to (cover_does (ps := ps) (n := n) rfl rfl rfl rfl rfl (by omega) (fun p h => lt p (hp p h))) rfl ?_
      (by rw [lp])
    funext k; cases k <;> simp [mid]
  have r3 : Does w cut (mid n ps [] [n] [n.choose 2] (digits ((List.range n).map (cutRow ps))).reverse ks)
      (decide (n ∈ ps)) (mid n ps [] [n] [n.choose 2]
        (digits ((List.range n).map (cutRow ps) ++ [cutRow ps n])).reverse ks) (9*n + 4) := by
    refine Does.to (cut_does (ps := ps) (c := n) (l := []) rfl rfl rfl (lt n hnM) (fun p h => lt p (hp p h))) rfl ?_
      (by rw [lp])
    funext k; cases k <;> simp [mid, digits_append, digits_one]
  have r4 : Does w twin (mid n ps [] [n] [n.choose 2]
        (digits ((List.range n).map (cutRow ps) ++ [cutRow ps n])).reverse ks) ()
      (mid n ps ps [n] [n.choose 2]
        (digits ((List.range n).map (cutRow ps) ++ [cutRow ps n])).reverse ks) (10*n + 6) := by
    refine Does.to (twin_does (ps := ps) rfl rfl rfl rfl (fun p h => lt p (hp p h))) rfl ?_ (by rw [lp])
    funext k; cases k <;> simp [mid]
  have r5 : Does w (reset C) (mid n ps ps [n] [n.choose 2]
        (digits ((List.range n).map (cutRow ps) ++ [cutRow ps n])).reverse ks) ()
      (mid n ps ps [0] [n.choose 2]
        (digits ((List.range n).map (cutRow ps) ++ [cutRow ps n])).reverse ks) 2 := by
    refine Does.to (reset_does (x := n) (l := []) rfl (lt n hnM)) rfl ?_ le_rfl
    funext k; cases k <;> simp [mid]
  have r6 : Does w (each D letter true) (mid n ps ps [0] [n.choose 2]
        (digits ((List.range n).map (cutRow ps) ++ [cutRow ps n])).reverse ks) (decide (∀ k ∈ ks, k + 1 < n))
      (mid n ps (replay ps ks) [ks.length] [n.choose 2] (digits (tableRows n ys)).reverse [])
      ((11*n + 12)*ks.length + 2) := by
    refine Does.to (events_does (ps := ps) (ks := ks) (n := n) (M := M) rfl rfl rfl rfl rfl rfl hp hk hnM (lk.trans hL) (by omega)) rfl ?_
      (by rw [lp])
    have e : digits (tableRows n ys) = digits ((List.range n).map (cutRow ps) ++ [cutRow ps n]) ++
        digits (eventRows ps ks) := by rw [rows, digits_append]
    rw [e]
    funext k; cases k <;> simp [mid]
  have r7 := cmp_does (w := w) (a := C) (b := A) (by decide) (x := ks.length) (y := n.choose 2) (l := []) (k := [])
    (v := mid n ps (replay ps ks) [ks.length] [n.choose 2] (digits (tableRows n ys)).reverse []) rfl rfl (by omega) (by omega)
  have r8 : Does w (each P turnBody true) (mid n ps (replay ps ks) [ks.length] [n.choose 2]
      (digits (tableRows n ys)).reverse []) (decide (∀ z ∈ ps.zip (replay ps ks), z.1 + z.2 + 1 = n))
      (mid n [] [] [ks.length] [n.choose 2] (digits (tableRows n ys)).reverse []) (8*n + 2) := by
    refine Does.to (turned_does (ps := ps) (qs := replay ps ks) (n := n) (M := M+1) rfl rfl rfl rfl (replay_length _ _)
      (fun p h => (hp p h).trans (Nat.le_succ _)) hq (hnM.trans (Nat.le_succ _)) (by omega)) rfl ?_ (by rw [lp])
    funext k; cases k <;> simp [mid]
  refine ⟨_, Does.to (r1.andThen (Does.bind r2 (Does.bind r3 (r4.andThen (r5.andThen (Does.bind r6 (Does.bind r7
    (Does.bind r8 (Does.ret _ _)))))))) ) ?_ rfl ?_, fin _ rfl⟩
  · rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, compare_eq_iff_eq, spell]
    tauto
  · have a := Nat.mul_le_mul (show 11*n + 12 ≤ 11*L + 12 by omega) lk
    have b : (11*L + 12)*L = 11*(L*L) + 12*L := by ring
    have c : (9*n + 10)*n = 9*(n*n) + 10*n := by ring
    omega

/-- Registers before the check: the fields, last one on top. -/
def loaded (xs : List ℕ) : Regs Reg := Function.update blank F xs.reverse

open Classical in
/-- The check decides whether the fields spell a diagram, in a quadratic
number of operations. -/
theorem diagram_does {M L : ℕ} (xs : List ℕ) (hx : ∀ x ∈ xs, x ≤ M) (hl : xs.length ≤ L) (hL : L ≤ M)
    (hM : (M+2)*(M+2) ≤ 2^w) :
    ∃ ok v', Does w diagram (loaded xs) ok v' (20*(L*L) + 80*L + 50) ∧
      (ok = true ↔ ∃ n ys, xs = n :: ys ∧ Spells n ys) ∧
      ∀ n ys, xs = n :: ys → ok = true → v' = checked n ys := by
  have ex : (M+2)*(M+2) = M*M + 4*M + 4 := by ring
  have lt : ∀ y, y ≤ M → y < 2^w := fun y h => by omega
  have r1 : Does w (flip F D) (loaded xs) () (Function.update blank D xs) (3*L + 2) := by
    refine Does.to (flip_does (by decide) xs.reverse rfl (fun y h => lt y (hx y (List.mem_reverse.mp h)))) rfl ?_
      (by simp; omega)
    funext k; cases k <;> simp [loaded, blank]
  have r2 := more_does (w := w) D (Function.update blank D xs)
  cases xs with
  | nil =>
    refine ⟨false, _, Does.to (r1.andThen (Does.bind r2 (Does.ret _ _))) rfl rfl (by omega), by simp, by simp⟩
  | cons n ys =>
    have hn := hx n List.mem_cons_self
    have hy : ∀ y ∈ ys, y ≤ M := fun y h => hx y (List.mem_cons_of_mem _ h)
    have hly : ys.length ≤ L := by simp at hl; omega
    have r3 : Does w split (Function.update (Function.update (Function.update blank D ys) N [n]) C [0]) ()
        (Function.update (parted n (ys.take n) (ys.drop n)) C [min ys.length n]) (5*ys.length + 2) := by
      refine Does.to (split_does (ys := ys) (n := n) rfl rfl rfl rfl rfl (lt n hn) (fun y h => lt y (hy y h))) rfl ?_ le_rfl
      funext k; cases k <;> simp [parted, blank]
    have r4 := cmp_does (w := w) (a := C) (b := N) (by decide) (x := min ys.length n) (y := n) (l := []) (k := [])
      (v := Function.update (parted n (ys.take n) (ys.drop n)) C [min ys.length n]) (by simp) rfl (by omega) (lt n hn)
    have pre {ok : Bool} {v' : Regs Reg} {t : ℕ} (h : Does w (if compare (min ys.length n) n = .lt then ret false else verdict)
        (Function.update (parted n (ys.take n) (ys.drop n)) C [min ys.length n]) ok v' t) :
        Does w diagram (loaded (n :: ys)) ok v' (3*L + 2 + (1 + (1 + (1 + (5*ys.length + 2 + (1 + t)))))) := by
      refine r1.andThen (Does.bind r2 ?_)
      refine Does.andThen (v' := Function.update (Function.update blank D ys) N [n])
        ((mv_does (by decide) (x := n) (l := ys) (by simp) (lt n hn)).to rfl ?_ le_rfl)
        (Does.andThen ((zero_does C _).to rfl ?_ le_rfl) (r3.andThen (Does.bind r4 h)))
      · funext k; cases k <;> simp [blank]
      · simp [blank]
    by_cases h : n ≤ ys.length
    · rw [Nat.min_eq_right h, compare_eq_iff_eq.mpr rfl] at pre
      have e : Function.update (parted n (ys.take n) (ys.drop n)) C [n] = parted n (ys.take n) (ys.drop n) :=
        Function.update_eq_self C _
      rw [e] at pre
      obtain ⟨v', r, g⟩ := verdict_does h hy hly hL hM
      refine ⟨_, v', (pre r).to rfl rfl (by omega), ?_, ?_⟩
      · simp only [decide_eq_true_eq, List.cons.injEq]
        constructor
        · exact fun s => ⟨n, ys, ⟨rfl, rfl⟩, s⟩
        · rintro ⟨_, _, ⟨rfl, rfl⟩, s⟩; exact s
      · intro n' ys' e s
        simp only [List.cons.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact g (by simpa using s)
    · rw [Nat.min_eq_left (by omega), compare_lt_iff_lt.mpr (by omega)] at pre
      refine ⟨false, _, (pre (Does.ret _ _)).to rfl rfl (by omega), ?_, by simp⟩
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and, List.cons.injEq]
      rintro _ _ ⟨rfl, rfl⟩ s
      exact h s.enough

end MRCN.Machines.Wire
