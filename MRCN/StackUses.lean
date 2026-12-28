import MRCN.StackDecoder

/-! The list of uses as a stack program. From the header, the number of
swaps and the table bits it writes the four base points of every test, in
the compiler's order, and counts 36 for each test. A bit at position p of
the row-major table belongs to wire p mod n and row p div n, which two
running registers maintain without division. -/
set_option autoImplicit false
namespace MRCN.Incidence.Wiring
open Arrangement.Sweep.Raw Compute

/-- Row-major positions carry the wire and the row. -/
theorem entries_flat {n : ℕ} (L : List (List Bool)) (h : ∀ r ∈ L, r.length = n) :
    entries L = L.flatten.zipIdx.map fun (b, p) => (p % n, p / n, b) := by
  suffices H : ∀ k, (L.zipIdx k).flatMap (fun (r, c) => r.zipIdx.map fun (b, i) => (i, c, b)) =
      (L.flatten.zipIdx (n*k)).map fun (b, p) => (p % n, p / n, b) by simpa [entries] using H 0
  induction L with
  | nil => intro k; rfl
  | cons r L ih =>
    intro k
    have hr := h r List.mem_cons_self
    rw [List.zipIdx_cons, List.flatMap_cons, List.flatten_cons, List.zipIdx_append, List.map_append,
      ih (fun s hs => h s (List.mem_cons_of_mem _ hs)), hr, show n*k + n = n*(k+1) by ring]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      have hi : i < n := by simpa [hr] using h1
      simp [Nat.mod_eq_of_lt hi, Nat.mul_add_div (show 0 < n by omega), Nat.div_eq_of_lt hi]

/-- Base points of the test for a line whose support starts at z. -/
def lineUse (z : ℕ) : List ℕ := [z, z+1, z+2, z+3]

/-- Base points of the test for a bit at position p. -/
def signUse (V n : ℕ) (b : Bool) (p : ℕ) : List ℕ :=
  [V + 4*(p % n), V + 4*(p % n) + 1, p / n, V + 4*(p % n) + (if b then 3 else 2)]

def usesOf (n V : ℕ) (bits : List Bool) : List ℕ :=
  (List.range n).flatMap (fun i => lineUse (V + 4*i)) ++ bits.zipIdx.flatMap fun (b, p) => signUse V n b p

theorem uses_flat {n : ℕ} (L : List (List Bool)) (h : ∀ r ∈ L, r.length = n) :
    uses ⟨n, L.length, entries L⟩ = usesOf n L.length L.flatten := by
  simp only [uses, tests, List.flatMap_append, List.flatMap_map, entries_flat L h, usesOf]
  rfl

end MRCN.Incidence.Wiring

namespace MRCN.Machines.Wire
open Prog Incidence.Wiring Arrangement.Sweep.Raw
open Reg

variable {w : ℕ}

/-- Registers while uses are written: H holds V, Z the current support,
Y the row, O the count and X the uses in reverse. -/
def using' (n V i z y o : ℕ) (xs d : List ℕ) : Regs Reg
  | N => [n]
  | H => [V]
  | C => [i]
  | Z => [z]
  | Y => [y]
  | O => [o]
  | X => xs
  | D => d
  | _ => []

def lineBody (_ : Unit) : Machine Unit :=
  emits X [(Z,0),(Z,1),(Z,2),(Z,3)] ;; bump Z 4 ;; bump O 36 ;; incr C

def signBody (_ : Unit) : Machine Unit :=
  (isZero D).bind fun z => (emits X [(Z,0),(Z,1),(Y,0),(Z, if z then 2 else 3)] ;; drop D ;; bump O 36 ;; incr C) ;;
    (cmp C N).bind fun o => if o = .lt then bump Z 4 else reset C ;; incr Y ;; drop Z ;; dup H Z

theorem lines_does {n V M : ℕ} (d : List ℕ) (h1 : V + 40*n + 40 ≤ M) (hM : M < 2^w) :
    Does w (upto C N lineBody ()) (using' n V 0 V 0 0 [] d) ()
      (using' n V n (V + 4*n) 0 (36*n) ((List.range n).flatMap fun i => lineUse (V + 4*i)).reverse d) (53*n + 2) := by
  have q := upto_does (w := w) (C := C) (N := N) (by decide) (body := lineBody) (m := n) (by omega) (fun _ => ())
    (fun i => using' n V i (V + 4*i) 0 (36*i) ((List.range i).flatMap fun i => lineUse (V + 4*i)).reverse d) 51
    (fun i => ⟨[], rfl⟩) (fun i => ⟨[], rfl⟩) (fun i hi => by
      refine Does.to ((emits_does _ ?_).andThen ((bump_does (a := Z) (x := V+4*i) (l := []) 4 (by simp [using']) (by omega)).andThen
        ((bump_does (a := O) (x := 36*i) (l := []) 36 (by simp [using']) (by omega)).andThen
          (incr_does (x := i) (l := []) (by simp [using']) (by omega))))) rfl ?_ (by simp [emitCost])
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, item, using', List.headD_cons]
        refine ⟨⟨by decide, by simp, by omega⟩, ⟨by decide, by simp, by omega⟩, ⟨by decide, by simp, by omega⟩, by decide, by simp, by omega⟩
      · funext k
        cases k <;> simp [using', item, lineUse, List.range_succ, Nat.mul_add, Nat.add_assoc])
  exact q.to rfl rfl (by ring_nf; omega)

theorem mod_div_step {n p : ℕ} (h : 0 < n) :
    (p % n + 1 < n → (p+1) % n = p % n + 1 ∧ (p+1) / n = p / n) ∧
    (¬p % n + 1 < n → (p+1) % n = 0 ∧ (p+1) / n = p / n + 1) := by
  have e := Nat.div_add_mod p n
  have l := Nat.mod_lt p h
  generalize p / n = q at *
  generalize p % n = r at *
  subst e
  constructor
  · intro g
    rw [Nat.add_assoc]
    exact ⟨by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt g], by rw [Nat.mul_add_div h, Nat.div_eq_of_lt g, Nat.add_zero]⟩
  · intro g
    rw [show n*q + r + 1 = n*(q+1) by rw [Nat.mul_add]; omega]
    exact ⟨Nat.mul_mod_right _ _, Nat.mul_div_cancel_left _ h⟩

/-- Read zeros and ones back as bits. -/
def tb (d : List ℕ) : List Bool := d.map fun x => decide (x ≠ 0)

theorem tb_toNat (bits : List Bool) : tb (bits.map Bool.toNat) = bits := by
  rw [tb, List.map_map]
  conv_rhs => rw [← List.map_id bits]
  apply List.map_congr_left
  intro b _
  cases b <;> rfl

/-- Uses of the bits stored in a list of zeros and ones. -/
def signUses (V n : ℕ) (l : List ℕ) : List ℕ := (tb l).zipIdx.flatMap fun (b, p) => signUse V n b p

theorem signUses_snoc (V n : ℕ) (d : List ℕ) (x : ℕ) :
    signUses V n (d ++ [x]) = signUses V n d ++ signUse V n (decide (x ≠ 0)) d.length := by
  simp [signUses, tb, List.zipIdx_append]

theorem signs_does {n V M : ℕ} (l : List ℕ) (xs : List ℕ) (hl : ∀ x ∈ l, x ≤ 1) (hn : l ≠ [] → 0 < n)
    (h1 : V + 40*n + 40*l.length + 40 ≤ M) (hM : M < 2^w) :
    Does w (each D signBody ()) (using' n V 0 V 0 (36*n) xs l) ()
      (using' n V (l.length % n) (V + 4*(l.length % n)) (l.length / n) (36*(n + l.length))
        ((signUses V n l).reverse ++ xs) []) (60*l.length + 2) := by
  have q := each_does (w := w) (P := D) (body := signBody) (l := l) (fun _ => ())
    (fun d r => using' n V (d.length % n) (V + 4*(d.length % n)) (d.length / n) (36*(n + d.length))
        ((signUses V n d).reverse ++ xs) r) 58
    (fun d r => rfl) (fun d x r e => by
      have hx : x ≤ 1 := hl x (by simp [e])
      have n0 : 0 < n := hn (by simp [e])
      have ld : d.length < l.length := by rw [e]; simp
      have ml := Nat.mod_lt d.length n0
      have dl := Nat.div_le_self d.length n
      obtain ⟨s1, s2⟩ := mod_div_step (n := n) (p := d.length) n0
      have first := (isZero_does (w := w) (a := D) (x := x) (l := r) (v := using' n V (d.length % n) (V + 4*(d.length % n))
        (d.length / n) (36*(n + d.length)) ((signUses V n d).reverse ++ xs) (x :: r)) rfl)
      have work : Does w (emits X [(Z,0),(Z,1),(Y,0),(Z, if decide (x = 0) then 2 else 3)] ;; drop D ;; bump O 36 ;; incr C)
          (using' n V (d.length % n) (V + 4*(d.length % n)) (d.length / n) (36*(n + d.length)) ((signUses V n d).reverse ++ xs) (x :: r)) ()
          (using' n V (d.length % n + 1) (V + 4*(d.length % n)) (d.length / n) (36*(n + (d.length + 1)))
            ((signUses V n d ++ signUse V n (decide (x ≠ 0)) d.length).reverse ++ xs) r) 46 := by
        refine Does.to ((emits_does _ ?_).andThen ((drop_does (x := x) (l := r) (by simp [using']) (by omega)).andThen
          ((bump_does (a := O) (x := 36*(n + d.length)) (l := []) 36 (by simp [using']) (by omega)).andThen
            (incr_does (x := d.length % n) (l := []) (by simp [using']) (by omega))))) rfl ?_
            (by by_cases h : x = 0 <;> simp [emitCost, h])
        · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, item, using', List.headD_cons]
          refine ⟨⟨by decide, by simp, by omega⟩, ⟨by decide, by simp, by omega⟩, ⟨by decide, by simp, by omega⟩, by decide, by simp, ?_⟩
          split <;> omega
        · funext k
          cases k <;> simp [using', item, signUse, Nat.mul_add, Nat.add_assoc]
      have c := cmp_does (w := w) (a := C) (b := N) (by decide) (x := d.length % n + 1) (y := n) (l := []) (k := [])
        (v := using' n V (d.length % n + 1) (V + 4*(d.length % n)) (d.length / n) (36*(n + (d.length + 1)))
            ((signUses V n d ++ signUse V n (decide (x ≠ 0)) d.length).reverse ++ xs) r) rfl rfl (by omega) (by omega)
      dsimp only
      rw [signUses_snoc, List.length_append, List.length_singleton]
      by_cases h : d.length % n + 1 < n
      · rw [compare_lt_iff_lt.mpr h] at c
        rw [(s1 h).1, (s1 h).2]
        refine Does.to (p := signBody ()) (Does.bind first (work.andThen (Does.bind c (bump_does (a := Z) (x := V + 4*(d.length % n)) (l := []) 4
          rfl (by omega))))) rfl ?_ (by omega)
        funext k; cases k <;> simp [using', Nat.mul_add, Nat.add_assoc]
      · rw [show d.length % n + 1 = n by omega, compare_eq_iff_eq.mpr rfl] at c
        rw [(s2 h).1, (s2 h).2]
        rw [show d.length % n + 1 = n by omega] at work
        refine Does.to (p := signBody ()) (Does.bind first (work.andThen (Does.bind c ((reset_does (a := C) (x := n) (l := []) rfl (by omega)).andThen
          ((incr_does (a := Y) (x := d.length / n) (l := []) (by simp [using']) (by omega)).andThen
            ((drop_does (a := Z) (x := V + 4*(d.length % n)) (l := []) (by simp [using']) (by omega)).andThen
              (dup_does (a := H) (b := Z) (by decide) (x := V) (l := []) (by simp [using']) (by omega)))))))) rfl ?_ (by omega)
        funext k; cases k <;> simp [using'])
  have e0 : using' n V (([] : List ℕ).length % n) (V + 4*(([] : List ℕ).length % n)) (([] : List ℕ).length / n)
      (36*(n + ([] : List ℕ).length)) ((signUses V n []).reverse ++ xs) l =
      using' n V 0 V 0 (36*n) xs l := by simp [signUses, tb]
  dsimp only at q
  rw [e0] at q
  exact q.to rfl rfl (by ring_nf; omega)

/-- From the decoder's registers to the first loop. -/
def setup : Machine Unit :=
  plus N A H ;; incr H ;; drop A ;; drop C ;; zero C ;; dup H Z ;; zero Y ;; zero O ;; flip B D

/-- Return the wire and its support to the start. -/
def rewind : Machine Unit := drop C ;; zero C ;; drop Z ;; dup H Z

def usesProg : Machine Unit := setup ;; upto C N lineBody () ;; rewind ;; each D signBody ()

theorem setup_does {n M : ℕ} (l : List ℕ) (hl : ∀ x ∈ l, x ≤ 1) (h : n + n.choose 2 + 2 ≤ M) (hM : M < 2^w) :
    Does w setup (fun k => match k with | N => [n] | C => [n.choose 2] | A => [n.choose 2] | B => l.reverse | _ => []) ()
      (using' n (n + n.choose 2 + 1) 0 (n + n.choose 2 + 1) 0 0 [] l) (3*l.length + 10) := by
  refine Does.to ((plus_does (a := N) (b := A) H (by decide) (x := n) (y := n.choose 2) (l := []) (k := []) rfl rfl (by omega) (by omega)).andThen
    ((incr_does (a := H) (x := n + n.choose 2) (l := []) (by simp) (by omega)).andThen
    ((drop_does (a := A) (x := n.choose 2) (l := []) (by simp) (by omega)).andThen
    ((drop_does (a := C) (x := n.choose 2) (l := []) (by simp) (by omega)).andThen
    ((zero_does C _).andThen
    ((dup_does (a := H) (b := Z) (by decide) (x := n + n.choose 2 + 1) (l := []) (by simp) (by omega)).andThen
    ((zero_does Y _).andThen ((zero_does O _).andThen
      (flip_does (a := B) (b := D) (by decide) l.reverse (by simp) (fun x hx => by
        have := hl x (List.mem_reverse.mp hx); omega)))))))))) rfl ?_ (by simp; omega)
  funext k
  cases k <;> simp [using']

theorem rewind_does {n V o M : ℕ} (xs l : List ℕ) (h : V + 4*n ≤ M) (hM : M < 2^w) :
    Does w rewind (using' n V n (V + 4*n) 0 o xs l) () (using' n V 0 V 0 o xs l) 4 := by
  refine Does.to ((drop_does (a := C) (x := n) (l := []) rfl (by omega)).andThen ((zero_does C _).andThen
    ((drop_does (a := Z) (x := V + 4*n) (l := []) (by simp [using']) (by omega)).andThen
    (dup_does (a := H) (b := Z) (by decide) (x := V) (l := []) (by simp [using']) (by omega))))) rfl ?_ (by omega)
  funext k
  cases k <;> simp [using']

theorem usesProg_does {n V M : ℕ} (D : Diagram n) (hV : V = n + n.choose 2 + 1) (h : 40*(V*n) + 40*V + 40*n + 80 ≤ M)
    (hM : M < 2^w) :
    ∃ i z y, Does w usesProg (checked n (ranks D.initial ++ D.word.map Subtype.val)) ()
      (using' n V i z y (9*(Incidence.Compute.uses (source D)).length) (Incidence.Compute.uses (source D)).reverse [])
      (63*(V*n) + 53*n + 30) ∧ i ≤ M ∧ z ≤ M ∧ y ≤ M := by
  have len : (tableL D).1.length = V := by rw [tableL_length, Arrangement.count, hV]; omega
  have flat : (tableL D).1.flatten.length = V*n := by
    have : (tableL D).1.map List.length = List.replicate V n := by
      rw [← len]; exact List.eq_replicate_iff.mpr ⟨by simp, by simpa using fun r hr => row_width D r hr⟩
    rw [List.length_flatten, this, List.sum_replicate, smul_eq_mul]
  let l := digits (tableL D).1
  have ll : l.length = V*n := by simp only [l, digits, List.length_map, flat]
  have hl : ∀ x ∈ l, x ≤ 1 := by
    intro x hx
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx
    cases b <;> simp
  have hn : l ≠ [] → 0 < n := fun h => by
    rcases Nat.eq_zero_or_pos n with e | e
    · exact absurd (List.length_eq_zero_iff.mp (by rw [ll, e, Nat.mul_zero])) h
    · exact e
  have us : Incidence.Compute.uses (source D) = (List.range n).flatMap (fun i => lineUse (V + 4*i)) ++ signUses V n l := by
    have := uses_flat (tableL D).1 (row_width D)
    rw [len] at this
    change Incidence.Compute.uses ⟨n, (tableL D).1.length, entries (tableL D).1⟩ = _
    rw [len, this, usesOf, signUses, show tb l = (tableL D).1.flatten from tb_toNat _]
  have ul : (Incidence.Compute.uses (source D)).length = 4*(n + V*n) := by
    rw [Incidence.Compute.use_count, Incidence.Compute.test_count, source_length, Arrangement.count, show 1 + n + n.choose 2 = V by omega]; rfl
  have start : checked n (ranks D.initial ++ D.word.map Subtype.val) =
      fun k => match k with | N => [n] | C => [n.choose 2] | A => [n.choose 2] | B => l.reverse | _ => [] := by
    funext k
    cases k <;> first | rfl | exact congrArg (fun L => (digits L).reverse) (tableRows_eq D)
  have small : V*n ≤ 40*(V*n) := by omega
  have ml : l.length % n ≤ n := by
    rcases Nat.eq_zero_or_pos n with e | e
    · rw [ll, e]; simp
    · exact (Nat.mod_lt _ e).le
  have dl : l.length / n ≤ V*n := ll ▸ Nat.div_le_self _ _
  refine ⟨l.length % n, V + 4*(l.length % n), l.length / n, ?_, by omega, by omega, by omega⟩
  rw [start]
  subst hV
  refine Does.to (p := usesProg) ((setup_does l hl (by omega) hM).andThen ((lines_does l (by omega) hM).andThen
    ((rewind_does _ l (by omega) hM).andThen
    (signs_does l ((List.range n).flatMap fun i => lineUse (n + n.choose 2 + 1 + 4*i)).reverse hl hn (by rw [ll]; omega) hM)))) rfl ?_ ?_
  · rw [ul, us, List.reverse_append, ll]
    congr 1; ring
  · rw [ll]; omega

end MRCN.Machines.Wire
