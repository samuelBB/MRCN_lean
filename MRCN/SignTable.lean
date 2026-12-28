import MRCN.DiskPreserve

/-! # Completing a table of signs to an acyclic order type
The completion of a disk drawing uses only the signs of the vertices against
the supports, an order of the supports, an order of the vertices and one
inequality (`ordered`). This module repeats that argument for such tables, so
that it applies to drawings whose supports are arbitrary curves.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 650000
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk
open Finset

structure SignTable (X I : Type) where
  v : X → ℕ
  v_inj : Function.Injective v
  ht : I → ℕ
  ht_inj : Function.Injective ht
  gap : I → X → ℝ
  ordered : ∀ {i j : I} {a b : X}, ht i < ht j → v a < v b → 0 ≤ gap i a → gap j a ≤ 0 →
    gap i b ≤ 0 → 0 ≤ gap j b → False

namespace SignTable
variable {X I : Type} (D : SignTable X I)

section
variable [Fintype I]

def base (i : I) := 2 * D.ht i + 1

def rise (a b : X) (i : I) : ℕ :=
  if D.gap i a ≤ 0 ∧ 0 ≤ D.gap i b then
    D.base i + if D.gap i a = 0 ∧ D.gap i b = 0 then 0 else 1
  else 0

def level (a b : X) := univ.sup (D.rise a b)

theorem below (a b : X) (i : I) : D.rise a b i ≤ D.level a b :=
  le_sup (f:=D.rise a b) (mem_univ i)

theorem witness {a b : X} (p : 0 < D.level a b) :
    ∃ i, D.level a b = D.rise a b i ∧ D.gap i a ≤ 0 ∧ 0 ≤ D.gap i b := by
  obtain ⟨i,_,e⟩ := exists_mem_eq_sup (univ : Finset I)
    (by by_contra h; simp [level,not_nonempty_iff_eq_empty.mp h] at p) (D.rise a b)
  refine ⟨i,e,?_⟩
  by_contra h
  rw [level,e,rise,if_neg h] at p
  contradiction

theorem weak_between {a b c : X} (ab : D.v a < D.v b) (bc : D.v b < D.v c) :
    (D.level a b ≤ D.level a c ∧ D.level a c ≤ D.level b c) ∨
    (D.level b c ≤ D.level a c ∧ D.level a c ≤ D.level a b) := by
  have upper : D.level a c ≤ max (D.level a b) (D.level b c) := by
    apply Finset.sup_le
    intro i _
    apply le_trans _ (max_le_max (D.below a b i) (D.below b c i))
    unfold rise
    grind
  suffices D.level a b ≤ D.level a c ∨ D.level b c ≤ D.level a c by omega
  by_contra! bad
  obtain ⟨i,e,ai,bi⟩ := D.witness (Nat.zero_le _ |>.trans_lt bad.1)
  obtain ⟨j,f,bj,cj⟩ := D.witness (Nat.zero_le _ |>.trans_lt bad.2)
  have li := (D.below a c i).trans_lt bad.1
  have lj := (D.below a c j).trans_lt bad.2
  rw [e] at li
  rw [f] at lj
  rcases lt_trichotomy (D.ht i) (D.ht j) with h|h|h
  · have ci : 0 < D.gap i c := lt_of_not_ge fun u => D.ordered h bc bi bj u cj
    simp [rise,ai,bi,ci.le,ci.ne'] at li
    split at li <;> omega
  · obtain rfl := D.ht_inj h
    unfold rise at li lj
    grind
  · have aj : D.gap j a < 0 := lt_of_not_ge fun u => D.ordered h ab u ai bj bi
    simp [rise,bj,cj,aj.le,aj.ne] at lj
    split at lj <;> omega

theorem falling {a b : X} {i : I} (ab : D.v a < D.v b)
    (ai : 0 ≤ D.gap i a) (bi : D.gap i b ≤ 0) :
    D.level a b ≤ D.base i ∧
      (D.level a b = D.base i → D.gap i a = 0 ∧ D.gap i b = 0) := by
  by_cases p : 0 < D.level a b
  · obtain ⟨j,e,aj,bj⟩ := D.witness p
    rcases lt_trichotomy (D.ht i) (D.ht j) with h|h|h
    · exact (D.ordered h ab ai aj bi bj).elim
    · obtain rfl := D.ht_inj h
      have a0 := le_antisymm aj ai
      have b0 := le_antisymm bi bj
      simp [e,rise,a0,b0]
    · rw [e,rise,if_pos ⟨aj,bj⟩]
      unfold base
      split <;> omega
  unfold base
  omega

theorem on_level {a b : X} {i : I} (ab : D.v a < D.v b)
    (ai : D.gap i a = 0) (bi : D.gap i b = 0) : D.level a b = D.base i := by
  apply le_antisymm (D.falling ab ai.ge bi.le).1
  simpa [rise,ai,bi] using D.below a b i

theorem strict_side {a b : X} {i : I} (ab : D.v a < D.v b)
    (ai : D.gap i a = 0 ∨ D.gap i b = 0) (ne : D.gap i a ≠ D.gap i b) :
    (D.gap i a < D.gap i b ∧ D.base i < D.level a b) ∨
    (D.gap i b < D.gap i a ∧ D.level a b < D.base i) := by
  rcases lt_or_gt_of_ne ne with h|h
  · left
    refine ⟨h,lt_of_lt_of_le ?_ (D.below a b i)⟩
    unfold rise
    grind
  right
  have w := D.falling (i:=i) ab (by grind) (by grind)
  exact ⟨h,lt_of_le_of_ne w.1 fun e => ne ((w.2 e).1.trans (w.2 e).2.symm)⟩

end

variable [Fintype X] [Fintype I]

def precedes (h : ℕ) (a b : X) :=
  (D.v a < D.v b ∧ h ≤ D.level a b) ∨ (D.v b < D.v a ∧ D.level b a < h)

omit [Fintype X] in
theorem precedes_trans (h : ℕ) {a b c : X}
    (u : D.precedes h a b) (w : D.precedes h b c) : D.precedes h a c := by
  rcases u with ⟨ab,p⟩|⟨ba,p⟩ <;> rcases w with ⟨bc,q⟩|⟨cb,q⟩
  · have := D.weak_between ab bc
    exact .inl ⟨ab.trans bc,by omega⟩
  · rcases lt_trichotomy (D.v a) (D.v c) with ac|e|ca
    · have := D.weak_between ac cb
      exact .inl ⟨ac,by omega⟩
    · obtain rfl := D.v_inj e
      exact (q.not_ge p).elim
    · have := D.weak_between ca ab
      exact .inr ⟨ca,by omega⟩
  · rcases lt_trichotomy (D.v a) (D.v c) with ac|e|ca
    · have := D.weak_between ba ac
      exact .inl ⟨ac,by omega⟩
    · obtain rfl := D.v_inj e
      exact (p.not_ge q).elim
    · have := D.weak_between bc ca
      exact .inr ⟨ca,by omega⟩
  · have := D.weak_between cb ba
    exact .inr ⟨cb.trans ba,by omega⟩

open scoped Classical in
def posAt (h : ℕ) (a : X) := (univ.filter fun b => D.precedes h b a).card

theorem pos_lt {h : ℕ} {a b : X} (u : D.precedes h a b) : D.posAt h a < D.posAt h b := by
  classical
  apply card_lt_card
  constructor
  · intro c e
    exact mem_filter.mpr ⟨mem_univ _,D.precedes_trans h (mem_filter.mp e).2 u⟩
  · intro sub
    have bad := (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ a,u⟩))).2
    simp [precedes] at bad

def key (a b : X) : ℕ ×ₗ (ℕᵒᵈ ×ₗ ℕ) :=
  let h := D.level a b
  toLex (h,toLex (OrderDual.toDual (D.posAt (h+1) a),D.posAt h b))

def stamp (a b : X) := indexOf (fun e : Pair X => D.key e.1 e.2) (a,b)

theorem earlier {a b c d : X} (lt : D.level a b < D.level c d) :
    D.stamp a b < D.stamp c d := by
  unfold stamp
  rw [index_lt]
  change D.key a b < D.key c d
  exact Prod.Lex.toLex_lt_toLex.mpr (.inl lt)

theorem stamp_chain {a b c : X} (ab : D.v a < D.v b) (bc : D.v b < D.v c) :
    (D.stamp a b < D.stamp a c ∧ D.stamp a c < D.stamp b c) ∨
    (D.stamp b c < D.stamp a c ∧ D.stamp a c < D.stamp a b) := by
  have w := D.weak_between ab bc
  rcases le_or_gt (D.level a b) (D.level b c) with l|l
  · left
    constructor
    · rcases (show D.level a b ≤ D.level a c by omega).eq_or_lt with e|r
      · have p := D.pos_lt (h:=D.level a c) (a:=b) (b:=c) (.inl ⟨bc,by omega⟩)
        unfold stamp
        rw [index_lt]
        change D.key a b < D.key a c
        simp only [key,e,Prod.Lex.toLex_lt_toLex]
        exact .inr ⟨trivial,.inr ⟨trivial,p⟩⟩
      exact D.earlier r
    · rcases (show D.level a c ≤ D.level b c by omega).eq_or_lt with e|r
      · have p := D.pos_lt (h:=D.level b c+1) (a:=b) (b:=a) (.inr ⟨ab,by omega⟩)
        unfold stamp
        rw [index_lt]
        change D.key a c < D.key b c
        simp only [key,e,Prod.Lex.toLex_lt_toLex]
        exact .inr ⟨trivial,.inl p⟩
      exact D.earlier r
  · right
    constructor
    · rcases (show D.level b c ≤ D.level a c by omega).eq_or_lt with e|r
      · have p := D.pos_lt (h:=D.level a c+1) (a:=a) (b:=b) (.inl ⟨ab,by omega⟩)
        unfold stamp
        rw [index_lt]
        change D.key b c < D.key a c
        simp only [key,e,Prod.Lex.toLex_lt_toLex]
        exact .inr ⟨trivial,.inl p⟩
      exact D.earlier r
    · rcases (show D.level a c ≤ D.level a b by omega).eq_or_lt with e|r
      · have p := D.pos_lt (h:=D.level a b) (a:=c) (b:=b) (.inr ⟨bc,l⟩)
        unfold stamp
        rw [index_lt]
        change D.key a c < D.key a b
        simp only [key,e,Prod.Lex.toLex_lt_toLex]
        exact .inr ⟨trivial,.inr ⟨trivial,p⟩⟩
      exact D.earlier r

def time (a b : X) := if D.v a < D.v b then D.stamp a b else D.stamp b a

theorem time_swap (a b : X) : D.time a b = D.time b a := by
  rcases lt_trichotomy (D.v a) (D.v b) with l|e|r
  · simp [time,l,l.not_gt]
  · rw [D.v_inj e]
  · simp [time,r,r.not_gt]

theorem chain {a b c : X} (ab : D.v a < D.v b) (bc : D.v b < D.v c) :
    (D.time a b < D.time a c ∧ D.time a c < D.time b c) ∨
    (D.time b c < D.time a c ∧ D.time a c < D.time a b) := by
  simp only [time,if_pos ab,if_pos bc,if_pos (ab.trans bc)]
  exact D.stamp_chain ab bc

def dir (a b : X) := decide (D.v a ≤ D.v b)

def readTurn (a b c : X) :=
  turn (D.time a b) (D.time a c) (D.dir a b) (D.dir a c)

private def triangle (a b c : X) : Prop :=
  D.time a b ≠ D.time a c ∧ D.time b c ≠ D.time b a ∧ D.time c a ≠ D.time c b ∧
  D.readTurn a b c = D.readTurn b c a ∧ D.readTurn b c a = D.readTurn c a b

private theorem sorted {a b c : X} (ab : D.v a < D.v b) (bc : D.v b < D.v c) :
    D.triangle a b c := by
  have ac := ab.trans bc
  unfold triangle readTurn dir turn
  rw [D.time_swap b a,D.time_swap c a,D.time_swap c b]
  rcases D.chain ab bc with ⟨u,w⟩|⟨u,w⟩ <;>
    simp [ab.le,bc.le,ac.le,ab.not_ge,bc.not_ge,ac.not_ge,
      u,w,u.ne,w.ne,u.ne',w.ne',u.trans w,(u.trans w).ne,(u.trans w).ne',
      u.not_gt,w.not_gt,(u.trans w).not_gt]

private theorem rotate {a b c : X} (h : D.triangle a b c) : D.triangle b c a :=
  ⟨h.2.1,h.2.2.1,h.1,h.2.2.2.2,(h.2.2.2.1.trans h.2.2.2.2).symm⟩

private theorem flip {a b c : X} (h : D.triangle a b c) : D.triangle a c b := by
  refine ⟨h.1.symm,h.2.2.1.symm,h.2.1.symm,?_⟩
  unfold readTurn
  rw [turn_rev h.1,turn_rev h.2.2.1,turn_rev h.2.1]
  exact ⟨congrArg Bool.not (h.2.2.2.1.trans h.2.2.2.2),congrArg Bool.not h.2.2.2.2.symm⟩

private theorem all_triangles (a b c : X) (nd : [a,b,c].Nodup) : D.triangle a b c := by
  simp at nd
  rcases lt_or_gt_of_ne (D.v_inj.ne nd.1.1) with ab|ba
  · rcases lt_or_gt_of_ne (D.v_inj.ne nd.2) with bc|cb
    · exact D.sorted ab bc
    rcases lt_or_gt_of_ne (D.v_inj.ne nd.1.2) with ac|ca
    · exact D.flip (D.sorted ac cb)
    · exact D.rotate (D.sorted ca ab)
  · rcases lt_or_gt_of_ne (D.v_inj.ne nd.1.2) with ac|ca
    · exact D.flip (D.rotate (D.sorted ba ac))
    rcases lt_or_gt_of_ne (D.v_inj.ne nd.2) with bc|cb
    · exact D.rotate (D.rotate (D.sorted bc ca))
    · exact D.flip (D.rotate (D.rotate (D.sorted cb ba)))

def rays : Radial X where
  key := D.time
  dir := D.dir
  sep a b c nd := (D.all_triangles a b c nd).1
  rotate a b c nd := (D.all_triangles a b c nd).2.2.2.1.symm

theorem acyclic : D.rays.turns.Acyclic := by
  intro a b c d nd
  obtain ⟨p,_,first⟩ := exists_min_image univ D.v ⟨a,mem_univ _⟩
  have pos (x : X) : D.rays.dir p x = true := decide_eq_true (first x (mem_univ _))
  exact D.rays.acyclic pos a b c d nd

private theorem edge_time {a b : X} {i : I} (ab : a ≠ b)
    (ai : D.gap i a = 0) (bi : D.gap i b = 0) :
    ∃ p q, D.time a b = D.stamp p q ∧ D.level p q = D.base i := by
  rcases lt_or_gt_of_ne (D.v_inj.ne ab) with h|h
  · exact ⟨a,b,if_pos h,D.on_level h ai bi⟩
  · exact ⟨b,a,if_neg h.not_gt,D.on_level h bi ai⟩

private theorem compare_time {a b c : X} {i : I} (ab : a ≠ b)
    (ai : D.gap i a = 0) (bi : D.gap i b = 0) (ci : D.gap i c ≠ 0) :
    decide (D.time a b < D.time a c) = (D.dir a c == signBit (D.gap i c)) := by
  obtain ⟨p,q,e,f⟩ := D.edge_time ab ai bi
  have ac : a ≠ c := fun eq => ci (eq ▸ ai)
  rw [e]
  rcases lt_or_gt_of_ne (D.v_inj.ne ac) with h|h
  · rw [show D.time a c = D.stamp a c from if_pos h]
    rcases D.strict_side h (.inl ai) (by rw [ai]; exact ci.symm) with ⟨u,w⟩|⟨u,w⟩
    · rw [ai] at u
      simp [dir,h.le,signBit,u,D.earlier (f.trans_lt w)]
    · rw [ai] at u
      simp [dir,h.le,signBit,u.not_gt,(D.earlier (w.trans_eq f.symm)).not_gt]
  · rw [show D.time a c = D.stamp c a from if_neg h.not_gt]
    rcases D.strict_side h (.inr ai) (by rw [ai]; exact ci) with ⟨u,w⟩|⟨u,w⟩
    · rw [ai] at u
      simp [dir,h.not_ge,signBit,u.not_gt,D.earlier (f.trans_lt w)]
    · rw [ai] at u
      simp [dir,h.not_ge,signBit,u,(D.earlier (w.trans_eq f.symm)).not_gt]

/-- On a curve through a and b, the turn at c is the side of c. -/
theorem reads {a b c : X} {i : I} (ab : a ≠ b) (ai : D.gap i a = 0) (bi : D.gap i b = 0)
    (ci : D.gap i c ≠ 0) :
    D.rays.turns.side a b c = (D.dir a b == signBit (D.gap i c)) := by
  have bits : ∀ u v w : Bool, ((v == w) == (u == v)) = (u == w) := by decide
  change D.readTurn a b c = _
  rw [readTurn,turn,D.compare_time ab ai bi ci,bits]

private theorem opposite_sides {a b c d : X} {i : I} (ab : a ≠ b) (ai : D.gap i a = 0)
    (bi : D.gap i b = 0) (opp : D.gap i c * D.gap i d < 0) :
    (D.rays.turns.side a b c != D.rays.turns.side a b d) = true := by
  obtain ⟨u,v⟩ := mul_ne_zero_iff.mp opp.ne
  have bits : ∀ k x y : Bool, ((k == x) != (k == y)) = (x != y) := by decide
  rw [D.reads ab ai bi u,D.reads ab ai bi v,bits]
  exact (bit_opp u v).mpr opp

/-- Two pairs whose curves separate each other cross in the completed order. -/
theorem crosses {e f : Pair X} {i j : I} (he : e.1 ≠ e.2) (hf : f.1 ≠ f.2)
    (sep : separate e f) (e1 : D.gap i e.1 = 0) (e2 : D.gap i e.2 = 0)
    (f1 : D.gap j f.1 = 0) (f2 : D.gap j f.2 = 0)
    (oe : D.gap j e.1 * D.gap j e.2 < 0) (of : D.gap i f.1 * D.gap i f.2 < 0) :
    D.rays.turns.cross e f := by
  refine ⟨?_,Bool.and_eq_true _ _ |>.mpr
    ⟨D.opposite_sides hf f1 f2 oe,D.opposite_sides he e1 e2 of⟩⟩
  unfold separate at sep
  simp
  grind

end SignTable
end MRCN.Split.Pseudolinear.Disk
