import MRCN.DiskLevels

/-! # Resolving simultaneous events
The weak triple inequalities give a linear order at every cut. Within
one level sort increasing pairs by their first endpoint in reverse order
after the level, then by their second endpoint in order before the level.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 250000
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk.Drawing
open Finset
variable {X I : Type} [Fintype X] [Fintype I] {G : I → Pair X}
  {arc : I → unitInterval → Pt} (D : Drawing G arc)

def precedes (h : ℕ) (a b : X) :=
  (D.v a < D.v b ∧ h ≤ D.level a b) ∨ (D.v b < D.v a ∧ D.level b a < h)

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

end MRCN.Split.Pseudolinear.Disk.Drawing
