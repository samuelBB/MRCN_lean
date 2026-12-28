import MRCN.IncidenceTable
import Mathlib.Logic.Equiv.Fin.Basic

/-! Read a duplicate-free list of signed incidences in its supplied order. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Incidence.Compute
open Bounded

def testPoint (t : Test) (k : Fin 4) : ℕ := ![t.1,t.2.1,t.2.2.1,t.2.2.2] k

theorem use_lookup (ts : List Test) (i : ℕ) (t : Test) (h : ts[i]? = some t) (k : Fin 4) :
    (ts.flatMap Test.points)[4*i+k.val]? = some (testPoint t k) := by
  induction ts generalizing i with
  | nil => simp at h
  | cons u ts ih =>
    rcases u with ⟨a,b,c,d⟩
    cases i with
    | zero =>
      simp at h
      subst t
      fin_cases k <;> rfl
    | succ i =>
      rw [show 4*(i+1)+k.val = 4*i+k.val+1+1+1+1 by omega]
      simpa only [List.flatMap_cons, Test.points, List.cons_append, List.nil_append,
        List.getElem?_cons_succ] using ih i (by simpa using h)

variable (D : Input)
abbrev Line := Fin D.lines
abbrev Point := Fin D.witnesses
abbrev Entry (R : Line D → Finset (Point D)) := {p : Line D × Point D // p.2 ∈ R p.1}

def baseLabel : Base (Line D) (Point D) → ℕ
  | .inl v => v.val
  | .inr (i,k) => support D i.val k.val

theorem baseLabel_injective : Function.Injective (baseLabel D) := by
  rintro (v | ⟨i,k⟩) (w | ⟨j,l⟩) h <;> simp only [baseLabel,support] at h
  · exact congrArg Sum.inl (Fin.ext h)
  · omega
  · omega
  · have hi : i = j := Fin.ext (by omega)
    have hk : k = l := Fin.ext (by omega)
    rw [hi,hk]

theorem baseLabel_bound (x : Base (Line D) (Point D)) : baseLabel D x < baseCount D := by
  rcases x with v | ⟨i,k⟩ <;> simp only [baseLabel,support,baseCount] <;> omega

variable (R : Line D → Finset (Point D)) (pos : Line D → Point D → Bool)
    (idx : Entry D R ≃ Fin D.signs.length)

def testIndex : Bounded.Test R ≃ Fin (tests D).length :=
  ((Equiv.refl (Line D)).sumCongr idx).trans (finSumFinEquiv.trans (finCongr (test_count D).symm))

def useIndex : Use R ≃ Fin (uses D).length :=
  ((testIndex D R idx).prodCongr (Equiv.refl (Fin 4))).trans
    (finProdFinEquiv.trans (finCongr (by rw [use_count, Nat.mul_comm])))

theorem useIndex_layout (t : Bounded.Test R) (k : Fin 4) :
    (useIndex D R idx (t,k)).val = 4 * (testIndex D R idx t).val + k.val := Nat.add_comm _ _

def entryLabel (p : Entry D R) : ℕ × ℕ × Bool :=
  (p.val.1.val,p.val.2.val,pos p.val.1 p.val.2)

variable (lookup : ∀ p, D.signs[(idx p).val]? = some (entryLabel D R pos p))

include lookup in
theorem useIndex_labels (u : Use R) :
    (uses D)[(useIndex D R idx u).val]? = some (baseLabel D (pt R pos u)) := by
  rcases u with ⟨t,k⟩
  rw [useIndex_layout, uses]
  rcases t with i | p
  · have h : (tests D)[(testIndex D R idx (.inl i)).val]? =
        some (support D i 0,support D i 1,support D i 2,support D i 3) := by
      change (tests D)[i.val]? = _
      rw [tests,List.getElem?_append_left (by simp)]
      simp
    rw [use_lookup _ _ _ h]
    fin_cases k <;> rfl
  · have h : (tests D)[(testIndex D R idx (.inr p)).val]? =
        some (support D p.val.1 0, support D p.val.1 1, p.val.2.val,
          support D p.val.1 (if pos p.val.1 p.val.2 then 3 else 2)) := by
      change (tests D)[D.lines+(idx p).val]? = _
      rw [tests,List.getElem?_append_right (by simp)]
      simp only [List.length_map,List.length_range,Nat.add_sub_cancel_left,List.getElem?_map,lookup]
      rfl
    rw [use_lookup _ _ _ h]
    fin_cases k <;> simp [testPoint,pt,baseLabel]
    split <;> rfl

include lookup in
theorem indexed_table_iff : TableRealizes (table D) ↔ Orig R pos :=
  table_iff R pos D (baseLabel D) (baseLabel_injective D) (baseLabel_bound D)
    (testIndex D R idx) (useIndex D R idx) (useIndex_labels D R pos idx lookup)
    (useIndex_layout D R idx)

/-- Each prescribed incidence occurs once and with its prescribed bit.
The order is arbitrary. This excludes both duplicates and conflicting bits. -/
def Presents : Prop :=
  D.signs.Nodup ∧ ∀ s, s ∈ D.signs ↔ ∃ p, entryLabel D R pos p = s

theorem entryLabel_injective : Function.Injective (entryLabel D R pos) := by
  intro p q h
  simp only [entryLabel, Prod.mk.injEq] at h
  exact Subtype.ext (Prod.ext (Fin.ext h.1) (Fin.ext h.2.1))

theorem presents_index (h : Presents D R pos) :
    ∃ e : Entry D R ≃ Fin D.signs.length, ∀ p,
      D.signs[(e p).val]? = some (entryLabel D R pos p) := by
  have mem (p) := (h.2 _).mpr ⟨p,rfl⟩
  choose ix lt val using fun p => List.mem_iff_getElem.mp (mem p)
  let f (p) : Fin D.signs.length := ⟨ix p,lt p⟩
  have read (p) : D.signs[(f p).val]? = some (entryLabel D R pos p) := by
    rw [List.getElem?_eq_getElem (f p).isLt]
    exact congrArg some (val p)
  have inj : Function.Injective f := by
    intro p q eq
    apply entryLabel_injective D R pos
    apply Option.some.inj
    rw [← read, ← read, eq]
  have surj : Function.Surjective f := by
    intro i
    obtain ⟨p,hp⟩ := (h.2 _).mp (List.getElem_mem i.isLt)
    refine ⟨p,Fin.ext ?_⟩
    exact h.1.getElem_inj_iff.mp ((val p).trans hp)
  exact ⟨Equiv.ofBijective f ⟨inj,surj⟩, read⟩

theorem presented_table_iff (h : Presents D R pos) :
    TableRealizes (table D) ↔ Orig R pos := by
  obtain ⟨e,he⟩ := presents_index D R pos h
  exact indexed_table_iff D R pos e he

def Input.UniqueKeys : Prop :=
  (D.signs.map fun s => (s.1,s.2.1)).Nodup

def inputReaders (i : Line D) : Finset (Point D) :=
  Finset.univ.filter fun v => ∃ b : Bool, (i.val,v.val,b) ∈ D.signs

def inputBit (i : Line D) (v : Point D) : Bool :=
  decide ((i.val,v.val,true) ∈ D.signs)

theorem inputBit_eq (unique : D.UniqueKeys) (i : Line D) (v : Point D) (b : Bool)
    (mem : (i.val,v.val,b) ∈ D.signs) : inputBit D i v = b := by
  cases b
  · have no : (i.val,v.val,true) ∉ D.signs := by
      intro yes
      have bad := List.inj_on_of_nodup_map unique mem yes rfl
      simp at bad
    simp [inputBit,no]
  · simp [inputBit,mem]

theorem input_presents (wf : D.WellFormed) (unique : D.UniqueKeys) :
    Presents D (inputReaders D) (inputBit D) := by
  refine ⟨List.Nodup.of_map (fun s : ℕ × ℕ × Bool => (s.1,s.2.1)) unique,?_⟩
  rintro ⟨i,v,b⟩
  constructor
  · intro mem
    obtain ⟨hi,hv⟩ := wf i v b mem
    let l : Line D := ⟨i,hi⟩
    let w : Point D := ⟨v,hv⟩
    have hw : w ∈ inputReaders D l :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,mem⟩
    exact ⟨⟨(l,w),hw⟩,congrArg (fun bit => (i,v,bit)) (inputBit_eq D unique l w b mem)⟩
  · rintro ⟨⟨⟨l,w⟩,hw⟩,he⟩
    obtain ⟨s,hs⟩ := (Finset.mem_filter.mp hw).2
    rw [← he]
    change (l.val,w.val,inputBit D l w) ∈ D.signs
    rwa [inputBit_eq D unique l w s hs]

/-- One genuine oriented line for every input line, satisfying each listed bit. -/
def Input.Realizable : Prop :=
  ∃ (z : Point D → Pt) (L : Line D → Form), ∀ i, Source.Genuine (L i) ∧
    ∀ (v : Point D) (b : Bool), (i.val,v.val,b) ∈ D.signs →
      if b then 0 < (L i).val (z v) else (L i).val (z v) < 0

theorem input_table_iff (wf : D.WellFormed) (unique : D.UniqueKeys) :
    TableRealizes (table D) ↔ D.Realizable := by
  rw [presented_table_iff D _ _ (input_presents D wf unique)]
  constructor
  · rintro ⟨z,L,h⟩
    refine ⟨z,L,fun i => ⟨(h i).1,?_⟩⟩
    intro v b hb
    have hv : v ∈ inputReaders D i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,hb⟩
    simpa only [inputBit_eq D unique i v b hb] using (h i).2 v hv
  · rintro ⟨z,L,h⟩
    refine ⟨z,L,fun i => ⟨(h i).1,?_⟩⟩
    intro v hv
    obtain ⟨b,hb⟩ := (Finset.mem_filter.mp hv).2
    rw [inputBit_eq D unique i v b hb]
    exact (h i).2 v b hb

end MRCN.Incidence.Compute
