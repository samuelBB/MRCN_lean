import MRCN.StackNeighbor

/-! Fixed register templates for the three copy rows or the six mask rows.
Each field is a register top plus a constant. -/
set_option autoImplicit false
namespace MRCN.Machines.Wire.Gadget
open Reg Incidence.Compute Incidence.Wiring
abbrev Ref := Reg × ℕ
abbrev Pattern := List (List (Ref × Bool))

def tri (g : Reg) (off : ℕ) (s : ℕ → Bool) :=
  (List.range 3).map fun j => ((g,off+j),s j)

def copies (first next : Bool) : Pattern :=
  (List.range 3).map fun r =>
    (if first then [((P,0),false)] else tri Z 0 (fun _ => false)) ++
    (if next then tri Y 0 (fun j => r != j) else []) ++
    tri Z 3 (fun j => r != j) ++ tri Z 6 (fun j => r == j)

def checks : Pattern :=
  masks.map fun code => (List.range 4).flatMap fun k =>
    tri Z (9*k+3) (fun _ => code.testBit k)

def readRows (v : Regs Reg) (p : Pattern) :=
  p.map fun r => r.map fun (a,b) => (item v a,b)

theorem copies_value {v : Regs Reg} {a i x u : ℕ} {ps : List ℕ}
    (hp : v P = x::ps) (hz : v Z = [a+9*i]) (adj : Bool × Option ℕ)
    (hy : v Y = [a+9*adj.2.getD u]) :
    readRows v (copies adj.1 adj.2.isSome) = copyRowsFrom a x i adj := by
  rcases adj with ⟨b,_|j⟩ <;> cases b <;>
    simp [readRows,copies,copyRowsFrom,tri,triple,corner,List.map_map,Function.comp_def,
      item,hp,hz,hy,Nat.add_assoc]

theorem checks_value {v : Regs Reg} {a i : ℕ} (hz : v Z = [a+36*i]) :
    readRows v checks = testRows a i := by
  simp [readRows,checks,testRows,tri,triple,corner,List.map_map,Function.comp_def,
    item,hz,List.map_flatMap,Nat.mul_add,Nat.add_assoc,← Nat.mul_assoc]

def rowCode (r : List (Ref × Bool)) (i : ℕ) : List Ref :=
  let c := 4*i
  let q := r.length+1
  [(O,c),(O,c+1),(H,0),(O,c+2),(O,c+3),(K,1),
   (O,c),(O,c+2),(K,q),(O,c),(O,c+3),(K,q)] ++
  r.flatMap fun (f,b) => [f,(O,c),(K,1),f,(O,c+(if b then 3 else 2)),(K,1)]

def code (p : Pattern) := p.zipIdx.flatMap fun (r,i) => rowCode r i

def fieldsAt (o h : ℕ) (rs : List (List Sign)) :=
  pack id (rs.zipIdx.flatMap fun (r,i) => rowEdges o h i r)

theorem fields_append (o h : ℕ) (rs ss : List (List Sign)) :
    fieldsAt o h (rs++ss) = fieldsAt o h rs ++ fieldsAt (o+4*rs.length) h ss := by
  have shift (k : ℕ) : (ss.zipIdx k).flatMap (fun (r,i) => rowEdges o h i r) =
      ss.zipIdx.flatMap (fun (r,i) => rowEdges (o+4*k) h i r) := by
    rw [List.zipIdx_eq_map_add]
    simp [List.flatMap_map,rowEdges,Nat.mul_add,Nat.add_assoc]
  simp [fieldsAt,pack,List.zipIdx_append,shift]

theorem code_value {v : Regs Reg} {o h : ℕ} (ho : v O = [o]) (hh : v H = [h]) (hk : v K = [0])
    (p : Pattern) : (code p).map (item v) = fieldsAt o h (readRows v p) := by
  simp only [code,fieldsAt,pack,readRows,List.zipIdx_map,List.flatMap_map,
    List.map_flatMap,List.flatMap_assoc]
  apply List.flatMap_congr
  rintro ⟨r,i⟩ -
  simp [rowCode,rowEdges,List.map_flatMap,List.flatMap_assoc,List.flatMap_map,
    item,ho,hh,hk,Nat.add_assoc]


def size (p : Pattern) := (p.map List.length).sum

def small (p : Pattern) (extra : Bool) : Bool :=
  p.length ≤ 6 && size p ≤ 72 &&
  p.all fun r => r.length ≤ 12 && r.all fun (f,_) =>
    f.2 ≤ 36 && (f.1 == Z || (extra && (f.1 == P || f.1 == Y)))

theorem copies_small (b c : Bool) : small (copies b c) true = true := by
  cases b <;> cases c <;> decide

theorem checks_small : small checks false = true := by decide

theorem code_safe {p : Pattern} {b : Bool} (hp : small p b = true) {f : Ref} (hf : f ∈ code p) :
    f.2 ≤ 36 ∧ (f.1 = H ∨ f.1 = K ∨ f.1 = O ∨ f.1 = Z ∨ b = true ∧ (f.1 = P ∨ f.1 = Y)) := by
  simp only [small,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at hp
  obtain ⟨⟨r,i⟩,hi,hf⟩ := List.mem_flatMap.mp hf
  obtain ⟨hi,e⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hi)
  obtain ⟨hr,h⟩ := hp.2 r (e ▸ List.getElem_mem hi)
  have l := hp.1.1
  simp only [rowCode,List.mem_append] at hf
  rcases hf with hf|hf
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
  · obtain ⟨⟨g,s⟩,hg,hf⟩ := List.mem_flatMap.mp hf
    have hh := h _ hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hh] <;> first | exact hh.2 | omega | (split <;> omega)

theorem code_cost {p : Pattern} {b : Bool} (hp : small p b = true) :
    emitCost (code p) ≤ 18648 := by
  have h (l : List Ref) (hl : ∀ x ∈ l, x.2 ≤ 36) : emitCost l ≤ 37*l.length := by
    induction l with
    | nil => simp [emitCost]
    | cons x xs ih =>
      specialize ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
      have := hl x List.mem_cons_self
      simp [emitCost] at *
      omega
  refine (h _ (fun _ hf => (code_safe hp hf).1)).trans ?_
  have len : (code p).length = 12*p.length + 6*size p := by
    have aux (l : List (List (Ref × Bool) × ℕ)) :
        (l.flatMap fun (r,i) => rowCode r i).length = 12*l.length + 6*size (l.map Prod.fst) := by
      induction l with
      | nil => rfl
      | cons a l ih =>
        obtain ⟨r,i⟩ := a
        have e : (rowCode r i).length = 12+6*r.length := by
          simp [rowCode,List.length_flatMap,List.map_const',Nat.mul_comm]; omega
        rw [List.flatMap_cons,List.length_append,e,ih]
        simp only [List.length_cons,List.map_cons,size,List.sum_cons]
        omega
    simpa [code,List.zipIdx_map_fst] using aux p.zipIdx
  simp only [small,Bool.and_eq_true,decide_eq_true_eq] at hp
  rw [len]
  omega

end MRCN.Machines.Wire.Gadget
