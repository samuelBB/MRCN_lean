import MRCN.PlanarNumbers

/-! # The charged planar reduction

The program validates a feedback arc set instance, computes all parameters
and writes the planar graph with its threshold. `planarMap` packages it as a
polynomially bounded reduction to the crossing threshold in each model. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.PlanarOut
open Finset Costed Charge Charge.Bound DenseOut Incidence.Wiring StarOut Split Split.InputParser Split.ScorerRuntime
open Planar.Red (Ln na nb len th)

attribute [local irreducible] fL fS fK fA fB fT fC fCut fV

/-! ## The edge list -/

section
variable {α : Type} {P : α → Prop} {sz : α → ℕ} {f g s t r u v : α → ℕ}

def nameDC (l : Calc P sz f) (r : Calc P sz g) (m : Calc P sz s) : Calc P sz fun a => nameD (f a) (g a) (s a) :=
  (Calc.num 2).add ((l.add (.num 1)).add ((r.add (.num 1)).add m))

def nameBC (l : Calc P sz f) (q : Calc P sz s) : Calc P sz fun a => nameB (f a) (s a) :=
  (Calc.num 2).add ((l.add (.num 1)).add q)

def skipC (x : Calc P sz f) (y : Calc P sz g) (z : Calc P sz s) : Calc P sz fun a => skip (f a) (g a) (s a) :=
  z.less x z ((z.add (.num 1)).less y (z.add (.num 1)) (z.add (.num 2)))

def restC (x : Calc P sz f) (y : Calc P sz g) (z : Calc P sz s) : Calc P sz fun a => rest (f a) (g a) (s a) :=
  x.less y (skipC x y z) (skipC y x z)

def letterC (n : Calc P sz r) (x : Calc P sz u) (y : Calc P sz v) (i : Calc P sz t) :
    Calc P sz fun a => letterAt (r a) (u a) (v a) (t a) :=
  i.less n (i.less (.num 1) x (i.less (.num 2) y (restC x y (i.sub (.num 2)))))
    (i.less (n.add (n.sub (.num 2))) (restC x y ((n.sub (.num 3)).sub (i.sub n)))
      (i.less (n.add (n.sub (.num 1))) x y))
end

def pairE {α : Type} {P : α → Prop} {sz : α → ℕ} {f g : α → ℕ} (x : Calc P sz f) (y : Calc P sz g) :
    Emit P sz fun a => [f a, g a] := (Emit.one x).append (.one y)

def firstCenter : Emit Good bitSize fun a => (List.range (fA a)).flatMap fun m => [nameD (fL a) a.1 m, 1] :=
  Emit.each cA (b := fun p => [nameD (fL p.1) p.1.1 p.2, 1]) (pairE (nameDC cL.up nVerts.up cA.idx) (.num 1))

abbrev InA := Calc.Under Good fA
abbrev InB := Calc.Under Good fB
abbrev Size1 := Calc.Size bitSize
abbrev Size2 := Calc.Size Size1

def startA : Calc (Calc.Under InA fun p => fL p.1) Size2 fun q => fT (q.1.1, q.2) :=
  Calc.pull (Q := Calc.Under InA fun p => fL p.1) (sy := Size2) cT (fun q => (q.1.1, q.2))
    (fun _ h => ⟨h.1.1, h.2⟩) fun _ => rfl

def nextA : Calc (Calc.Under InA fun p => fL p.1) Size2 fun q => q.1.2+1 := cA.idx.up.add (.num 1)

def testA : Calc (Calc.Under InA fun p => fL p.1) Size2 fun q => if fT (q.1.1, q.2) < q.1.2+1 then 1 else 0 :=
  startA.less nextA (.num 1) (.num 0)

/-- The bundle index, by comparing the path with every bundle start. -/
def bundleAC : Calc InA Size1 fun p => ∑ j ∈ range (fL p.1), if fT (p.1, j) < p.2+1 then 1 else 0 :=
  Calc.sum cL.up testA

def startB : Calc (Calc.Under InB fun p => p.1.1) Size2 fun q => fK q.1.1 * (q.2+1) :=
  cK.up.up.mul ((Calc.idx nVerts.up).add (.num 1))

def nextB : Calc (Calc.Under InB fun p => p.1.1) Size2 fun q => q.1.2+1 := cB.idx.up.add (.num 1)

def testB : Calc (Calc.Under InB fun p => p.1.1) Size2 fun q => if fK q.1.1 * (q.2+1) < q.1.2+1 then 1 else 0 :=
  startB.less nextB (.num 1) (.num 0)

def bundleBC : Calc InB Size1 fun p => bundleB p.1.1 (fK p.1) p.2 := Calc.sum nVerts.up testB

def firstEnds : Emit Good bitSize fun a => (List.range (fA a)).flatMap fun m =>
    [nameD (fL a) a.1 m, 2 + ∑ j ∈ range (fL a), if fT (a, j) < m+1 then 1 else 0] :=
  Emit.each cA (b := fun p => [nameD (fL p.1) p.1.1 p.2, 2 + ∑ j ∈ range (fL p.1), if fT (p.1, j) < p.2+1 then 1 else 0])
    (pairE (nameDC cL.up nVerts.up cA.idx) ((Calc.num 2).add bundleAC))

def secondCenter : Emit Good bitSize fun a => (List.range (fB a)).flatMap fun m => [nameD (fL a) a.1 (fA a + m), 0] :=
  Emit.each cB (b := fun p => [nameD (fL p.1) p.1.1 (fA p.1 + p.2), 0])
    (pairE (nameDC cL.up nVerts.up (cA.up.add cB.idx)) (.num 0))

def secondEnds : Emit Good bitSize fun a => (List.range (fB a)).flatMap fun m =>
    [nameD (fL a) a.1 (fA a + m), nameB (fL a) (bundleB a.1 (fK a) m)] :=
  Emit.each cB (b := fun p => [nameD (fL p.1) p.1.1 (fA p.1 + p.2), nameB (fL p.1) (bundleB p.1.1 (fK p.1) p.2)])
    (pairE (nameDC cL.up nVerts.up (cA.up.add cB.idx)) (nameBC cL.up bundleBC))

def wordPair (a : Data) (c t : ℕ) : List ℕ :=
  [2 + (c * (2 * a.1) + t + 1),
    nameB (fL a) (letterAt a.1 (a.2.2.getD c (0, 0)).1 (a.2.2.getD c (0, 0)).2 t)]

def twoR : Calc InArcs (Calc.Size bitSize) fun p => 2 * p.1.1 := (Calc.num 2).mul nVerts.up

def wordEdges : Emit Good bitSize fun a =>
    (List.range a.2.2.length).flatMap fun c => (List.range (2 * a.1)).flatMap fun t => wordPair a c t :=
  Emit.each nArcs (b := fun p => (List.range (2 * p.1.1)).flatMap fun t => wordPair p.1 p.2 t)
    (Emit.each twoR (b := fun q => wordPair q.1.1 q.1.2 q.2)
      (pairE ((Calc.num 2).add (((nArcs.idx.up.mul twoR.up).add twoR.idx).add (.num 1)))
        (nameBC cL.up.up (letterC nVerts.up.up tailAt.up headAt.up twoR.idx))))

/-- All output fields in order. -/
def cE := (Emit.one cV).append ((Emit.one cCut).append (firstCenter.append (firstEnds.append
  (secondCenter.append (secondEnds.append wordEdges)))))

theorem flat_map (l : List ℕ) (f g : ℕ → ℕ) : flat (l.map fun x => (f x, g x)) = l.flatMap fun x => [f x, g x] := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, flat_cons, ih]; rfl

theorem flat_flatMap (l : List ℕ) (F : ℕ → List (ℕ × ℕ)) : flat (l.flatMap F) = l.flatMap fun x => flat (F x) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, flat_append, ih, List.flatMap_cons]

theorem letters_flat {r : ℕ} (arcs : List (Fin r × Fin r)) :
    letters arcs = (arcs.map fun e => (e.1.val, e.2.val)).flatMap fun e =>
      if h : e.1 < r ∧ e.2 < r then (McGarvey.block1 r ⟨e.1, h.1⟩ ⟨e.2, h.2⟩ ++ McGarvey.block2 r ⟨e.1, h.1⟩ ⟨e.2, h.2⟩).map Fin.val
      else [] := by
  unfold letters McGarvey.word
  induction arcs with
  | nil => rfl
  | cons e arcs ih => simp [ih]

theorem arcs_vals {r : ℕ} {es : List (ℕ × ℕ)} (h : Digraph r es) :
    (arcsOf r es h).map (fun e => (e.1.val, e.2.val)) = es := by
  simp [arcsOf, List.map_pmap]

theorem word_edges {a : Data} (h : Good a) :
    flat ((List.range (len (arcsOf a.1 a.2.2 h))).map fun i =>
      (2 + (i+1), nameB (fL a) ((letters (arcsOf a.1 a.2.2 h)).getD i 0))) =
    (List.range a.2.2.length).flatMap fun c => (List.range (2 * a.1)).flatMap fun t => wordPair a c t := by
  let B : ℕ × ℕ → List ℕ := fun e => (List.range (2 * a.1)).map (letterAt a.1 e.1 e.2)
  have w : letters (arcsOf a.1 a.2.2 h) = a.2.2.flatMap B := by
    rw [letters_flat, arcs_vals]
    refine List.flatMap_congr fun e he => ?_
    obtain ⟨lt, ne⟩ := h.1 e he
    rw [dif_pos lt]
    exact block_letters (u := ⟨e.1, lt.1⟩) (v := ⟨e.2, lt.2⟩) fun q => ne (congrArg Fin.val q)
  have n : len (arcsOf a.1 a.2.2 h) = a.2.2.length * (2 * a.1) := by
    rw [Planar.Red.len_eq _ (arcs_loop h), Ln, arcs_length]; ring
  have b := block_index B (2 * a.1) (fun i x => (2 + (i+1), nameB (fL a) x)) (0, 0) a.2.2 (fun e _ => by simp [B]) 0
  simp only [Nat.zero_add] at b
  rw [w, n, b, flat_flatMap]
  refine List.flatMap_congr fun c _ => ?_
  rw [flat_map]
  refine List.flatMap_congr fun t ht => ?_
  have := List.mem_range.mp ht
  simp [wordPair, B, List.getD_eq_getElem?_getD, this, Nat.add_assoc]

abbrev fields (a : Data) : List ℕ :=
  [fV a] ++ ([fCut a] ++ (((List.range (fA a)).flatMap fun m => [nameD (fL a) a.1 m, 1]) ++
    (((List.range (fA a)).flatMap fun m => [nameD (fL a) a.1 m, 2 + ∑ j ∈ range (fL a), if fT (a, j) < m+1 then 1 else 0]) ++
    (((List.range (fB a)).flatMap fun m => [nameD (fL a) a.1 (fA a + m), 0]) ++
    (((List.range (fB a)).flatMap fun m => [nameD (fL a) a.1 (fA a + m), nameB (fL a) (bundleB a.1 (fK a) m)]) ++
    ((List.range a.2.2.length).flatMap fun c => (List.range (2 * a.1)).flatMap fun t => wordPair a c t))))))

def cFields : Emit Good bitSize fields := cE

theorem fields_value {a : Data} (h : Good a) : encodeFields (fields a) = planarBits a.1 a.2.1 a.2.2 h := by
  have l := listing_output (K := Planar.Bundle.multiplier (arcsOf a.1 a.2.2 h)) (Nat.succ_pos _)
    (arcsOf a.1 a.2.2 h) (arcs_loop h)
  change _ = encodeFields (_ :: _ :: flat (listing (Planar.Numbered.output _ _ (arcs_loop h))))
  rw [l]
  unfold edgeList
  dsimp only
  simp only [flat_append, flat_map, bundleA]
  simp only [← T_eq h, ← A_eq h, ← B_eq h]
  simp only [← K_eq h, ← L_eq h]
  have w := word_edges h
  rw [flat_map] at w
  rw [w]
  simp only [fields, List.singleton_append]
  rw [V_eq h, cut_eq h]
  rfl

/-! ## Validation -/

def testsP (x : List Bool) (N c : Field) (rest : List Field) : Option Data × ℕ :=
  let w := emitOrder (N :: c :: rest)
  let v := eqFields w.1 x
  let k := every canon (N :: c :: rest)
  let p := pairUp rest
  match p.1 with
  | none => (none, w.2 + v.2 + k.2 + p.2)
  | some es =>
    let a := every (sound N) es
    let n := Header.countUp (es.length + 1)
    let b := Header.leq true N n.1
    (if v.1 && k.1 && a.1 && b.1 then some (payloadNat N, payloadNat c, es.map unspell) else none,
      w.2 + v.2 + k.2 + p.2 + a.2 + (n.2 + b.2))

def checkedP (x : List Bool) : Option Data × ℕ :=
  let r := records readField x x
  match r.1 with
  | some (N :: c :: rest, []) => let t := testsP x N c rest; (t.1, r.2 + t.2)
  | _ => (none, r.2)

theorem good_tests (N : ℕ) (es : List (ℕ × ℕ)) :
    ((every (sound N.bits) (es.map spell)).1 = true ∧
      (Header.leq true N.bits (Header.countUp ((es.map spell).length + 1)).1).1 = true) ↔ Digraph N es := by
  simp only [every_spec, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, sound_bits,
    Header.leq_iff, Header.countUp_bits, payloadNat_bits, List.length_map]
  rfl

theorem testsP_some {x : List Bool} {N c : Field} {rest : List Field} {o : Data}
    (h : (testsP x N c rest).1 = some o) : graphBits o.1 o.2.1 o.2.2 = x ∧ Good o := by
  unfold testsP at h
  cases hp : (pairUp rest).1 with
  | none => simp [hp] at h
  | some es =>
    simp only [hp] at h
    split at h
    · rename_i ok
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true] at ok
      obtain ⟨⟨⟨v, k⟩, a⟩, b⟩ := ok
      rw [eqFields_spec] at v
      simp only [every_spec, canon_spec] at k
      obtain ⟨rfl, -⟩ := pairUp_some rest es hp
      have n : N = (payloadNat N).bits := (k N (by simp)).symm
      have c' : c = (payloadNat c).bits := (k c (by simp)).symm
      have s : es = (es.map unspell).map spell := by
        rw [List.map_map]
        refine (List.map_id es).symm.trans (List.map_congr_left fun e he => ?_)
        have m := mem_flatten he
        exact Prod.ext (k e.1 (by simp [m.1])).symm (k e.2 (by simp [m.2])).symm
      constructor
      · dsimp only
        rw [← v, graphBits, encodeFields_eq, ← emitOrder_value, ← emitOrder_fields, List.map_cons, List.map_cons,
          ← flatten_spell, ← s, ← n, ← c']
      · refine (good_tests _ _).mp ?_
        dsimp only
        rw [← s, ← n]
        exact ⟨a, b⟩
    · contradiction

theorem checkedP_spec (x : List Bool) : (checkedP x).1 = decode x := by
  cases hd : decode x with
  | some p =>
    obtain ⟨N, c, es⟩ := p
    obtain ⟨rfl, h⟩ := (decode_iff x N c es).mp hd
    have v := (vertices_value (N :: c :: flat es) [] _ (Split.Encoded.Input.vertexFields_length _)).1
    rw [List.append_nil, ← encodeFields_eq] at v
    change (records readField (graphBits N c es) (graphBits N c es)).1 = _ at v
    simp only [checkedP, v, List.map_cons]
    have p : (pairUp ((flat es).map Nat.bits)).1 = some (es.map spell) := by
      rw [← flatten_spell]; exact pairUp_flatten _
    have w : (emitOrder (N.bits :: c.bits :: (flat es).map Nat.bits)).1 = graphBits N c es := by
      rw [graphBits, encodeFields_eq, ← emitOrder_value, ← emitOrder_fields, List.map_cons, List.map_cons]
    have k : (every canon (N.bits :: c.bits :: (flat es).map Nat.bits)).1 = true := by
      rw [every_spec, ← List.map_cons, ← List.map_cons]
      intro f hf
      obtain ⟨n, -, rfl⟩ := List.mem_map.mp hf
      rw [canon_spec, payloadNat_bits]
    have t := (good_tests N es).mpr h
    have v := (eqFields_spec (graphBits N c es) (graphBits N c es)).mpr rfl
    have u : (es.map spell).map unspell = es := by
      rw [List.map_map]
      refine (List.map_congr_left fun e _ => ?_).trans (List.map_id es)
      simp [unspell, spell, payloadNat_bits]
    simp only [testsP, p, w, k, t.1, t.2, v, payloadNat_bits, u]
    rfl
  | none =>
    by_contra ne
    obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.mp ne
    have : graphBits o.1 o.2.1 o.2.2 = x ∧ Good o := by
      unfold checkedP at ho
      dsimp only at ho
      split at ho
      · exact testsP_some ho
      · contradiction
    rw [(decode_iff x o.1 o.2.1 o.2.2).mpr this] at hd
    contradiction

theorem checkedP_cost (x : List Bool) :
    let V := 6*x.length+1
    (checkedP x).2 ≤ V + (testBound V + (4*V+6)) := by
  intro V
  have r := reader_charge x x
  unfold checkedP
  dsimp only
  split
  · rename_i N c rest h
    have f := reader_cells x x _ _ h
    have hV : fieldCells (N :: c :: rest) ≤ V := by simp only [List.length_nil] at f; omega
    refine Nat.add_le_add r ?_
    obtain ⟨t, -⟩ := tests_cost x N c rest hV
    have hN := (cells_mem (f := N) (fs := N :: c :: rest) (by simp)).trans hV
    have hl : (N :: c :: rest).length ≤ V := (Nat.le_add_right _ _).trans hV
    simp only [List.length_cons] at hl
    unfold tests at t
    unfold testsP
    cases hp : (pairUp rest).1 with
    | none =>
      simp only [hp] at t ⊢
      omega
    | some es =>
      simp only [hp] at t ⊢
      have l := (pairUp_some rest es hp).2
      have n := Header.countUp_charge (es.length+1)
      have b := Header.leq_charge true N (Header.countUp (es.length+1)).1
      rw [Header.countUp_bits] at b
      have m := Header.bits_length_le (es.length+1)
      rw [Header.countUp_bits]
      omega
  · exact r.trans (Nat.le_add_right _ _)

/-! ## The packaged reduction -/

def program : Charge.Map := fun x =>
  let d := checkedP x
  match d.1 with
  | none => (noBits, d.2 + noBits.length)
  | some a => ((emitOrder (fields a)).1, d.2 + cFields.total a)

theorem program_value (x : List Bool) : (program x).1 = translate x := by
  have h := checkedP_spec x
  cases hd : decode x with
  | none => rw [hd] at h; simp only [program, h, translate, hd]
  | some a =>
    rw [hd] at h
    obtain ⟨rfl, g⟩ := (decode_iff x a.1 a.2.1 a.2.2).mp hd
    simp only [program, h]
    rw [translate_value g, emitOrder_value, ← encodeFields_eq, fields_value g]

def sizePoly : Bound := cFields.size + 7
def costPoly : Bound := (cellPoly + (testPoly + (4*cellPoly+6))) + (cFields.time + 3*cFields.size) + 7

theorem program_size (x : List Bool) : (program x).1.length ≤ sizePoly.eval x.length := by
  have h := checkedP_spec x
  cases hd : decode x with
  | none =>
    rw [hd] at h
    simp only [program, h, no_length]
    exact Nat.le_add_left 7 _
  | some a =>
    rw [hd] at h
    obtain ⟨e, g⟩ := (decode_iff x a.1 a.2.1 a.2.2).mp hd
    simp only [program, h]
    have s := cFields.size_le a g
    rw [emitOrder_value, ← encodeFields_eq]
    rw [show bitSize a = x.length from congrArg List.length e] at s
    exact s.trans (Nat.le_add_right _ 7)

theorem program_cost (x : List Bool) : (program x).2 ≤ costPoly.eval x.length := by
  have h := checkedP_spec x
  have c := checkedP_cost x
  change _ ≤ (cellPoly + (testPoly + (4*cellPoly+6))).eval x.length at c
  cases hd : decode x with
  | none =>
    rw [hd] at h
    simp only [program, h, no_length]
    exact Nat.add_le_add_right (c.trans (Nat.le_add_right _ _)) 7
  | some a =>
    rw [hd] at h
    obtain ⟨e, g⟩ := (decode_iff x a.1 a.2.1 a.2.2).mp hd
    simp only [program, h]
    have s := cFields.total_le a g
    rw [show bitSize a = x.length from congrArg List.length e] at s
    exact (Nat.add_le_add c s).trans (Nat.le_add_right _ 7)

/-- Feedback arc set reduces to the crossing threshold on the planar graphs of
Theorem 3.9, by one charged map for the convex, straight and pseudolinear
models. -/
def planarMap (κ : Kind) : Reduction fasLanguage (crossLanguage κ) program where
  size := sizePoly
  cost := costPoly
  correct x := by rw [program_value]; exact translate_correct κ x
  length_le := program_size
  cost_le := program_cost

/-- Output length and declared cost are polynomial in the input length. -/
theorem planar_polynomial : ∃ c d : ℕ, ∀ x : List Bool,
    (program x).1.length ≤ c * (x.length+1)^d ∧ (program x).2 ≤ c * (x.length+1)^d := by
  refine ⟨sizePoly.coeff + costPoly.coeff, sizePoly.degree + costPoly.degree, fun x => ⟨?_, ?_⟩⟩
  · exact ((program_size x).trans (sizePoly.le _)).trans (Nat.mul_le_mul (Nat.le_add_right _ _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right _ _)))
  · exact ((program_cost x).trans (costPoly.le _)).trans (Nat.mul_le_mul (Nat.le_add_left _ _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left _ _)))

end MRCN.PlanarOut
