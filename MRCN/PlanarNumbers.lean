import MRCN.CostedCalc
import MRCN.PlanarLetters

/-! # The numbers of the planar reduction as counted programs

Every parameter of the output, including multiplier and cutoff, is a `Calc`
over valid inputs. The threshold k is subtracted once and never sizes a loop. -/
set_option autoImplicit false
noncomputable section
namespace MRCN.PlanarOut
open Finset Costed Charge Charge.Bound DenseOut Incidence.Wiring

/-- A decoded instance: vertex count, threshold and arcs. -/
abbrev Data := ℕ × ℕ × List (ℕ × ℕ)
abbrev Good (a : Data) : Prop := Digraph a.1 a.2.2
abbrev bitSize (a : Data) : ℕ := (graphBits a.1 a.2.1 a.2.2).length

theorem count_small (a : Data) : a.2.2.length ≤ bitSize a := by
  have h := Split.Encoded.Input.vertexFields_length (a.1 :: a.2.1 :: flat a.2.2)
  rw [← encodeFields_eq] at h
  simp only [List.length_cons, flat_length] at h
  exact le_trans (by omega) h

theorem threshold_small (a : Data) : a.2.1.bits.length ≤ bitSize a := by
  have h (xs : List ℕ) (x : ℕ) (m : x ∈ xs) : x.bits.length ≤ (encodeFields xs).length := by
    rw [encodeFields_eq]
    induction xs with
    | nil => simp at m
    | cons y xs ih =>
      simp only [Split.Encoded.Input.vertexFields, Split.Encoded.Input.natField, List.length_cons,
        List.length_append, List.length_replicate]
      rcases List.mem_cons.mp m with rfl | m
      · omega
      · have := ih m; omega
  exact h _ _ (by simp)

/-! ## Reading the input -/

/-- The number of arcs, by counting the list. -/
def nArcs : Calc Good bitSize fun a => a.2.2.length where
  cost a := (Header.countUp a.2.2.length).2 + 1
  val := input
  time := 2*input + 1
  val_le a _ := count_small a
  time_le a _ := Nat.add_le_add_right ((Header.countUp_charge _).trans (Nat.mul_le_mul_left 2 (count_small a))) 1

def nVerts : Calc Good bitSize fun a => a.1 where
  cost a := a.1.bits.length + 1
  val := input + 1
  time := Costed.width (input + 1) + 1
  val_le a h := h.2.trans (Nat.add_le_add_right (count_small a) 1)
  time_le a h := Nat.add_le_add_right (width_le (input+1) (h.2.trans (Nat.add_le_add_right (count_small a) 1))) 1

abbrev InArcs := Calc.Under Good fun a : Data => a.2.2.length

/-- Read one end of arc c by walking the list with a running index. -/
def readEnd (e : ℕ × ℕ → ℕ) (he : ∀ (a : Data) (c : ℕ), Good a → c < a.2.2.length → e (a.2.2.getD c (0, 0)) < a.1) :
    Calc InArcs (Calc.Size bitSize) fun p => e (p.1.2.2.getD p.2 (0, 0)) where
  cost p := ∑ i ∈ range p.2, Calc.step i p.2 + (e (p.1.2.2.getD p.2 (0, 0))).bits.length + 1
  val := input + 1
  time := input * (2 * Costed.width input + 3) + Costed.width (input + 1) + 1
  val_le p h := (he p.1 p.2 h.1 h.2).le.trans (h.1.2.trans (Nat.add_le_add_right (count_small p.1) 1))
  time_le p h := by
    have small := h.2.le.trans (count_small p.1)
    refine Nat.add_le_add_right (Nat.add_le_add ?_ ?_) 1
    · exact Calc.range_le small fun i hi => Calc.step_le hi.le (width_le input small)
    · exact width_le (input+1) ((he p.1 p.2 h.1 h.2).le.trans
        (h.1.2.trans (Nat.add_le_add_right (count_small p.1) 1)))

theorem getD_mem {es : List (ℕ × ℕ)} {c : ℕ} (h : c < es.length) : es.getD c (0, 0) ∈ es := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact List.getElem_mem h

def tailAt := readEnd Prod.fst fun _ _ h hc => (h.1 _ (getD_mem hc)).1.1
def headAt := readEnd Prod.snd fun _ _ h hc => (h.1 _ (getD_mem hc)).1.2

/-! ## Parameters -/

section
variable {α : Type} {P : α → Prop} {sz : α → ℕ} {f g : α → ℕ}
/-- Pairs of an n-element set. -/
def pairsC (x : Calc P sz f) : Calc P sz fun a => Planar.Numbered.pairsOf (f a) := (x.mul (x.sub (.num 1))).half
end

def fL (a : Data) : ℕ := 2 * a.2.2.length * a.1
def cL : Calc Good bitSize fL := ((Calc.num 2).mul nArcs).mul nVerts

def fS (a : Data) : ℕ := ∑ j ∈ range (fL a), (fL a - j)
def cS : Calc Good bitSize fS := Calc.sum cL (b := fun p => fL p.1 - p.2) (cL.up.sub cL.idx)

def fK (a : Data) : ℕ :=
  2 * fL a * (fS a + 1 + fS a + (a.1 + (a.1+1))) + Planar.Numbered.pairsOf (fL a) + 1
def cK : Calc Good bitSize fK :=
  ((((Calc.num 2).mul cL).mul (((cS.add (.num 1)).add cS).add (nVerts.add (nVerts.add (.num 1))))).add (pairsC cL)).add (.num 1)

def fA (a : Data) : ℕ := fK a * (fS a + 1) + fK a * fS a
def cA : Calc Good bitSize fA := (cK.mul (cS.add (.num 1))).add (cK.mul cS)

def fB (a : Data) : ℕ := fK a * a.1 + fK a * (a.1+1)
def cB : Calc Good bitSize fB := (cK.mul nVerts).add (cK.mul (nVerts.add (.num 1)))

/-- The first path of a bundle in the first fan. -/
def fT (p : Data × ℕ) : ℕ := fK p.1 * (fS p.1 + 1) + fK p.1 * ∑ l ∈ range p.2, (fL p.1 - l)
def cT : Calc (Calc.Under Good fL) (Calc.Size bitSize) fT :=
  (cK.up.mul (cS.up.add (.num 1))).add
    (cK.up.mul (Calc.sum cL.idx (b := fun p => fL p.1.1 - p.2) (cL.up.up.sub (Calc.idx cL.idx))))

/-- The crossing constant, before subtracting the threshold. -/
def fC (a : Data) : ℕ :=
  let K := fK a
  let A := fA a
  let B := fB a
  let L := fL a
  let h := a.2.2.length
  let r := a.1
  let S := fS a
  let full :=
    2 * (Planar.Numbered.pairsOf A + K * (S + 1) * (K * S)) + A*A +
    2 * (Planar.Numbered.pairsOf B + K * (r + 1) * (K * r)) + B*B +
    8 * (A*B) + 2 * (L*A) + 2 * (L*B) +
    2 * ∑ i ∈ range L, fT (a, i) + 4 * h * (r*B) +
    2 * (Planar.Numbered.pairsOf (2*h) * Planar.Numbered.pairsOf r + h * Planar.Numbered.pairsOf r)
  full - (K * (S + 1) * (K * (S + 1)) + ∑ i ∈ range L, K * (L-i) * (K * (L-i))) -
    (r * (K*K) + K * (r + 1) * (K * (r + 1))) - 4 * h * ∑ p ∈ range r, K * (p + 1)

def cC : Calc Good bitSize fC :=
  let K := cK
  let A := cA
  let B := cB
  let L := cL
  let h := nArcs
  let r := nVerts
  let S := cS
  let two : Calc Good bitSize fun _ => 2 := .num 2
  let S1 := S.add (.num 1)
  let r1 := r.add (.num 1)
  let side : Calc (Calc.Under Good fL) (Calc.Size bitSize) fun p => fK p.1 * (fL p.1 - p.2) := cK.up.mul (cL.up.sub cL.idx)
  let a1 := (two.mul ((pairsC A).add ((K.mul S1).mul (K.mul S)))).add (A.mul A)
  let a2 := (a1.add (two.mul ((pairsC B).add ((K.mul r1).mul (K.mul r))))).add (B.mul B)
  let a3 := ((a2.add ((Calc.num 8).mul (A.mul B))).add (two.mul (L.mul A))).add (two.mul (L.mul B))
  let a4 := (a3.add (two.mul (Calc.sum L cT))).add (((Calc.num 4).mul h).mul (r.mul B))
  let full := a4.add (two.mul (((pairsC (two.mul h)).mul (pairsC r)).add (h.mul (pairsC r))))
  ((full.sub (((K.mul S1).mul (K.mul S1)).add
      (Calc.sum L (b := fun p => fK p.1 * (fL p.1 - p.2) * (fK p.1 * (fL p.1 - p.2))) (side.mul side)))).sub
    ((r.mul (K.mul K)).add ((K.mul r1).mul (K.mul r1)))).sub
    (((Calc.num 4).mul h).mul (Calc.sum r (b := fun p => fK p.1 * (p.2+1)) (cK.up.mul (nVerts.idx.add (.num 1)))))

theorem four_bits (k : ℕ) : (4*k).bits.length ≤ k.bits.length + 3 := by
  have a := StarOut.bits_mul 4 k
  have b := Arrangement.Serial.bits_length_le 3 4 (by decide)
  omega

/-- Subtract four times the threshold. Only its bits are used. -/
def lessK {f : Data → ℕ} (x : Calc Good bitSize f) : Calc Good bitSize fun a => f a - 4*a.2.1 where
  cost a := x.cost a + (a.2.1.bits.length + 3) + (FieldArith.sub (f a).bits (4*a.2.1).bits).2
  val := x.val
  time := x.time + (input + 3) + (3 * Costed.width x.val + (input + 3) + 4)
  val_le a h := (Nat.sub_le _ _).trans (x.val_le a h)
  time_le a h := by
    have t := threshold_small a
    refine Nat.add_le_add (Nat.add_le_add (x.time_le a h) (Nat.add_le_add_right t 3)) ?_
    exact (FieldArith.sub_cost _ _).trans (Nat.add_le_add_right (Nat.add_le_add
      (Nat.mul_le_mul_left 3 (x.wide a h)) ((four_bits _).trans (Nat.add_le_add_right t 3))) 4)

def fCut (a : Data) : ℕ := (fC a + 2 * a.2.2.length + 1 - 4*a.2.1) / 2
def cCut : Calc Good bitSize fCut := (lessK ((cC.add ((Calc.num 2).mul nArcs)).add (.num 1))).half

def fV (a : Data) : ℕ := 2 + (fL a + 1 + (a.1 + 1 + (fA a + fB a)))
def cV : Calc Good bitSize fV :=
  (Calc.num 2).add ((cL.add (.num 1)).add ((nVerts.add (.num 1)).add (cA.add cB)))

/-! ## Agreement with the reduction -/

section
variable {a : Data} (h : Good a)
open Planar Planar.Red Planar.Bundle Planar.Numbered

theorem L_eq : fL a = Ln (arcsOf a.1 a.2.2 h) := by rw [Ln, arcs_length]; rfl
theorem S_eq : fS a = S (arcsOf a.1 a.2.2 h) := by rw [fS, L_eq h]; rfl
theorem K_eq : fK a = multiplier (arcsOf a.1 a.2.2 h) := by
  rw [fK, S_eq h, L_eq h, pairsOf_eq]; rfl
theorem A_eq : fA a = na (multiplier (arcsOf a.1 a.2.2 h)) (arcsOf a.1 a.2.2 h) := by rw [fA, S_eq h, K_eq h]; rfl
theorem B_eq : fB a = nb a.1 (multiplier (arcsOf a.1 a.2.2 h)) := by rw [fB, K_eq h]; rfl
theorem T_eq (j : ℕ) : fT (a, j) = th (multiplier (arcsOf a.1 a.2.2 h)) (arcsOf a.1 a.2.2 h) j := by
  simp only [fT]
  rw [S_eq h, L_eq h, K_eq h]; rfl
theorem C_eq : fC a = bundleConstant (multiplier (arcsOf a.1 a.2.2 h)) (arcsOf a.1 a.2.2 h) := by
  have p := Fin.sum_univ_eq_sum_range (fun p => multiplier (arcsOf a.1 a.2.2 h) * (p + 1)) a.1
  simp only [fC, T_eq h]
  rw [A_eq h, B_eq h, S_eq h, L_eq h, K_eq h, ← p]
  simp only [bundleConstant, arcs_length]
theorem V_eq : fV a = vertices (multiplier (arcsOf a.1 a.2.2 h)) (arcsOf a.1 a.2.2 h) := by
  rw [fV, A_eq h, B_eq h, L_eq h]; rfl
theorem cut_eq : fCut a = (compile (arcsOf a.1 a.2.2 h) (arcs_loop h) a.2.1).2.2.2 := by
  rw [fCut, C_eq h, ← arcs_length h]; rfl
end

end MRCN.PlanarOut
