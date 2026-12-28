import MRCN.NetTape
import MRCN.CubicProgram

/-! # Input copies and output edges of the cubic reduction

The numerical programs in this file read an input (n, c, edges) from list 0.
The scale K may depend on the input. `startN` and `copyN` build the first
state of the connection rounds, and `finalN` lists the output graph. -/
set_option autoImplicit false
namespace MRCN.Num
open Finset (range sum_congr)
open Exp DenseOut
open Split.Chain.Lists (Net Fine core' start copied copied_length copy_value outFields bandHead bandRow fR fW fLow fCutoff fOut wrap)
open PlanarOut (Data)

/-- An input as a list of numbers. -/
def code (a : Data) : List ℕ := a.1 :: a.2.1 :: flat a.2.2

theorem code_injective : Function.Injective code := by
  rintro ⟨n, c, es⟩ ⟨n', c', es'⟩ h
  simp only [code, List.cons.injEq] at h
  rw [h.1, h.2.1, DenseOut.flat_injective h.2.2]

/-- The number of vertices, computed as a small number. -/
def vertN : Exp := .sum (len 0) (less (var 0) (get 0 (num 0)) (num 1) (num 0))
def cutN : Exp := get 0 (num 1)

section
variable {M : Store} {a : Data} (h : M 0 = code a) (s : List ℕ)
include h

theorem edge_val : nEdges.val M s = a.2.2.length := edges_val h

theorem vert_val (f : a.1 ≤ 2*a.2.2.length) : vertN.val M s = a.1 := by
  have l : (M 0).length = 2*a.2.2.length + 2 := by rw [h, code, List.length_cons, List.length_cons, DenseOut.flat_length]
  have g : (M 0).getD 0 0 = a.1 := by rw [h]; rfl
  simp only [vertN, val, l, g, List.getD_cons_zero]
  rw [← Finset.card_filter]
  have e : (range (2*a.2.2.length + 2)).filter (fun i => i < a.1) = range a.1 := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [e, Finset.card_range]

theorem cut_val : cutN.val M s = a.2.1 := by simp only [cutN, val, h]; rfl

theorem tail0_val (i : Exp) : (tailAt i).val M s = (a.2.2.getD (i.val M s) (0, 0)).1 := by
  rw [← (flat_at a.2.2 _).1]; simp only [tailAt, val, h, code, List.getD_cons_succ]
theorem head0_val (i : Exp) : (headAt i).val M s = (a.2.2.getD (i.val M s) (0, 0)).2 := by
  rw [← (flat_at a.2.2 _).2]; simp only [headAt, val, h, code, List.getD_cons_succ]
end

/-! ## The first state -/

section
variable (K : Exp)
def copiesN : Exp := .mul (num 40) K
/-- The vertex p of the state, which is the number of vertices of all copies. -/
def baseN : Exp := .mul (copiesN K) vertN
def copyN : Emit := .each (copiesN K) (.each nEdges (pairN (.add (.mul (var 1) vertN) (tailAt (var 0)))
  (.add (.mul (var 1) vertN) (headAt (var 0)))))
def blankN (n : Exp) : Emit := .each n (.one (num 0))
def startN : Emit := .app (bendN (num 0) (len 3)) (.app (pairN (len 3) (.add (len 3) (num 1)))
  (pairN (.add (len 3) (num 1)) (headE (num 0))))

variable {K} {M : Store} {a : Data} {k : ℕ} (h : M 0 = code a) (f : Fine a) (hK : Fixed K (code a) k)

theorem blank_out (n : Exp) : (blankN n).out M [] = List.replicate (n.val M []) 0 := by
  simp only [blankN, Emit.out, val]
  rw [← List.map_eq_flatMap, List.map_const']; simp

include h f hK
theorem base_val (s : List ℕ) : (baseN K).val M s = 40*k*a.1 := by
  simp only [baseN, copiesN, val, hK M s h, vert_val h s f.2.2.1]

theorem copy_out : (copyN K).out M [] = flat (copied (40*k) a.1 a.2.2) := by
  rw [copy_value]
  simp only [copyN, copiesN, pairN, Emit.out, val, hK M _ h, edge_val h, vert_val h _ f.2.2.1, tail0_val h, head0_val h,
    List.getD_cons_zero, List.getD_cons_succ]
  rfl
omit h f hK

theorem start_out {n : ℕ} {es : List (ℕ × ℕ)} (h1 : M 1 = flat es) (h3 : (M 3).length = n) :
    startN.out M [] = flat (start n es).es := by
  have b := bend_out h1 (f := num 0) (v := len 3) (fun _ => rfl) (fun _ => h3) []
  simp only [startN, Emit.out, b, pairN, val, h3, head_val h1, start]
  simp
end

/-! ## The output -/

section
variable (K : Exp) (d : ℕ)
def wideN : Exp := .mul (copiesN K) nEdges
def fanN : Exp := .mul (.mul (num 6) K) (wideN K)
def sizeN : Exp := .add (fanN K) (num 1)
def lowN : Exp := .sum nEdges (less (.mul K (.add (var 0) (num 1))) (.add (.sub (.mul K cutN) nEdges) (num 1)) (num 1) (num 0))
def chooseN (n : Exp) : Exp := half (.mul n (.sub n (num 1)))
def cutoffN : Exp :=
  let t := .sub (.mul (num 3) (sizeN K)) (num 1)
  let v := .add (.mul (copiesN K) (lowN K)) (.sub hereN (wideN K))
  .add (.add (.add (.add (.add (chooseN t) (.mul t v)) (chooseN hereN)) (.mul (num 2) (.add hereN t))) (num 1)) (num 1)
def boundN : Exp := less (.mul K cutN) nEdges (num 0) (cutoffN K)
def wrapN (s x : Exp) : Exp := less x s x (.sub x s)
def topN : Emit := .app (pairN (len 3) (.add (.add (len 3) (sizeN K)) (num 1))) (pairN (len 3) (.add (.add (len 3) (sizeN K)) (num 2)))
def fanRowN : Emit :=
  let t := .add (var 0) (num 1)
  let l := .add (len 3) t
  let r := .add (len 3) (sizeN K)
  .app (pairN l (.add r t)) (.app (pairN l (.add r (wrapN (sizeN K) (.add t (num 1))))) (pairN l (.add r (wrapN (sizeN K) (.add t (num 2))))))
def finalN : Emit := .app (.one (.add (len 3) (.mul (num 2) (sizeN K)))) (.app (.one (boundN K))
  (.app (.each (len 1) (.one (get 1 (var 0)))) (.app (topN K) (.app (.each (fanN K) (fanRowN K))
    (.app (pairN (baseN K) (len 3)) (.each (num d) (pairN (.sub (len 3) (num 1)) (.add (len 3) (sizeN K)))))))))

variable {K} {M : Store} {a : Data} {k : ℕ} (h : M 0 = code a) (f : Fine a) (hK : Fixed K (code a) k)
include h hK

theorem wide_val (s : List ℕ) : (wideN K).val M s = fW k a := by
  simp only [wideN, copiesN, val, hK M s h, edge_val h]; rfl
theorem fan_val (s : List ℕ) : (fanN K).val M s = fR k a := by
  simp only [fanN, val, hK M s h, wide_val h hK]; rfl
theorem size_val (s : List ℕ) : (sizeN K).val M s = fR k a + 1 := by simp only [sizeN, val, fan_val h hK]
theorem low_val (s : List ℕ) : (lowN K).val M s = fLow k a := by
  simp only [lowN, val, hK M _ h, edge_val h, cut_val h, List.getD_cons_zero]; rfl

theorem bound_val (h1 : M 1 = flat (core' k a).es) (s : List ℕ) : (boundN K).val M s = fOut k a := by
  simp only [boundN, cutoffN, chooseN, copiesN, val, hK M s h, edge_val h, cut_val h, size_val h hK, low_val h hK, wide_val h hK,
    here_val h1]
  rfl

include f
theorem final_out (h1 : M 1 = flat (core' k a).es) (h3 : (M 3).length = (core' k a).n)
    (hp : (core' k a).p = 40*k*a.1) (hq : (core' k a).q + 1 = (core' k a).n) : (finalN K d).out M [] = outFields k d a := by
  have q : (core' k a).n - 1 = (core' k a).q := by omega
  simp only [finalN, topN, fanRowN, wrapN, pairN, Emit.out, val, bound_val h hK h1, size_val h hK, fan_val h hK, base_val h f hK, h3, q,
    List.getD_cons_zero, ← hp, range_getD]
  rw [h1]
  rfl
end
end MRCN.Num
