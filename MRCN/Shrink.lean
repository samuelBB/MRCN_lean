import MRCN.Tilt
set_option autoImplicit false
noncomputable section
namespace MRCN.Tilt
open Gate Cells Strip
def code : Option Bool → ℝ
  | none => 0
  | some k => 2*pm k

def Check (i : Option Bool) (k : Bool) (v : ℝ) :=
  if i = some k then 0 < v else v < 0

theorem sample_sign {p d : Pt} {X Y : Form} (s : ℝ) (i : Option Bool) (k : Bool)
    (hx : X.val p = 0) (hy : Y.val p = 0) (hd : lin Y d = code i) :
    Large fun t => Check i k ((wall Y X s t k).val (step p d t)) := by
  have e (t : ℝ) (ht : 0 < t) :
      t*(wall Y X s t k).val (step p d t) = t*(pm k * code i - 1) + s*lin X d := by
    rw [value,mul_assoc (pm k),eval p d Y ht,hy,hd]
    have g := eval p d X ht
    rw [hx] at g
    unfold bias
    linear_combination s*g
  refine ⟨|s*lin X d|,fun t ht => ?_⟩
  have u := (abs_nonneg _).trans_lt ht
  have g := e t u
  have a := abs_lt.mp ht
  unfold Check
  split
  · apply pos_of_mul_pos_right _ u.le
    subst i
    cases k <;> norm_num [code,pm] at g <;> linarith
  · apply neg_of_mul_neg_right _ u.le
    rcases i with _|(_|_) <;> cases k <;> first | contradiction | (norm_num [code,pm] at g; linarith)

def Guards (F : Finset Form) (p : Pt) (B : Block) :=
  OpenCell B p ∧ ∀ f ∈ F, ∀ i j, Preserves p (B.q i j) f

def Exact (B : Block) (a b c d : Pt) := Pair a b B.f B.u ∧ Pair c d B.u B.f

theorem shrink {p : Pt} {X Y : Form} (F : Finset Form) (s r : ℝ)
    (hx : X.val p = 0) (hy : Y.val p = 0)
    (basis : ∀ i j, ∃ d, lin Y d = code i ∧ lin X d = code j)
    {P : (Bool → Form) → (Bool → Form) → Prop}
    (extra : Large fun t => P (wall Y X s t) (wall X Y r t)) :
    ∃ B : Block, Guards F p B ∧ P B.f B.u := by
  choose d first second using basis
  have firstSigns := allLarge fun i => allLarge fun j => allLarge fun k =>
    sample_sign s i k hx hy (first i j)
  have secondSigns := allLarge fun i => allLarge fun j => allLarge fun k =>
    sample_sign r j k hy hx (second i j)
  have guards := allLarge fun f : F => allLarge fun i => allLarge fun j =>
    preserve p (d i j) f.val
  obtain ⟨t,_,⟨⟨a,b⟩,c⟩,e⟩ := pick (both (both (both firstSigns secondSigns) guards) extra)
  refine ⟨⟨wall Y X s t,wall X Y r t,fun i j => step p (d i j) t,a,b⟩,
    ⟨?_,fun f hf => c ⟨f,hf⟩⟩,e⟩
  constructor <;> intro k <;> simp [value,hx,hy,bias]

theorem free (p : Pt) (F : Finset Form) : ∃ B, Guards F p B := by
  let X : Form := ⟨1,0,-p.1⟩
  let Y : Form := ⟨0,1,-p.2⟩
  obtain ⟨B,g,_⟩ := shrink (X:=X) (Y:=Y) (p:=p) (P:=fun _ _ => True) F 0 0
    (by simp [X,Form.val]) (by simp [Y,Form.val])
    (fun i j => ⟨(code j,code i),by simp [X,Y,lin]⟩) ⟨0,fun _ _ => trivial⟩
  exact ⟨B,g⟩

theorem distinct {a b p : Pt} {f : Form} (h : a ≠ b) (l : det a b p = 0)
    (e : f.val p = 0) (n : f.val a ≠ 0) : f.val a ≠ f.val b := by
  obtain ⟨t,rfl⟩ := along h l
  rw [affine] at e
  intro g;rw [← g] at e
  exact n (by linarith)

def disp (p a c : Pt) (x y : ℝ) : Pt :=
  (x*(a.1-p.1)+y*(c.1-p.1), x*(a.2-p.2)+y*(c.2-p.2))
theorem displacement (p a c : Pt) (x y : ℝ) (f : Form) :
    lin f (disp p a c x y) = x*(f.val a-f.val p)+y*(f.val c-f.val p) := by
  simp [lin,disp,Form.val]; ring

theorem gate {p a b c d : Pt} (g : Crossing a b c d p) (F : Finset Form) :
    ∃ B, Guards F p B ∧ Exact B a b c d := by
  let X := join c d
  let Y := join a b
  have xp : X.val p = 0 := g.right
  have yp : Y.val p = 0 := g.left
  have xa : X.val a ≠ 0 := g.cda
  have yc : Y.val c ≠ 0 := g.abc
  have ex := opposite xa (show X.val b ≠ 0 from g.cdb) (distinct g.ab g.left xp xa)
  have ey := opposite yc (show Y.val d ≠ 0 from g.abd) (distinct g.cd g.right yp yc)
  have ya : Y.val a = 0 := det_self a b
  have yb : Y.val b = 0 := det_self' a b
  have xc : X.val c = 0 := det_self c d
  have xd : X.val d = 0 := det_self' c d
  apply shrink (P:=fun f u => Pair a b f u ∧ Pair c d u f) F
    (slope (X.val a) (X.val b)) (slope (Y.val c) (Y.val d)) xp yp
  · intro i j
    refine ⟨disp p a c (code j/X.val a) (code i/Y.val c),?_⟩
    simp [displacement,xp,yp,ya,xc,xa,yc]
  · exact both (pairing _ _ ya yb ex) (pairing _ _ xc xd ey)
end MRCN.Tilt
