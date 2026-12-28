import MRCN.Pull
import MRCN.Reuse
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace MRCN.Template
open Slots Bypass Cells Finset
open scoped Classical
abbrev Plan (h : ℕ) := Id h → Fin (capacity h)
variable {h : ℕ} (B : Bank (capacity h)) (p : Plan h)

def lineAt (i : Line h) := form B.A (wire (B.pick ∘ p) i)
def pointAt (v : Lab h) := point B.A (label (B.pick ∘ p) v)
def bits (x : ℝ) := (decide (0 < x),decide (x < 0))
def agree (r : Line h) (v : Lab h) :=
  bits ((lineAt B full r).val (pointAt B full v)) =
  bits ((lineAt B p r).val (pointAt B p v))

theorem sameAt (j : Id h) (k : Key) :
    colour B.A B.P B.M (B.pick (full j)) k =
    colour B.A B.P B.M (B.pick (p j)) k :=
  congrFun (B.same _ _) k

theorem poleBits (r : Line h) :
    bits ((lineAt B full r).val B.P) = bits ((lineAt B p r).val B.P) := by
  rcases r with a|a|⟨j,z⟩
  · rfl
  · rfl
  · exact sameAt B p j (.inr (.inr z),.inr (.inr true))

def omitRow (g : ℕ → Bool) : Line h → Bool
  | .inr (.inr (j,.inr _)) => g j.val
  | _ => false

def Retains (g : ℕ → Bool) :=
  ∀ i j : Id h, Arc h i.val j.val → g j.val = false → Link B (p i) (p j)

theorem forward : Forward B.A (B.pick ∘ (@full h)) :=
  fun i j a => (link B (show full i < full j from (ordered a).1)).2.1

theorem transfer {g : ℕ → Bool} (s : Retains B p g) {r : Line h} {v : Lab h}
    (ok : omitRow g r = false) (mem : v ∈ mask r) : agree B p r v := by
  rcases r with a|k|⟨j,b|_⟩
  · obtain ⟨w,_,rfl⟩ := mem_image.mp mem
    rfl
  · obtain ⟨w,_,rfl⟩ := mem_image.mp mem
    rcases w with w|⟨i,w⟩
    · rfl
    · exact sameAt B p i (.inr (.inl k),.inr (.inl w))
  · rcases mem_union.mp mem with u|u
    · obtain ⟨w,_,rfl⟩ := mem_image.mp u
      exact sameAt B p j (.inr (.inr (.inl b)),.inl w)
    · obtain ⟨w,_,rfl⟩ := mem_image.mp u
      exact sameAt B p j (.inr (.inr (.inl b)),.inr (.inl w))
  · rcases read_iff.mp mem with ⟨w,rfl⟩|⟨w,rfl⟩|⟨w,rfl⟩|⟨i,e,⟨x,y⟩,rfl⟩
    · exact sameAt B p j (.inr (.inr (.inr ())),.inl (.inl (0,w)))
    · exact sameAt B p j (.inr (.inr (.inr ())),.inl (.inl (1,w)))
    · exact sameAt B p j (.inr (.inr (.inr ())),.inr (.inl (.inl (0,w))))
    · have u := forward B i j e x y
      have w := (s i j e ok).2.1 x y
      have aux {a b : ℝ} (ha : a < 0) (hb : b < 0) : bits a = bits b := by
        simp [bits,ha,hb,ha.not_gt,hb.not_gt]
      exact aux u w
end MRCN.Template
