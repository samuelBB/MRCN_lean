import MRCN.RadialOrder
import MRCN.CapTable

set_option autoImplicit false
set_option maxHeartbeats 600000
namespace MRCN.Example.Witness
open Split

def block : Node → Block
  | .inl v => reader v
  | .inr ⟨i,a,_⟩ => port i a

def pos : Node → ℕ
  | .inl _ => 0
  | .inr ⟨_,a,u⟩ => if a then 71 - siteRank u else siteRank u

theorem site_bound (u : Site) : siteRank u ≤ 71 := by
  rcases u with (_ | _) | k <;> simp [siteRank]

theorem bound (x : Node) : pos x ≤ 71 := by
  rcases x with v | ⟨i,a,u⟩
  · exact Nat.zero_le _
  · change (if a then 71 - siteRank u else siteRank u) ≤ 71
    split
    · omega
    · exact site_bound u

@[simp] theorem port_lt (i : I) (a : Bool) : (port i a).val < 16 := by
  simp only [port]; split <;> omega

@[simp] theorem port_eq {i j : I} {a b : Bool} : port i a = port j b ↔ i = j ∧ a = b := by
  cases a <;> cases b <;> simp [port, Fin.ext_iff] <;> omega

theorem duplicate {p a : Node} (h : block p = block a) (ne : p ≠ a) :
    (block p).val < 16 ∧ pos p ≠ pos a := by
  rcases p with v | ⟨i,b,u⟩ <;> rcases a with w | ⟨j,c,y⟩
  · have eq : reader v = reader w := h
    have : v = w := by simpa [reader,Fin.ext_iff] using eq
    exact False.elim (ne (congrArg Sum.inl this))
  · change reader v = port j c at h
    have : (reader v).val < 16 := h.symm ▸ port_lt j c
    simp [reader] at this
  · change port i b = reader w at h
    have : (reader w).val < 16 := h ▸ port_lt i b
    simp [reader] at this
  · change port i b = port j c at h
    obtain ⟨rfl,rfl⟩ := port_eq.mp h
    have nu : siteRank u ≠ siteRank y := siteRank_inj.ne (by intro e; subst y; exact ne rfl)
    have hu := site_bound u
    have hy := site_bound y
    refine ⟨port_lt i b,?_⟩
    change (if b then 71 - siteRank u else siteRank u) ≠ (if b then 71 - siteRank y else siteRank y)
    split <;> omega

/-- Replace each extreme point by a cyclic interval. At its own pivot,
the two parts of the interval lie at the two ends of the radial order. -/
def key (p a : Node) :=
  if block p = block a then
    if pos p < pos a then pos a else 4000 + pos a
  else 100 + 100 * rank (block p) (block a) + pos a

def dir (p a : Node) := if (block p).val < 16 then true else flag (block p) (block a)
def side (p a b : Node) := turn (key p a) (key p b) (dir p a) (dir p b)

theorem key_sep (p a b : Node) (nd : [p,a,b].Nodup) : key p a ≠ key p b := by
  simp at nd
  have ha := bound a
  have hb := bound b
  have ra : rank (block p) (block a) < 32 := Nat.mod_lt _ (by decide)
  have rb : rank (block p) (block b) < 32 := Nat.mod_lt _ (by decide)
  by_cases ab : block a = block b
  · have n := (duplicate ab nd.2).2
    unfold key
    rw [ab]
    split_ifs <;> omega
  · by_cases pa : block p = block a
    · have pb := mt (fun h => pa.symm.trans h) ab
      simp only [key,if_pos pa,if_neg pb]; split <;> omega
    by_cases pb : block p = block b
    · simp only [key,if_pos pb,if_neg pa]; split <;> omega
    have n := different _ _ _ pa pb ab
    simp only [key,if_neg pa,if_neg pb]; omega

theorem away {p a b : Node} (pa : block p ≠ block a) (pb : block p ≠ block b)
    (ab : block a ≠ block b) : side p a b = base (block p) (block a) (block b) := by
  have n := different _ _ _ pa pb ab
  have ha := bound a
  have hb := bound b
  have d (x : Node) (hx : block p ≠ block x) : dir p x = flag (block p) (block x) := by
    unfold dir
    split
    · exact (cap_flag _ _ (by assumption) hx).symm
    · rfl
  simp only [side,turn,key,if_neg pa,if_neg pb,d a pa,d b pb,base]
  congr 1
  exact decide_eq_decide.mpr (by omega)

theorem twin {p a b : Node} (pa : block p ≠ block a) (ab : block a = block b) :
    side p a b = decide (pos a < pos b) := by
  simp [side,turn,key,dir,← ab,pa]

theorem first {p a b : Node} (pa : block p = block a) (ne : p ≠ a)
    (pb : block p ≠ block b) : side p a b = decide (pos p < pos a) := by
  have ha := bound a
  have hb := bound b
  have rb : rank (block p) (block b) < 32 := Nat.mod_lt _ (by decide)
  simp only [side,turn,dir,if_pos (duplicate pa ne).1,key,if_pos pa,if_neg pb]
  split <;> simp <;> omega

theorem backwards {p a b : Node} (nd : [p,a,b].Nodup) : side p b a = !side p a b :=
  turn_rev (key_sep _ _ _ nd) _ _

theorem rotate (p a b : Node) (nd : [p,a,b].Nodup) : side a b p = side p a b := by
  simp at nd
  by_cases pa : block p = block a
  · by_cases pb : block p = block b
    · have hp := duplicate pa nd.1.1
      have hb := duplicate pb nd.1.2
      have ha := duplicate (pa.symm.trans pb) nd.2
      simp only [side,turn,key,dir,if_pos hp.1,if_pos ha.1,if_pos pa,if_pos pa.symm,
        if_pos pb,if_pos (pa.symm.trans pb)]
      have u := bound p
      have v := bound a
      have w := bound b
      split_ifs <;> simp <;> omega
    · have ab : block a ≠ block b := by grind
      rw [backwards (p:=a) (a:=p) (b:=b) (by simp; grind),first pa.symm (Ne.symm nd.1.1) ab,first pa nd.1.1 pb]
      have := (duplicate pa nd.1.1).2
      rcases lt_or_gt_of_ne this with t|t <;> simp [t,t.not_gt]
  by_cases pb : block p = block b
  · have ab : block a ≠ block b := by grind
    rw [twin ab pb.symm,backwards (p:=p) (a:=b) (b:=a) (by simp; grind),first pb nd.1.2 pa]
    have := (duplicate pb nd.1.2).2
    rcases lt_or_gt_of_ne this with t|t <;> simp [t,t.not_gt]
  by_cases ab : block a = block b
  · rw [first ab nd.2 (Ne.symm pa),twin pa ab]
  rw [away ab (Ne.symm pa) (Ne.symm pb),away pa pb ab,cyclic _ _ _ pa pb ab]

def orders : Radial Node := ⟨key,dir,key_sep,rotate⟩
end MRCN.Example.Witness
