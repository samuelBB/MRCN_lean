import MRCN.DiskSupports

/-! # A horizontal drawing for a matching
When all projective supports meet on the marked line, their affine
portions are disjoint. A replacement drawing suffices in this case.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk
variable {X I : Type} {G : I → Pair X}

def endpoint (G : I → Pair X) (p : I × Bool) : X :=
  if p.2 then (G p.1).2 else (G p.1).1

variable [Fintype X] [Fintype I]

private def row (p : I × Bool) : Pt := (if p.2 then 1 else 0,rank p.1)

private theorem row_inj : Function.Injective (row (I := I)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ e
  have h : (rank i : ℝ) = rank j := congrArg Prod.snd e
  have eq : i = j := rank_inj (Nat.cast_injective (R := ℝ) h)
  subst j
  cases a <;> cases b <;> simp_all [row]

def horizontal (i : I) (t : unitInterval) : Pt := (t,rank i)

theorem matching_supports (simple : Graph.Simple G) (inj : Function.Injective (endpoint G)) :
    Nonempty (Supports G horizontal) := by
  let iso : X → Pt := fun a => (2,rank a)
  let pt := Function.extend (endpoint G) row iso
  have hit (p) : pt (endpoint G p) = row p := inj.extend_apply row iso p
  have miss (a) (h : a ∉ Set.range (endpoint G)) : pt a = iso a :=
    Function.extend_apply' row iso a h
  have diff (p : I × Bool) (a : X) : row p ≠ iso a := by
    intro e
    have := congrArg Prod.fst e
    cases p with
    | mk i b => cases b <;> norm_num [row,iso] at this
  have one : Function.Injective pt := by
    intro a b eq
    by_cases ha : a ∈ Set.range (endpoint G)
    · obtain ⟨p,rfl⟩ := ha
      rw [hit] at eq
      by_cases hb : b ∈ Set.range (endpoint G)
      · obtain ⟨q,rfl⟩ := hb
        rw [hit] at eq
        exact congrArg _ (row_inj eq)
      exact (diff _ _ (eq.trans (miss b hb))).elim
    rw [miss a ha] at eq
    by_cases hb : b ∈ Set.range (endpoint G)
    · obtain ⟨q,rfl⟩ := hb
      rw [hit] at eq
      exact (diff _ _ eq.symm).elim
    rw [miss b hb] at eq
    have h : (rank a : ℝ) = rank b := congrArg Prod.snd eq
    exact rank_inj (Nat.cast_injective (R := ℝ) h)
  refine ⟨⟨simple,pt,one,fun i => (hit (i,false)).symm,fun i => (hit (i,true)).symm,
    fun i => by unfold horizontal; fun_prop,fun _ _ _ e => Subtype.ext e,?_,
    fun i => ContinuousMap.const ℝ (rank i : ℝ),fun _ _ => rfl,?_⟩⟩
  · intro i t ht a eq
    have e : (t : ℝ) = (pt a).1 := congrArg Prod.fst eq
    have l : (0 : ℝ) < t := ht.1
    have u : (t : ℝ) < 1 := ht.2
    by_cases ha : a ∈ Set.range (endpoint G)
    · obtain ⟨⟨j,b⟩,rfl⟩ := ha
      rw [hit] at e
      cases b
      · exact l.ne' e
      · exact u.ne e
    rw [miss a ha] at e
    change (t : ℝ) = 2 at e
    linarith
  · intro i j ne
    have h : (rank i : ℝ) ≠ rank j := fun e => ne (rank_inj (Nat.cast_injective (R := ℝ) e))
    exact .inr (h.lt_or_gt.imp (fun a _ => a) (fun a _ => a))

omit [Fintype X] in
theorem horizontal_clear (G : I → Pair X) (i j : I) : ¬arcCross G horizontal i j := by
  rintro ⟨sep,_,_,t,u,_,_,e⟩
  have h : (rank i : ℝ) = rank j := congrArg Prod.snd e
  have eq : i = j := rank_inj (Nat.cast_injective (R := ℝ) h)
  exact sep.1 (by rw [eq])

end MRCN.Split.Pseudolinear.Disk
