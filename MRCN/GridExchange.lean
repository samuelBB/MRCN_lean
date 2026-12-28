import MRCN.DiskParallel

/-! # Single meetings and separation in a continuous grid
An intersecting support must have two points separated by the other
support in the affine plane. No coordinate sign test is a premise.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk

private theorem zero_between {d : ℝ → ℝ} (c : Continuous d) {a b : ℝ}
    (l : d a ≤ 0) (u : 0 ≤ d b) : ∃ x ∈ Set.uIcc a b, d x = 0 :=
  intermediate_value_uIcc c.continuousOn (Set.mem_uIcc_of_le l u)

private theorem oriented {f g : C(ℝ, ℝ)} {z a b s : ℝ} (m : f z = g z)
    (unique : ∀ x, f x = g x → x = z) (ab : a ≤ b)
    (l : s * (g a - f a) < 0) (u : 0 < s * (g b - f b)) : Exchange f g z s := by
  let d := fun x => s * (g x - f x)
  have c : Continuous d := by unfold d; fun_prop
  have only (x) (h : d x = 0) : x = z :=
    unique x (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (left_ne_zero_of_mul l.ne))).symm
  obtain ⟨x,hx,e⟩ := zero_between c l.le u.le
  rw [only x e,Set.uIcc_of_le ab] at hx
  have az := hx.1.lt_of_ne (fun eq => l.ne (by rw [eq,m,sub_self,mul_zero]))
  have zb := hx.2.lt_of_ne (fun eq => u.ne' (by rw [← eq,m,sub_self,mul_zero]))
  refine ⟨m,fun y hy => ?_,fun y hy => ?_⟩
  · by_contra! bad
    obtain ⟨w,hw,h⟩ := zero_between c l.le bad
    rw [only w h] at hw
    rcases Set.mem_uIcc.mp hw with h|h
    · exact hy.not_ge h.2
    · exact az.not_ge h.2
  · by_contra! bad
    obtain ⟨w,hw,h⟩ := zero_between c bad u.le
    rw [only w h] at hw
    rcases Set.mem_uIcc.mp hw with h|h
    · exact hy.not_ge h.1
    · exact zb.not_ge h.1

private theorem classify {f g : C(ℝ, ℝ)}
    (cross : ∀ z, f z = g z → (∀ x, f x = g x → x = z) ∧
      (∃ a, g a < f a) ∧ (∃ b, f b < g b)) : Compatible f g := by
  by_cases h : ∃ z, f z = g z
  · obtain ⟨z,m⟩ := h
    obtain ⟨only,⟨a,l⟩,⟨b,u⟩⟩ := cross z m
    left
    rcases le_total a b with ab|ab
    · exact ⟨z,1,oriented m only ab (by simpa using l) (by simpa using u)⟩
    · exact ⟨z,-1,oriented m only ab (by simpa using u) (by simpa using l)⟩
  right
  by_contra! bad
  obtain ⟨⟨a,l⟩,⟨b,u⟩⟩ := bad
  have c : Continuous (fun x => g x - f x) := by fun_prop
  obtain ⟨z,_,e⟩ := zero_between c (sub_nonpos.mpr l) (sub_nonneg.mpr u)
  exact h ⟨z,(sub_eq_zero.mp e).symm⟩

variable {P I : Type} [TopologicalSpace P]

/-- Two points off A on B cannot be joined in the complement of A. -/
def Separates (A B : Set P) : Prop :=
  ∃ p ∈ B, p ∉ A ∧ ∃ q ∈ B, q ∉ A ∧
    ∀ γ : C(unitInterval, P), γ 0 = p → γ 1 = q → ∃ t, γ t ∈ A

/-- Coordinates of two parallel projections, continuous intersection of
the fibers, and continuous intersection of each vertical with each support. -/
structure Grid (line : I → Set P) where
  x : C(P, ℝ)
  y : C(P, ℝ)
  node : C(Pt, P)
  node_xy : ∀ p, node (x p,y p) = p
  fst : ∀ a b, x (node (a,b)) = a
  snd : ∀ a b, y (node (a,b)) = b
  cut : I → C(ℝ, P)
  incident : ∀ i a, cut i a ∈ line i
  vertical : ∀ i a, x (cut i a) = a
  only : ∀ i p, p ∈ line i → cut i (x p) = p

namespace Grid
variable {line : I → Set P} (K : Grid line)

def coord (p : P) : Pt := (K.x p,K.y p)

theorem injective : Function.Injective K.coord :=
  Function.LeftInverse.injective (g := K.node) K.node_xy

def height (i : I) : C(ℝ, ℝ) := K.y.comp (K.cut i)

theorem on_graph (i : I) (p : P) : p ∈ line i ↔ K.height i (K.x p) = K.y p := by
  constructor
  · exact fun h => congrArg K.y (K.only i p h)
  · intro h
    have eq : K.cut i (K.x p) = p := K.injective (Prod.ext (K.vertical i _) h)
    exact eq ▸ K.incident i (K.x p)

private theorem signs {i j : I} (sep : Separates (line i) (line j)) :
    (∃ a, K.height j a < K.height i a) ∧ (∃ b, K.height i b < K.height j b) := by
  obtain ⟨p,hp,np,q,hq,nq,block⟩ := sep
  let d := fun r => K.y r - K.height i (K.x r)
  have ne (r) (n : r ∉ line i) : d r ≠ 0 :=
    fun e => n ((K.on_graph i r).mpr (sub_eq_zero.mp e).symm)
  let x := fun t : unitInterval => (1-(t:ℝ))*K.x p + (t:ℝ)*K.x q
  let y := fun t : unitInterval => K.height i (x t) + ((1-(t:ℝ))*d p + (t:ℝ)*d q)
  let γ : C(unitInterval, P) := ⟨fun t => K.node (x t,y t),by unfold y x; fun_prop⟩
  have a : γ 0 = p := by
    change K.node (x 0,y 0) = p
    simp [y,x,d,K.node_xy]
  have b : γ 1 = q := by
    change K.node (x 1,y 1) = q
    simp [y,x,d,K.node_xy]
  obtain ⟨t,h⟩ := block γ a b
  have e := (K.on_graph i _).mp h
  change K.height i (K.x (K.node (x t,y t))) = K.y (K.node (x t,y t)) at e
  rw [K.fst,K.snd] at e
  have zero : (1-(t:ℝ))*d p + (t:ℝ)*d q = 0 := by
    unfold y at e
    exact (add_left_cancel (e.symm.trans (add_zero _).symm))
  have opposite : d p < 0 ∧ 0 < d q ∨ 0 < d p ∧ d q < 0 := by
    have t0 := t.2.1
    have t1 := t.2.2
    rcases (ne p np).lt_or_gt with l|l <;> rcases (ne q nq).lt_or_gt with u|u
    · exfalso
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t1) l.le,
        mul_nonpos_of_nonneg_of_nonpos t0 u.le]
    · exact .inl ⟨l,u⟩
    · exact .inr ⟨l,u⟩
    · exfalso
      nlinarith [mul_nonneg (sub_nonneg.mpr t1) l.le,mul_nonneg t0 u.le]
  unfold d at opposite
  rw [← (K.on_graph j p).mp hp,← (K.on_graph j q).mp hq] at opposite
  rcases opposite with h|h
  · exact ⟨⟨_,sub_neg.mp h.1⟩,⟨_,sub_pos.mp h.2⟩⟩
  · exact ⟨⟨_,sub_neg.mp h.2⟩,⟨_,sub_pos.mp h.1⟩⟩

theorem compatible {i j : I} (unique : (line i ∩ line j).Subsingleton)
    (cross : (line i ∩ line j).Nonempty → Separates (line i) (line j)) :
    Compatible (K.height i) (K.height j) := by
  have mem (a) (e : K.height i a = K.height j a) : K.cut i a ∈ line i ∩ line j := by
    refine ⟨K.incident i a,(K.on_graph j _).mpr ?_⟩
    rw [K.vertical]
    exact e.symm
  apply classify
  intro z h
  refine ⟨fun a e => ?_,K.signs (cross ⟨_,mem z h⟩)⟩
  simpa only [K.vertical] using congrArg K.x (unique (mem a e) (mem z h))

end Grid
end MRCN.Split.Pseudolinear.Disk
