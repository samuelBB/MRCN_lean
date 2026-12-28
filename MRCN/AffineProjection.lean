import MRCN.GridDrawing

/-! # Two parallel projections in an affine plane

Only fixed-direction operations are needed. The origin axes have real
parametrizations, and intersection in two different directions varies
continuously with the points specifying the parallels.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk

structure ParallelPlane (P D : Type) [TopologicalSpace P] where
  origin : P
  fiber : D → P → Set P
  self : ∀ d p, p ∈ fiber d p
  same : ∀ d p q, p ∈ fiber d q → fiber d p = fiber d q
  axis : ∀ d, ℝ ≃ₜ (fiber d origin)
  meet : ∀ d e, d ≠ e → C(P × P, P)
  left : ∀ d e h p q, meet d e h (p,q) ∈ fiber d p
  right : ∀ d e h p q, meet d e h (p,q) ∈ fiber e q
  unique : ∀ d e, d ≠ e → ∀ p q, (fiber d p ∩ fiber e q).Subsingleton

variable {P D I : Type} [TopologicalSpace P]
namespace ParallelPlane
variable (A : ParallelPlane P D) {d e : D}

def foot (h : d ≠ e) : C(P, A.fiber e A.origin) :=
  ⟨fun p => ⟨A.meet d e h (p,A.origin),A.right _ _ _ _ _⟩,by fun_prop⟩

def proj (h : d ≠ e) : C(P, ℝ) :=
  ⟨fun p => (A.axis e).symm (A.foot h p),by fun_prop⟩

theorem proj_eq (h : d ≠ e) (p q : P) :
    A.proj h p = A.proj h q ↔ p ∈ A.fiber d q := by
  change (A.axis e).symm (A.foot h p) = (A.axis e).symm (A.foot h q) ↔ _
  rw [(A.axis e).symm.injective.eq_iff]
  constructor
  · intro eq
    have a : (A.foot h p).val ∈ A.fiber d p := A.left _ _ _ _ _
    have b : (A.foot h q).val ∈ A.fiber d q := A.left _ _ _ _ _
    rw [eq] at a
    rw [← A.same d _ _ b,A.same d _ _ a]
    exact A.self _ _
  · intro m
    apply Subtype.ext
    apply A.unique d e h q A.origin
    · exact ⟨by rw [← A.same d p q m]; exact A.left _ _ _ _ _,(A.foot h p).property⟩
    · exact ⟨A.left _ _ _ _ _,(A.foot h q).property⟩

theorem axis_proj (h : d ≠ e) (a : ℝ) : A.proj h (A.axis e a) = a := by
  have eq : A.foot h (A.axis e a) = A.axis e a := by
    apply Subtype.ext
    exact A.unique d e h (A.axis e a) A.origin
      ⟨A.left _ _ _ _ _,A.right _ _ _ _ _⟩ ⟨A.self _ _,(A.axis e a).property⟩
  change (A.axis e).symm (A.foot h _) = a
  rw [eq,Homeomorph.symm_apply_apply]

private theorem read (h : d ≠ e) {p : P} {a : ℝ} :
    p ∈ A.fiber d (A.axis e a) ↔ A.proj h p = a := by
  rw [← A.proj_eq h,A.axis_proj h]

def grid (dir : I → D) (base : I → P) (h : d ≠ e) (avoid : ∀ i, d ≠ dir i) :
    Grid (fun i => A.fiber (dir i) (base i)) where
  x := A.proj h
  y := A.proj h.symm
  node := ⟨fun z => A.meet d e h (A.axis e z.1,A.axis d z.2),by fun_prop⟩
  node_xy p := A.unique d e h _ _ ⟨A.left _ _ _ _ _,A.right _ _ _ _ _⟩
    ⟨(A.read h).mpr rfl,(A.read h.symm).mpr rfl⟩
  fst _ _ := (A.read h).mp (A.left _ _ _ _ _)
  snd _ _ := (A.read h.symm).mp (A.right _ _ _ _ _)
  cut i := ⟨fun a => A.meet d (dir i) (avoid i) (A.axis e a,base i),by fun_prop⟩
  incident _ _ := A.right _ _ _ _ _
  vertical _ _ := (A.read h).mp (A.left _ _ _ _ _)
  only i p m := A.unique d (dir i) (avoid i) _ (base i)
    ⟨A.left _ _ _ _ _,A.right _ _ _ _ _⟩ ⟨(A.read h).mpr rfl,m⟩

theorem exists_grid [Fintype I] [Infinite D] (dir : I → D) (base : I → P) :
    Nonempty (Grid (fun i => A.fiber (dir i) (base i))) := by
  obtain ⟨v,hv⟩ := (Set.finite_range dir).exists_notMem
  obtain ⟨w,hw⟩ := (Set.finite_singleton v).exists_notMem
  exact ⟨A.grid dir base (show v ≠ w from fun h => hw h.symm)
    (fun i h => hv ⟨i,h.symm⟩)⟩

/-- Vary the parallel to the first support and intersect it with the
second. Any path joining opposite levels must hit the original parallel. -/
theorem separates (h : d ≠ e) (p q : P) : Separates (A.fiber d p) (A.fiber e q) := by
  let r := A.proj h p
  let point := fun t => A.meet d e h (A.axis e t,q)
  have level (t) : A.proj h (point t) = t := (A.read h).mp (A.left _ _ _ _ _)
  have off (t) (ne : t ≠ r) : point t ∉ A.fiber d p :=
    fun m => ne ((level t).symm.trans ((A.proj_eq h _ _).mpr m))
  refine ⟨point (r-1),A.right _ _ _ _ _,off _ (by linarith),
    point (r+1),A.right _ _ _ _ _,off _ (by linarith),?_⟩
  intro γ a b
  have c : Continuous (fun t => A.proj h (γ t)) := by fun_prop
  have w : r ∈ Set.uIcc (A.proj h (γ 0)) (A.proj h (γ 1)) := by
    rw [a,b,level,level]
    exact Set.mem_uIcc_of_le (by linarith) (by linarith)
  obtain ⟨t,_,eq⟩ := intermediate_value_uIcc c.continuousOn w
  exact ⟨t,(A.proj_eq h _ _).mp eq⟩

end ParallelPlane
end MRCN.Split.Pseudolinear.Disk
