import MRCN.Shrink
set_option autoImplicit false
noncomputable section
namespace MRCN.Tilt
open Gate Cells Strip Finset
open scoped Classical
variable {F : Finset Form} {X Y Z W R : Block} {a b c d : Pt} {l : Form}

def sides (R : Block) : Finset Form := univ.image R.f ∪ univ.image R.u
def family {ι : Type} [Fintype ι] (B : ι → Block) := univ.biUnion (fun i => sides (B i))
theorem member {ι : Type} [Fintype ι] (B : ι → Block) (i : ι) : sides (B i) ⊆ family B :=
  subset_biUnion_of_mem (fun j => sides (B j)) (mem_univ i)

def Tracks (R X : Block) (p : Pt) := ∀ f ∈ sides R, ∀ i j, Preserves p (X.q i j) f

theorem Guards.narrow (g : Guards F a X) {E : Finset Form} (s : E ⊆ F) :
    Guards E a X := ⟨g.1,fun f e => g.2 f (s e)⟩
theorem Guards.sees (g : Guards F a X) (s : sides R ⊆ F) :
    Tracks R X a := fun f e => g.2 f (s e)
theorem Guards.neg (g : Guards F a X) (m : l ∈ F) (e : l.val a < 0) :
    OnNine X l := fun i j => by simpa using g.2 l m i j 1 (by simpa using e)
theorem Guards.pos (g : Guards F a X) (m : l ∈ F) (e : 0 < l.val a) :
    Above X l := fun i j => by simpa using g.2 l m i j (-1) (by simpa using e)

theorem port {f g u v : Form} (e : Column f g u v a) (x : Tracks R X a)
    (hf : f ∈ sides R) (hg : g ∈ sides R) (hu : u ∈ sides R) (hv : v ∈ sides R) :
    Port X f g u v := by
  obtain ⟨s,h,k,l,m⟩ := e
  exact ⟨s,fun i j => ⟨x f hf i j s h,x g hg i j s k,x u hu i j s l,
    by simpa using x v hv i j (-s) (by simpa using m)⟩⟩

theorem couple {f u : Bool → Form} (e : Pair a b f u) (x : Tracks R X a) (y : Tracks R Y b)
    (hf : ∀ k, f k ∈ sides R) (hu : ∀ k, u k ∈ sides R) :
    Coupled X Y (f false) (f true) (u false) (u true) := by
  rcases e with ⟨v,w⟩|⟨v,w⟩
  · exact .inl ⟨port v x (hf _) (hf _) (hu _) (hu _),port w y (hf _) (hf _) (hu _) (hu _)⟩
  · exact .inr ⟨port v y (hf _) (hf _) (hu _) (hu _),port w x (hf _) (hf _) (hu _) (hu _)⟩

theorem Exact.build (e : Exact R a b c d) (x : Tracks R X a) (y : Tracks R Y b)
    (z : Tracks R Z c) (w : Tracks R W d) : Built R X Y Z W := by
  have hf (k) : R.f k ∈ sides R := mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have hu (k) : R.u k ∈ sides R := mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  exact ⟨couple e.1 x y hf hu,couple e.2 z w hu hf⟩

def axis : Form := ⟨0,1,0⟩
theorem nudge (x : OpenCell X a) (d : Pt) : Large fun t => OpenCell X (step a d t) := by
  obtain ⟨K,k⟩ := both (allLarge fun i => preserve a d (X.f i))
    (allLarge fun i => preserve a d (X.u i))
  refine ⟨K,fun t ht => ⟨fun i => ?_,fun i => ?_⟩⟩
  · simpa using (k t ht).1 i 1 (by simpa using x.1 i)
  · simpa using (k t ht).2 i 1 (by simpa using x.2 i)

theorem Guards.pierced (g : Guards F a X) (e : a.2 = 0) : Pierced X axis := by
  obtain ⟨t,ht,u,v⟩ := pick (both (nudge g.1 (0,-1)) (nudge g.1 (0,1)))
  refine ⟨_,_,u,v,?_⟩
  simp [axis,Form.val,step,e,ht]
  exact div_neg_of_neg_of_pos (by norm_num) ht
end MRCN.Tilt
