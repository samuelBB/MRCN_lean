import MRCN.OneCutRatio
import MRCN.RuntimeEntry

/-! # The one cut algorithm on labeled graphs
The driver finds the hubs, asks the cut solver one question, draws one order
from fair bits and writes the four blocks. Each step carries its declared cost. -/
set_option autoImplicit false
namespace MRCN.Split.OneCutRuntime
open ScorerRuntime CutRuntime OneCut
open LabelBits (field)

/-! ## The driver -/
section
variable {α : Type} [LabelBits α]

/-- Is the degree at least 7/8 of the edge count? -/
def dominant (es : List (α × α)) (x : α) : BitScorer.Pulse :=
  let d := incidences x es
  (decide (7*es.length ≤ 8*d.1),d.2+16*d.1+21*es.length+3)

/-- Is the degree at least 1/10000 of the edge count? -/
def heavy (es : List (α × α)) (x : α) : BitScorer.Pulse :=
  let d := incidences x es
  (decide (es.length ≤ 10000*d.1),d.2+20000*d.1+3*es.length+3)

def select (test : α → BitScorer.Pulse) : List α → List α × ℕ
  | [] => ([],1)
  | x :: xs =>
    let t := test x
    let tail := select test xs
    (if t.1 then x :: tail.1 else tail.1,t.2+tail.2+2)

/-- The dominating vertex if there is one, and otherwise all heavy vertices. -/
def hubFields (vs : List α) (es : List (α × α)) : List α × ℕ :=
  let a := select (dominant es) vs
  if a.1.isEmpty then
    let b := select (heavy es) vs
    (b.1,a.2+b.2+1)
  else (a.1,a.2+1)

abbrev Paint (α : Type) := α → Tint × ℕ

/-- The block of a vertex: hub, side of the cut, or no light edge. -/
def paintFields (hs : List α) (rest : List (α × α)) (table : List (α × Bool)) : Paint α := fun x =>
  let a := SmallRuntime.contains x hs
  if a.1 then (0,a.2+1)
  else
    let d := incidences x rest
    if d.1 = 0 then (2,a.2+d.2+2)
    else
      let b := lookupSide x table
      (if b.1 then 1 else 3,a.2+d.2+b.2+3)

def split {α : Type} (paint : Paint α) : List α → (List α × List α × List α × List α) × ℕ
  | [] => (([],[],[],[]),1)
  | x :: xs =>
    let tail := split paint xs
    let result := paint x
    let (h,a,l,b) := tail.1
    (if result.1 = 0 then (x :: h,a,l,b)
     else if result.1 = 1 then (h,x :: a,l,b)
     else if result.1 = 2 then (h,a,x :: l,b)
     else (h,a,l,x :: b),tail.2+result.2+5)

def arrange {α : Type} (paint : Paint α) (base : List α) : List α × ℕ :=
  let parts := split paint base
  let (h,a,l,b) := parts.1
  (h ++ (a ++ (l ++ b)),parts.2+2*h.length+2*a.length+2*l.length+4)

def runFields (oracle : List Bool → List Bool × ℕ) (vs : List α) (es : List (α × α))
    (draw : (s : ℕ) → FairBits.Word s) : Option (List α × List Bool) × ℕ :=
  let h := hubFields vs es
  let q := askFields oracle vs es h.1
  match q.1 with
  | none => (none,h.2+q.2+1)
  | some table =>
    let rest := restrictEdges h.1 es
    let random := PermutationOrder.cappedOrder vs draw
    let order := arrange (paintFields h.1 rest.1 table) random.1
    let out := emitOrder order.1
    (some (order.1,out.1),h.2+q.2+rest.2+random.2+order.2+out.2+2)

end

def hubList (g : Encoded.Input) : List ℕ := (hubFields g.vertices g.edges).1
def run (oracle : List Bool → List Bool × ℕ) (g : Encoded.Input)
    (draw : (s : ℕ) → FairBits.Word s) : Option (List ℕ × List Bool) × ℕ :=
  runFields oracle g.vertices g.edges draw

/-! ## Arranging the blocks -/

theorem arrange_value {α : Type} (paint : Paint α) (base : List α) :
    (arrange paint base).1 =
      base.filter (fun x => decide ((paint x).1 = 0)) ++
        (base.filter (fun x => decide ((paint x).1 = 1)) ++
          (base.filter (fun x => decide ((paint x).1 = 2)) ++
            base.filter (fun x => decide ((paint x).1 = 3)))) := by
  have h : (split paint base).1 =
      (base.filter (fun x => decide ((paint x).1 = 0)),
       base.filter (fun x => decide ((paint x).1 = 1)),
       base.filter (fun x => decide ((paint x).1 = 2)),
       base.filter (fun x => decide ((paint x).1 = 3))) := by
    induction base with
    | nil => rfl
    | cons x xs ih =>
      have e : (paint x).1 = 0 ∨ (paint x).1 = 1 ∨ (paint x).1 = 2 ∨ (paint x).1 = 3 := by
        generalize (paint x).1 = c
        fin_cases c <;> decide
      rcases e with e|e|e|e <;> simp [split,ih,e]
  simp [arrange,h]

theorem arrange_perm {α : Type} (paint : Paint α) (base : List α) :
    (arrange paint base).1.Perm base := by
  rw [arrange_value]
  induction base with
  | nil => simp
  | cons x xs ih =>
    have e : (paint x).1 = 0 ∨ (paint x).1 = 1 ∨ (paint x).1 = 2 ∨ (paint x).1 = 3 := by
      generalize (paint x).1 = c
      fin_cases c <;> decide
    rcases e with e|e|e|e
    · simpa [e] using ih
    · simpa [e] using List.perm_middle.trans (ih.cons x)
    · have k : ((xs.filter (fun x => decide ((paint x).1 = 0)) ++ xs.filter (fun x => decide ((paint x).1 = 1))) ++
          (xs.filter (fun x => decide ((paint x).1 = 2)) ++ xs.filter (fun x => decide ((paint x).1 = 3)))).Perm xs := by
        simpa using ih
      simpa [e] using List.perm_middle.trans (k.cons x)
    · have k : ((xs.filter (fun x => decide ((paint x).1 = 0)) ++ (xs.filter (fun x => decide ((paint x).1 = 1)) ++
          xs.filter (fun x => decide ((paint x).1 = 2)))) ++ xs.filter (fun x => decide ((paint x).1 = 3))).Perm xs := by
        simpa using ih
      simpa [e] using List.perm_middle.trans (k.cons x)

theorem split_cost {α : Type} (paint : Paint α) (base : List α) (B : ℕ)
    (h : ∀ x ∈ base, (paint x).2 ≤ B) : (split paint base).2 ≤ 1+base.length*(B+5) := by
  induction base with
  | nil => simp [split]
  | cons x xs ih =>
    have a := h x List.mem_cons_self
    have b := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp [split,Nat.add_mul]
    omega

theorem arrange_cost {α : Type} (paint : Paint α) (base : List α) (B : ℕ)
    (h : ∀ x ∈ base, (paint x).2 ≤ B) : (arrange paint base).2 ≤ 5+base.length*(B+7) := by
  have hs := split_cost paint base B h
  have len := (arrange_perm paint base).length_eq
  simp only [arrange,List.length_append] at len ⊢
  rw [Nat.mul_add] at hs
  rw [Nat.mul_add]
  omega

theorem arrange_map {α β : Type} (f : α → β) (p : Paint β) (base : List α) :
    arrange p (base.map f) =
      ((arrange (p ∘ f) base).1.map f,(arrange (p ∘ f) base).2) := by
  have h : split p (base.map f) =
      (let s := split (p ∘ f) base
       ((s.1.1.map f,s.1.2.1.map f,s.1.2.2.1.map f,s.1.2.2.2.map f),s.2)) := by
    induction base with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons,split,ih,Function.comp_apply]
      split_ifs <;> simp
  simp [arrange,h]

section
open Block
variable {α : Type} [DecidableEq α] [Fintype α]

omit [DecidableEq α] in
theorem arrange_pairwise (σ : Equiv.Perm α) (paint : Paint α) (base : List α)
    (h : base.Pairwise fun x y => rank (σ x) < rank (σ y)) :
    (arrange paint base).1.Pairwise
      (fun x y => slot (fun v => (paint v).1) σ x < slot (fun v => (paint v).1) σ y) := by
  let c (v : α) := (paint v).1
  let block (tag : Tint) := base.filter (fun x => decide (c x = tag))
  have same (i : Tint) : (block i).Pairwise (fun x y => slot c σ x < slot c σ y) := by
    have q := h.filter (fun x => decide (c x = i))
    apply q.imp_of_mem
    intro x y hx hy hr
    have a : c x = i := of_decide_eq_true (List.mem_filter.mp hx).2
    have b : c y = i := of_decide_eq_true (List.mem_filter.mp hy).2
    simpa [slot,a,b] using hr
  have mixed {i j : Tint} (ij : i < j) :
      ∀ x ∈ block i, ∀ y ∈ block j, slot c σ x < slot c σ y := by
    intro x hx y hy
    have a : c x = i := of_decide_eq_true (List.mem_filter.mp hx).2
    have b : c y = j := of_decide_eq_true (List.mem_filter.mp hy).2
    exact earlier c σ (by rwa [a,b])
  rw [arrange_value]
  change (block 0 ++ (block 1 ++ (block 2 ++ block 3))).Pairwise _
  refine List.pairwise_append.mpr ⟨same 0,List.pairwise_append.mpr
    ⟨same 1,List.pairwise_append.mpr ⟨same 2,same 3,mixed (by decide)⟩,?_⟩,?_⟩
  · intro x hx y hy
    rcases List.mem_append.mp hy with hy|hy
    · exact mixed (by decide : (1:Tint) < 2) x hx y hy
    · exact mixed (by decide : (1:Tint) < 3) x hx y hy
  · intro x hx y hy
    rcases List.mem_append.mp hy with hy|hy
    · exact mixed (by decide : (0:Tint) < 1) x hx y hy
    · rcases List.mem_append.mp hy with hy|hy
      · exact mixed (by decide : (0:Tint) < 2) x hx y hy
      · exact mixed (by decide : (0:Tint) < 3) x hx y hy

theorem arrange_score (edges : List (Pair α)) (σ : Equiv.Perm α) (paint : Paint α) (base : List α)
    (sorted : base.Pairwise fun x y => rank (σ x) < rank (σ y))
    (covers : ∀ x : α, x ∈ base) :
    SmallSearch.listScore edges (arrange paint base).1 =
      score (SmallSearch.edgeGraph edges) (geom (draw (fun v => (paint v).1) σ)) := by
  classical
  let order := (arrange paint base).1
  let c (v : α) := (paint v).1
  have ord (x y : α) : order.idxOf x < order.idxOf y ↔ slot c σ x < slot c σ y :=
    LargeCandidates.idxOf_lt_iff order _ (arrange_pairwise σ paint base sorted)
      ((arrange_perm paint base).mem_iff.mpr (covers x))
      ((arrange_perm paint base).mem_iff.mpr (covers y))
  rw [SmallSearch.listScore_sum,score,pairs,tally]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨a,b⟩ := SmallSearch.edgeGraph edges i
  obtain ⟨u,v⟩ := SmallSearch.edgeGraph edges j
  have hc := crossRanks_iff (parabolic (slot c σ)) (distinct c σ) a b u v
  have cb (w x y z : α) :
      crossRanks (order.idxOf w) (order.idxOf x) (order.idxOf y) (order.idxOf z) =
      crossRanks (slot c σ w) (slot c σ x) (slot c σ y) (slot c σ z) := by
    simp [crossRanks,ccwRanks,ord]
  rw [cb,tick]
  change (crossRanks (slot c σ a) (slot c σ b) (slot c σ u) (slot c σ v)).toNat =
    (if geom (parabola (slot c σ)) (a,b) (u,v) then 1 else 0)
  rw [← hc]
  split <;> simp_all

end

/-! ## The blocks of the driver are those of the proof -/

theorem select_value {α : Type} (test : α → BitScorer.Pulse) (xs : List α) :
    (select test xs).1 = xs.filter fun x => (test x).1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : (test x).1 <;> simp [select,h,ih]

theorem incidences_zero (x : ℕ) (es : List (ℕ × ℕ)) :
    (incidences x es).1 = 0 ↔ ∀ e ∈ es, e.1 ≠ x ∧ e.2 ≠ x := by
  induction es with
  | nil => simp [incidences]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    have test (a : ℕ) : (eqFields x.bits a.bits).1.toNat = 0 ↔ a ≠ x := by
      cases h : (eqFields x.bits a.bits).1
      · have n : ¬x.bits = a.bits := fun e => by
          rw [(eqFields_spec _ _).mpr e] at h; exact Bool.noConfusion h
        simpa using fun e : a = x => n (by rw [e])
      · simpa using (bits_injective ((eqFields_spec _ _).mp h)).symm
    simp only [incidences,field_nat,Nat.add_eq_zero,test,ih,List.forall_mem_cons]

section
variable {α : Type} [DecidableEq α] [Fintype α] (g : Encoded.Input) (label : α → ℕ)
  (inj : Function.Injective label) (es : List (Pair α))
  (he : g.edges = es.map fun e => (label e.1,label e.2))
include inj he

theorem degree_value (x : α) :
    ((incidences (label x) g.edges).1:ℝ) = Mass.deg (SmallSearch.edgeGraph es) x := by
  rw [he]; exact incidence_transport label inj es x

theorem dominant_value (x : α) : (dominant g.edges (label x)).1 = true ↔
    x ∈ topHubs (SmallSearch.edgeGraph es) := by
  have d := degree_value g label inj es he x
  have m : g.edges.length = es.length := by simp [he]
  simp only [dominant,decide_eq_true_eq,topHubs,Finset.mem_filter,Finset.mem_univ,true_and,
    Fintype.card_fin,← d,m]
  constructor
  · intro h
    have : (7:ℝ)*es.length ≤ 8*(incidences (label x) g.edges).1 := by exact_mod_cast h
    linarith
  · intro h
    have : (7:ℝ)*es.length ≤ 8*(incidences (label x) g.edges).1 := by linarith
    exact_mod_cast this

theorem heavy_value (x : α) : (heavy g.edges (label x)).1 = true ↔
    x ∈ allHubs (SmallSearch.edgeGraph es) := by
  have d := degree_value g label inj es he x
  have m : g.edges.length = es.length := by simp [he]
  simp only [heavy,decide_eq_true_eq,allHubs,Finset.mem_filter,Finset.mem_univ,true_and,
    Fintype.card_fin,← d,m]
  constructor
  · intro h
    have : (es.length:ℝ) ≤ 10000*(incidences (label x) g.edges).1 := by exact_mod_cast h
    linarith
  · intro h
    have : (es.length:ℝ) ≤ 10000*(incidences (label x) g.edges).1 := by linarith
    exact_mod_cast this

theorem hub_value (hv : g.vertices = List.ofFn (label ∘ (Fintype.equivFin α).symm)) (x : α) :
    label x ∈ hubList g ↔ x ∈ hubs (SmallSearch.edgeGraph es) := by
  classical
  have cover (x : α) : label x ∈ g.vertices := by
    rw [hv]; exact List.mem_ofFn.mpr ⟨Fintype.equivFin α x,by simp⟩
  have back (v : ℕ) (h : v ∈ g.vertices) : ∃ y, label y = v := by
    rw [hv] at h
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
    exact ⟨_,hi⟩
  have empty : (select (dominant g.edges) g.vertices).1.isEmpty = true ↔
      ¬(topHubs (SmallSearch.edgeGraph es)).Nonempty := by
    rw [select_value,List.isEmpty_iff,List.filter_eq_nil_iff]
    constructor
    · rintro h ⟨y,hy⟩
      exact h _ (cover y) ((dominant_value g label inj es he y).mpr hy)
    · intro h v hv t
      obtain ⟨y,rfl⟩ := back v hv
      exact h ⟨y,(dominant_value g label inj es he y).mp t⟩
  unfold hubList hubFields hubs
  by_cases t : (topHubs (SmallSearch.edgeGraph es)).Nonempty
  · have e : ¬(select (dominant g.edges) g.vertices).1.isEmpty = true := fun h => empty.mp h t
    dsimp only
    rw [if_pos t,if_neg e]
    simp only [select_value,List.mem_filter,cover x,true_and]
    exact dominant_value g label inj es he x
  · have e := empty.mpr t
    dsimp only
    rw [if_neg t,if_pos e]
    simp only [select_value,List.mem_filter,cover x,true_and]
    exact heavy_value g label inj es he x

theorem busy_value (hs : List ℕ) (H : Finset α) (h : ∀ x, label x ∈ hs ↔ x ∈ H) (x : α) (hx : x ∉ H) :
    ¬(incidences (label x) (g.edges.filter (keep hs))).1 = 0 ↔
      busy (SmallSearch.edgeGraph es) H x := by
  rw [incidences_zero,he]
  constructor
  · intro n
    push_neg at n
    obtain ⟨e,m,t⟩ := n
    obtain ⟨m,k⟩ := List.mem_filter.mp m
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp m
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hf
    have k' : f.1 ∉ H ∧ f.2 ∉ H := by simpa [keep,h] using k
    have t' : f.1 = x ∨ f.2 = x := by
      by_cases a : f.1 = x
      · exact Or.inl a
      · exact Or.inr (inj (t fun e => a (inj e)))
    have ei : SmallSearch.edgeGraph es i = f := hi
    exact ⟨hx,i,by rw [ei]; exact t',by rw [ei]; exact k'⟩
  · rintro ⟨_,i,t,k⟩ n
    have m : (label (SmallSearch.edgeGraph es i).1,label (SmallSearch.edgeGraph es i).2) ∈
        (es.map fun e => (label e.1,label e.2)).filter (keep hs) := by
      refine List.mem_filter.mpr ⟨List.mem_map_of_mem (List.get_mem es i),?_⟩
      simpa [keep,h] using k
    have z := n _ m
    rcases t with t|t
    · exact z.1 (by rw [t])
    · exact z.2 (by rw [t])

end

/-- With the solver's reply, the driver writes the four blocks in the drawn order. -/
theorem run_value (oracle : List Bool → List Bool × ℕ) (g : Encoded.Input)
    (draw : (s : ℕ) → FairBits.Word s) (side : ℕ → Bool)
    (reply : (oracle (g.restrict (keep (hubList g))).bits).1 = g.vertices.map side) :
    let paint := paintFields (hubList g) (g.edges.filter (keep (hubList g)))
      (g.vertices.map fun v => (v,side v))
    let order := (arrange paint (PermutationOrder.cappedOrder g.vertices draw).1).1
    (run oracle g draw).1 = some (order,Encoded.Input.vertexFields order) := by
  have a := ask_value oracle g (hubList g) side reply
  change (askFields oracle g.vertices g.edges (hubFields g.vertices g.edges).1).1 = _ at a
  simp only [run,runFields,a,restrictEdges_value,emitOrder_value]
  rfl

noncomputable section

/-- The written order attains the score that the proof assigns to this seed and
these random bits. -/
theorem run_score {α Ω : Type} [DecidableEq α] [Fintype α] [Fintype Ω]
    (g : Encoded.Input) (label : α → ℕ) (inj : Function.Injective label) (es : List (Pair α))
    (he : g.edges = es.map fun e => (label e.1,label e.2))
    (hv : g.vertices = List.ofFn (label ∘ (Fintype.equivFin α).symm))
    (O : Mass.CutOracle (Ω:=Ω) (SmallSearch.edgeGraph es)) (ω : Ω)
    (oracle : List Bool → List Bool × ℕ) (draw : (s : ℕ) → FairBits.Word s) (side : ℕ → Bool)
    (reply : (oracle (g.restrict (keep (hubList g))).bits).1 = g.vertices.map side)
    (lifted : ∀ x, side (label x) = O.run (Block.outsideEdges (SmallSearch.edgeGraph es)
      (fun v => label v ∈ hubList g)) ω x) :
    let n := Fintype.card α
    let s := FairBits.width n.factorial
    let σ := (Fintype.equivFin α).symm.permCongr (PermutationOrder.tapePermutation n s (draw s))
    ∃ order, (run oracle g draw).1 = some (order,Encoded.Input.vertexFields order) ∧
      order.Perm g.vertices ∧
      (SmallSearch.listScore g.edges order : ℝ) = drawScore (SmallSearch.edgeGraph es) O ω σ := by
  classical
  let G := SmallSearch.edgeGraph es
  let n := Fintype.card α
  let s := FairBits.width n.factorial
  let e := Fintype.equivFin α
  let τ := PermutationOrder.tapePermutation n s (draw s)
  let σ := e.symm.permCongr τ
  let base := List.ofFn (e.symm ∘ τ.symm)
  have enc : (PermutationOrder.cappedOrder g.vertices draw).1 = base.map label := by
    rw [hv,PermutationOrder.cappedOrder_value]
    simp [base,τ,e,n,s,List.map_ofFn,Function.comp_def]
  have cover (x : α) : x ∈ base := List.mem_ofFn.mpr ⟨τ (e x),by simp⟩
  have inputCover (x : α) : label x ∈ g.vertices := by
    rw [hv]
    exact List.mem_ofFn.mpr ⟨e x,by simp [e]⟩
  have pbase : (base.map label).Perm g.vertices := by
    rw [hv]
    have h := (Equiv.Perm.ofFn_comp_perm τ.symm (e.symm : Fin n → α)).map label
    simpa [base,List.map_ofFn,Function.comp_def,e,n] using h
  have sorted : base.Pairwise fun x y => rank (σ x) < rank (σ y) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hlt
    simp only [base,List.getElem_ofFn,Function.comp_apply,σ,Equiv.permCongr_apply,
      Equiv.symm_symm,Equiv.apply_symm_apply,rank,e] at *
    have pi : i < n := by simpa [base,n] using hi
    have pj : j < n := by simpa [base,n] using hj
    change (τ (τ.symm ⟨i,pi⟩)).val < (τ (τ.symm ⟨j,pj⟩)).val
    rw [τ.apply_symm_apply,τ.apply_symm_apply]
    exact hlt
  let paint := paintFields (hubList g) (g.edges.filter (keep (hubList g)))
    (g.vertices.map fun v => (v,side v))
  have same : (fun v => label v ∈ hubList g) = fun v => v ∈ hubs G :=
    funext fun v => propext (hub_value g label inj es he hv v)
  have colors : (fun x => ((paint ∘ label) x).1) = color G O ω := by
    funext x
    have hx := hub_value g label inj es he hv x
    have lx := lifted x
    rw [same] at lx
    by_cases h : x ∈ hubs G
    · have t : (SmallRuntime.contains (label x) (hubList g)).1 = true :=
        (SmallRuntime.contains_spec _ _).mpr (hx.mpr h)
      simp only [paint,Function.comp_apply,paintFields,if_pos t,color,tint,if_pos h]
    · have t : ¬(SmallRuntime.contains (label x) (hubList g)).1 = true := fun t =>
        h (hx.mp ((SmallRuntime.contains_spec _ _).mp t))
      have b := busy_value g label inj es he (hubList g) (hubs G)
        (hub_value g label inj es he hv) x h
      by_cases z : (incidences (label x) (g.edges.filter (keep (hubList g)))).1 = 0
      · have nb : ¬busy G (hubs G) x := fun k => b.mpr k z
        simp only [paint,Function.comp_apply,paintFields,if_neg t,if_pos z,color,tint,if_neg h,
          if_neg nb]
      · have yb : busy G (hubs G) x := b.mp z
        simp only [paint,Function.comp_apply,paintFields,if_neg t,if_neg z,color,tint,if_neg h,
          if_pos yb,lookupSide_value _ _ _ (inputCover x),lx,OneCut.side]
        rfl
  refine ⟨_,run_value oracle g draw side reply,?_,?_⟩
  · rw [enc]
    exact (arrange_perm _ _).trans pbase
  · rw [enc]
    change (SmallSearch.listScore g.edges (arrange paint (base.map label)).1 : ℝ) = _
    rw [he,arrange_map,LargeCandidates.listScore_map label inj,
      arrange_score es σ (paint ∘ label) base sorted cover,colors,
      ← LargeCandidates.crossings_eq_cast_score]
    rfl

/-- Average the written score over the seeds and one uniform word. -/
theorem run_approx {α Ω : Type} [DecidableEq α] [Fintype α] [Fintype Ω]
    (g : Encoded.Input) (label : α → ℕ) (inj : Function.Injective label) (es : List (Pair α))
    (he : g.edges = es.map fun e => (label e.1,label e.2))
    (hv : g.vertices = List.ofFn (label ∘ (Fintype.equivFin α).symm))
    (O : Mass.CutOracle (Ω:=Ω) (SmallSearch.edgeGraph es))
    (oracle : Ω → List Bool → List Bool × ℕ)
    (draw : FairBits.Word (FairBits.width (Fintype.card α).factorial) → (s : ℕ) → FairBits.Word s)
    (tape : ∀ w, draw w _ = w) (side : Ω → ℕ → Bool)
    (replies : ∀ ω, (oracle ω (g.restrict (keep (hubList g))).bits).1 = g.vertices.map (side ω))
    (lifted : ∀ ω x, side ω (label x) = O.run (Block.outsideEdges (SmallSearch.edgeGraph es)
      (fun v => label v ∈ hubList g)) ω x)
    (simple : Graph.Simple (SmallSearch.edgeGraph es))
    (T : Test α) (law : Law T) (big : 10^13 ≤ es.length) :
    (11/25 : ℝ) * score (SmallSearch.edgeGraph es) T ≤
      seedMean O (fun ω => (∑ w, resultScore g (run (oracle ω) g (draw w)).1) /
        (2:ℝ)^(FairBits.width (Fintype.card α).factorial)) := by
  classical
  let G := SmallSearch.edgeGraph es
  let n := Fintype.card α
  let s := FairBits.width n.factorial
  have avg (ω : Ω) :
      (∑ w : FairBits.Word s, resultScore g (run (oracle ω) g (draw w)).1)/(2:ℝ)^s =
      fairScore G O ω := by
    unfold fairScore FairBits.cappedMean
    congr 1
    apply Finset.sum_congr rfl
    intro w _
    obtain ⟨order,hr,_,hs⟩ :=
      run_score g label inj es he hv O ω (oracle ω) (draw w) (side ω) (replies ω) (lifted ω)
    rw [hr]
    simp only [resultScore,Option.elim_some,hs,tape,PermutationOrder.tapePermutation]
    change drawScore G O ω
      ((Fintype.equivFin α).symm.permCongr
        (((FairBits.decode (2^s) n.factorial (FairBits.wordIndex s w)).map
          (fun i => shuffleEquiv n (FairBits.choiceIndex n i))).getD (Equiv.refl _))) = _
    cases r : FairBits.decode (2^s) n.factorial (FairBits.wordIndex s w) <;>
      simp [shuffleOn,n]
  change _ ≤ seedMean O (fun ω =>
    (∑ w : FairBits.Word s, resultScore g (run (oracle ω) g (draw w)).1)/(2:ℝ)^s)
  rw [funext avg]
  exact OneCut.large G simple O T law (by simpa using big)

end

/-! ## Step count -/

theorem select_cost {α : Type} (test : α → BitScorer.Pulse) (xs : List α) (B : ℕ)
    (h : ∀ x ∈ xs, (test x).2 ≤ B) : (select test xs).2 ≤ 1+xs.length*(B+2) := by
  induction xs with
  | nil => simp [select]
  | cons x xs ih =>
    have a := h x List.mem_cons_self
    have b := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp [select,Nat.add_mul]
    omega

theorem select_length {α : Type} (test : α → BitScorer.Pulse) (xs : List α) :
    (select test xs).1.length ≤ xs.length := by
  rw [select_value]; exact List.length_filter_le _ _

/-- The sampler, as in the cost of `PermutationOrder.cappedOrder`. -/
def samplerBound (n : ℕ) : ℕ :=
  (n+1)^2*(10*PermutationRuntime.factorialWidth n+4) +
    2*PermutationRuntime.factorialWidth n+16+(n^2+16)+PermutationOrder.orderBound n (n^2+16)+1

/-- One call of the cut solver, one sampled order, and cubic work around them. -/
def oneBound (n L oracleCost : ℕ) : ℕ := oracleCost + samplerBound n + 41000*(L+1)^3

theorem run_cost (oracle : List Bool → List Bool × ℕ) (g : Encoded.Input)
    (draw : (s : ℕ) → FairBits.Word s) (side : ℕ → Bool)
    (reply : (oracle (g.restrict (keep (hubList g))).bits).1 = g.vertices.map side)
    (C : ℕ → ℕ) (mono : Monotone C) (bounded : ∀ bits, (oracle bits).2 ≤ C bits.length) :
    (run oracle g draw).2 ≤ oneBound g.vertices.length g.size (C g.size) := by
  let L := g.size+1
  let n := g.vertices.length
  let m := g.edges.length
  let hs := hubList g
  have one : 1 ≤ L := Nat.succ_pos _
  have hn : n ≤ L := g.counts_le_size.1.trans (Nat.le_succ _)
  have hm : m ≤ L := g.counts_le_size.2.trans (Nat.le_succ _)
  have hh : hs.length ≤ L := by
    refine le_trans ?_ hn
    change (hubFields g.vertices g.edges).1.length ≤ _
    unfold hubFields
    dsimp only
    split <;> exact select_length _ _
  have xlen (x : ℕ) (hx : x ∈ g.vertices) : x.bits.length+1 ≤ L :=
    Nat.succ_le_succ (g.vertex_label_size x hx)
  have L12 : L ≤ L^2 := by simpa using Nat.pow_le_pow_right one (show 1 ≤ 2 by decide)
  have L2 : 1 ≤ L^2 := one.trans L12
  have L23 : L^2 ≤ L^3 := Nat.pow_le_pow_right one (by decide)
  have inc (x : ℕ) (hx : x ∈ g.vertices) (fs : List (ℕ × ℕ)) (hf : fs.length ≤ L) :
      (incidences x fs).2 ≤ 20*L^2 := by
    refine (incidences_cost x fs).trans ?_
    calc
      _ ≤ 1+L*(16*L+3) := by gcongr; exact xlen x hx
      _ ≤ _ := by nlinarith only [L12,L2]
  have degree (x : ℕ) : (incidences x g.edges).1 ≤ 2*L :=
    (incidences_length x g.edges).trans (Nat.mul_le_mul_left 2 hm)
  have c1 : ∀ x ∈ g.vertices, (dominant g.edges x).2 ≤ 76*L^2 := by
    intro x hx
    have a := inc x hx g.edges hm
    have b := degree x
    simp only [dominant]
    change _+_+21*m+3 ≤ _
    omega
  have c2 : ∀ x ∈ g.vertices, (heavy g.edges x).2 ≤ 40026*L^2 := by
    intro x hx
    have a := inc x hx g.edges hm
    have b := degree x
    simp only [heavy]
    change _+_+3*m+3 ≤ _
    omega
  have s1 := select_cost _ g.vertices _ c1
  have s2 := select_cost _ g.vertices _ c2
  have s1' : (select (dominant g.edges) g.vertices).2 ≤ 1+L*(76*L^2+2) :=
    s1.trans (by gcongr)
  have s2' : (select (heavy g.edges) g.vertices).2 ≤ 1+L*(40026*L^2+2) :=
    s2.trans (by gcongr)
  have chub : (hubFields g.vertices g.edges).2 ≤ 40110*L^3 := by
    have t : (hubFields g.vertices g.edges).2 ≤
        (1+L*(76*L^2+2)) + (1+L*(40026*L^2+2)) + 1 := by
      unfold hubFields
      dsimp only
      split
      · change _+_+1 ≤ _; omega
      · change _+1 ≤ _; omega
    refine t.trans ?_
    nlinarith only [one,L12,L23]
  have fields : ∀ e ∈ g.edges, e.1.bits.length+1 ≤ L ∧ e.2.bits.length+1 ≤ L := by
    intro e he
    have t := edge_label_size g e he
    exact ⟨Nat.succ_le_succ t.1,Nat.succ_le_succ t.2⟩
  have crest : (restrictEdges hs g.edges).2 ≤ 24*L^3 := by
    refine (restrictEdges_cost hs g.edges L L hh fields).trans ?_
    calc
      _ ≤ 1+L*(5+2*L*(8*L+1)) := by gcongr
      _ ≤ _ := by nlinarith only [one,L12,L23]
  have cask : (askFields oracle g.vertices g.edges hs).2 ≤ C g.size + 40*L^3 := by
    have vert := emitOrder_bound g.vertices
    have edge := emitEdges_cost (restrictEdges hs g.edges).1
    have size := g.restrict_size (keep hs)
    have size' := size
    change (g.restrict (keep hs)).bits.length ≤ g.size at size
    rw [← query_value] at size
    have rep := reply_cost g.vertices (oracle (query g hs).1).1
    have orc := (bounded (query g hs).1).trans (mono size)
    simp only [query,queryFields,List.length_append] at size
    simp only [query] at rep orc
    simp only [askFields]
    have q : (queryFields g.vertices g.edges hs).2 ≤ 24*L^3+5*L+2 := by
      simp only [queryFields]
      omega
    change _+_+_+2 ≤ _
    change _ ≤ 3*n+1 at rep
    have L13 := L12.trans L23
    omega
  have hrest : (g.edges.filter (keep hs)).length ≤ L := (List.length_filter_le _ _).trans hm
  have cpaint : ∀ x ∈ g.vertices, (paintFields hs (restrictEdges hs g.edges).1
      (g.vertices.map fun v => (v,side v)) x).2 ≤ 45*L^2 := by
    intro x hx
    have a : (SmallRuntime.contains x hs).2 ≤ 1+L*(8*L+1) :=
      (SmallRuntime.contains_cost _ _).trans (by gcongr; exact xlen x hx)
    have b : (lookupSide x (g.vertices.map fun v => (v,side v))).2 ≤ 1+L*(8*L+1) := by
      refine (lookupSide_cost _ _).trans ?_
      rw [List.length_map]
      gcongr
      exact xlen x hx
    have d := inc x hx _ hrest
    rw [← restrictEdges_value] at d
    have e : 1+L*(8*L+1) = 8*L^2+L+1 := by ring
    rw [e] at a b
    simp only [paintFields]
    split_ifs <;> simp only <;> omega
  have a := ask_value oracle g hs side reply
  change (askFields oracle g.vertices g.edges hs).1 = _ at a
  have rnd := PermutationOrder.cappedOrder_cost g.vertices draw
  have perm : (PermutationOrder.cappedOrder g.vertices draw).1.Perm g.vertices := by
    let v : Fin g.vertices.length → ℕ := g.vertices.get
    have hv : List.ofFn v = g.vertices := by simp [v]
    rw [← hv,PermutationOrder.cappedOrder_value]
    exact Equiv.Perm.ofFn_comp_perm _ _
  let paint := paintFields hs (restrictEdges hs g.edges).1 (g.vertices.map fun v => (v,side v))
  have arr := arrange_cost paint (PermutationOrder.cappedOrder g.vertices draw).1 (45*L^2)
    (fun x hx => cpaint x (perm.mem_iff.mp hx))
  rw [perm.length_eq] at arr
  have arr' : (arrange paint (PermutationOrder.cappedOrder g.vertices draw).1).2 ≤ 57*L^3 := by
    refine arr.trans ?_
    calc
      _ ≤ 5+L*(45*L^2+7) := by gcongr
      _ ≤ _ := by nlinarith only [one,L12,L23]
  have out := emitOrder_cost g _ ((arrange_perm paint _).trans perm)
  have L13 := L12.trans L23
  simp only [run,runFields]
  rw [show (hubFields g.vertices g.edges).1 = hs from rfl,a]
  change _+_+_+_+_+_+2 ≤ C g.size + samplerBound n + 41000*L^3
  change _ ≤ samplerBound n at rnd
  have gs : g.size ≤ L := Nat.le_succ _
  dsimp only [paint] at arr' out
  omega

end MRCN.Split.OneCutRuntime
