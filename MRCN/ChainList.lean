import MRCN.ChainBuild

/-! # Executable connection step on numbered edge lists

`Chain.State.run` chooses edges from a schedule obtained by classical
enumeration. Here the same process runs on numbers and lists, with a
marking search for the reachable vertices. `run_tracks` shows that each list
run follows the abstract run, for every schedule without repetitions. -/
set_option autoImplicit false
namespace MRCN.Split.Chain.Lists
open Finset Band

abbrev Edge := ℕ × ℕ
def on (S : List Bool) (x : ℕ) : Bool := S.getD x false

/-- Mark both ends of an edge that has a marked end. -/
def touch (S : List Bool) (e : Edge) : List Bool :=
  if on S e.1 || on S e.2 then (S.set e.1 true).set e.2 true else S
def sweep (es : List Edge) (S : List Bool) : List Bool := es.foldl touch S
def sweeps (es : List Edge) : ℕ → List Bool → List Bool
  | 0, S => S
  | k+1, S => sweep es (sweeps es k S)
def marks (n : ℕ) (es : List Edge) (p : ℕ) : List Bool :=
  sweeps es n ((List.replicate n false).set p true)

theorem on_set (S : List Bool) (x y : ℕ) :
    on (S.set x true) y = true ↔ on S y = true ∨ (x = y ∧ x < S.length) := by
  unfold on
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases e : x = y
  · subst e
    by_cases h : x < S.length
    · simp [h]
    · simp [h]
  · simp [e]

theorem touch_length (S : List Bool) (e : Edge) : (touch S e).length = S.length := by
  unfold touch; split <;> simp

theorem sweep_length (es : List Edge) (S : List Bool) : (sweep es S).length = S.length := by
  unfold sweep
  induction es generalizing S with
  | nil => rfl
  | cons e es ih => rw [List.foldl_cons, ih, touch_length]

theorem sweeps_length (es : List Edge) (k : ℕ) (S : List Bool) : (sweeps es k S).length = S.length := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sweeps, sweep_length, ih]

theorem touch_mono (S : List Bool) (e : Edge) (x : ℕ) (h : on S x = true) : on (touch S e) x = true := by
  unfold touch; split
  · exact (on_set _ _ _).mpr (.inl ((on_set _ _ _).mpr (.inl h)))
  · exact h

theorem sweep_mono (es : List Edge) (S : List Bool) (x : ℕ) (h : on S x = true) : on (sweep es S) x = true := by
  unfold sweep
  induction es generalizing S with
  | nil => exact h
  | cons e es ih => exact ih _ (touch_mono S e x h)

theorem sweep_ends (es : List Edge) (S : List Bool) (e : Edge) (m : e ∈ es)
    (a : e.1 < S.length) (b : e.2 < S.length) (h : on S e.1 = true ∨ on S e.2 = true) :
    on (sweep es S) e.1 = true ∧ on (sweep es S) e.2 = true := by
  induction es generalizing S with
  | nil => simp at m
  | cons f es ih =>
    rcases List.mem_cons.mp m with rfl | m
    · have t : on (touch S e) e.1 = true ∧ on (touch S e) e.2 = true := by
        have c : (on S e.1 || on S e.2) = true := by simpa using h
        rw [touch, if_pos c]
        exact ⟨(on_set _ _ _).mpr (.inl ((on_set _ _ _).mpr (.inr ⟨rfl, a⟩))),
          (on_set _ _ _).mpr (.inr ⟨rfl, by simpa using b⟩)⟩
      exact ⟨sweep_mono es _ _ t.1, sweep_mono es _ _ t.2⟩
    · exact ih (touch S f) m (by rwa [touch_length]) (by rwa [touch_length])
        (h.imp (touch_mono S f _) (touch_mono S f _))

/-- Marks stay inside every set closed under the edges. -/
theorem sweep_inside (P : ℕ → Prop) (es : List Edge) (c : ∀ e ∈ es, P e.1 ↔ P e.2) (S : List Bool)
    (h : ∀ x, on S x = true → P x) : ∀ x, on (sweep es S) x = true → P x := by
  unfold sweep
  induction es generalizing S with
  | nil => exact h
  | cons e es ih =>
    refine ih (fun f hf => c f (List.mem_cons_of_mem _ hf)) (touch S e) fun x hx => ?_
    unfold touch at hx
    split at hx
    · rename_i t
      have k := c e (List.mem_cons_self ..)
      have t' : on S e.1 = true ∨ on S e.2 = true := by simpa using t
      have both : P e.1 ∧ P e.2 := t'.elim (fun u => ⟨h _ u, k.mp (h _ u)⟩) fun u => ⟨k.mpr (h _ u), h _ u⟩
      rcases (on_set _ _ _).mp hx with hx | ⟨rfl, -⟩
      · rcases (on_set _ _ _).mp hx with hx | ⟨rfl, -⟩
        · exact h x hx
        · exact both.1
      · exact both.2
    · exact h x hx

/-! ## Numbered states -/

/-- Vertex count, edges in schedule order, and the two active vertices. -/
structure Net where
  n : ℕ
  es : List Edge
  p : ℕ
  q : ℕ

def Net.find (N : Net) : Option ℕ := N.es.findIdx? fun e => !on (marks N.n N.es N.p) e.1
def Net.step (N : Net) (i : ℕ) : Net where
  n := N.n + 2
  es := (N.q, N.n) :: (N.es.set i ((N.es.getD i (0, 0)).1, N.n) ++
    [(N.n, N.n+1), (N.n+1, (N.es.getD i (0, 0)).2)])
  p := N.p
  q := N.n + 1
def Net.run : ℕ → Net → Net
  | 0, N => N
  | k+1, N => match N.find with
    | some i => run k (N.step i)
    | none => N

noncomputable section
open scoped Classical

def pair {X : Type} (f : X → ℕ) (e : Pair X) : Edge := (f e.1, f e.2)

/-- A numbering of an abstract state by a list state. -/
structure Tracks (A : State) (N : Net) where
  f : A.X → ℕ
  inj : Function.Injective f
  lt : ∀ x, f x < N.n
  card : Fintype.card A.X = N.n
  nodup : A.schedule.Nodup
  edges : N.es = A.schedule.map fun i => pair f (A.edges i)
  p : f A.p = N.p
  q : f A.q = N.q

variable {A : State} {N : Net} (T : Tracks A N)
include T

theorem marks_iff (x : A.X) : on (marks N.n N.es N.p) (T.f x) = true ↔ Same A.edges A.p x := by
  let S0 := (List.replicate N.n false).set N.p true
  have len (k : ℕ) : (sweeps N.es k S0).length = N.n := by rw [sweeps_length]; simp [S0]
  constructor
  · intro h
    let P : ℕ → Prop := fun y => ∃ x, T.f x = y ∧ Same A.edges A.p x
    have c : ∀ e ∈ N.es, P e.1 ↔ P e.2 := by
      intro e he
      rw [T.edges] at he
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp he
      have s := same_closed A.edges A.p i
      constructor
      · rintro ⟨x, hx, sx⟩
        have := T.inj hx; subst this
        exact ⟨_, rfl, s.mp sx⟩
      · rintro ⟨x, hx, sx⟩
        have := T.inj hx; subst this
        exact ⟨_, rfl, s.mpr sx⟩
    have all (k : ℕ) : ∀ y, on (sweeps N.es k S0) y = true → P y := by
      induction k with
      | zero =>
        intro y hy
        rcases (on_set _ _ _).mp hy with hy | ⟨rfl, -⟩
        · simp [on, List.getD_eq_getElem?_getD, List.getElem?_replicate] at hy
          split at hy <;> simp at hy
        · exact ⟨A.p, T.p, same_refl _ _⟩
      | succ k ih => exact sweep_inside P N.es c _ ih
    obtain ⟨y, hy, s⟩ := all N.n _ h
    rwa [T.inj hy] at s
  · intro h
    have all (k : ℕ) : ∀ x ∈ flood A.edges A.p k, on (sweeps N.es k S0) (T.f x) = true := by
      induction k with
      | zero =>
        intro x hx
        simp only [flood, mem_singleton] at hx
        subst hx
        refine (on_set _ _ _).mpr (.inr ⟨T.p.symm, ?_⟩)
        simpa [T.p] using T.lt A.p
      | succ k ih =>
        intro x hx
        rcases mem_union.mp hx with hx | hx
        · exact sweep_mono _ _ _ (ih x hx)
        · obtain ⟨i, -, hi⟩ := mem_biUnion.mp hx
          split at hi
          · rename_i t
            have m : pair T.f (A.edges i) ∈ N.es := by
              rw [T.edges]; exact List.mem_map.mpr ⟨i, A.covers i, rfl⟩
            have e := sweep_ends N.es (sweeps N.es k S0) _ m (by rw [len]; exact T.lt _)
              (by rw [len]; exact T.lt _) (t.imp (ih _) (ih _))
            simp only [mem_insert, mem_singleton] at hi
            rcases hi with rfl | rfl
            · exact e.1
            · exact e.2
          · simp at hi
    refine all N.n x ?_
    rw [← T.card]
    exact (reachable A.edges A.p x).mpr h

theorem find_none : N.find = none ↔ search A.edges A.p A.schedule = none := by
  unfold Net.find search
  rw [List.findIdx?_eq_none_iff, List.find?_eq_none, T.edges]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun i _ => ?_
  have m := marks_iff T (A.edges i).1
  rw [T.edges] at m
  simp only [pair, reachable, decide_eq_true_eq, not_not, Bool.not_eq_false', ← m]

theorem find_some {i : ℕ} (h : N.find = some i) :
    ∃ hi : i < A.schedule.length, search A.edges A.p A.schedule = some A.schedule[i] := by
  unfold Net.find at h
  rw [T.edges, List.findIdx?_map] at h
  obtain ⟨hi, a, b⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  have m (j : A.E) := marks_iff T (A.edges j).1
  rw [T.edges] at m
  refine ⟨hi, List.find?_eq_some_iff_getElem.mpr ⟨?_, i, hi, rfl, fun j hj => ?_⟩⟩
  · simpa [pair, reachable, ← m] using a
  · simpa [pair, reachable, ← m] using b j hj

/-- One list step follows one abstract step. -/
def step_tracks {i : ℕ} (hi : i < A.schedule.length) : Tracks (A.step A.schedule[i]) (N.step i) where
  f := Sum.elim T.f fun b => if b then N.n+1 else N.n
  inj := by
    rintro (x|(_|_)) (y|(_|_)) h <;> simp at h ⊢
    · exact congrArg Sum.inl (T.inj h)
    · have := T.lt x; omega
    · have := T.lt x; omega
    · have := T.lt y; omega
    · have := T.lt y; omega
  lt := by
    rintro (x|(_|_)) <;> simp [Net.step]
    have := T.lt x; omega
  card := by simp [State.step, Net.step, Fintype.card_sum, T.card]
  nodup := by
    have := T.nodup
    simp [State.step, List.nodup_append, List.nodup_map_iff_inj_on, this]
  edges := by
    have g : N.es.getD i (0, 0) = pair T.f (A.edges A.schedule[i]) := by
      simp [T.edges, List.getD_eq_getElem?_getD, hi]
    simp only [Net.step, g, State.step, List.map_cons, List.map_append, List.map_map, List.map_nil]
    congr 1
    · simp [pair, grow, link, T.q, L]
    congr 1
    · apply List.ext_getElem
      · simp [T.edges]
      · intro j h1 h2
        have hj : j < A.schedule.length := by simpa using h2
        rw [List.getElem_set]
        by_cases e : i = j
        · subst e
          simp [pair, grow, link, path, L]
        · have ne : A.schedule[j] ≠ A.schedule[i] := fun h => e ((T.nodup.getElem_inj_iff).mp h).symm
          simp [e, ne, pair, grow, link, path, lift, T.edges]
  p := T.p
  q := by simp [State.step, Net.step, R]

/-- The executable run follows the abstract run. -/
theorem run_tracks (k : ℕ) : Nonempty (Tracks (State.run k A) (N.run k)) := by
  induction k generalizing A N with
  | zero => exact ⟨T⟩
  | succ k ih =>
    rw [State.run, Net.run]
    cases h : N.find with
    | none => rw [(find_none T).mp h]; exact ⟨T⟩
    | some i =>
      obtain ⟨hi, e⟩ := find_some T h
      rw [e]
      exact ih (step_tracks T hi)
end
end MRCN.Split.Chain.Lists
