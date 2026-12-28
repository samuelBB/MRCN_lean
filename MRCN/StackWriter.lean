import MRCN.StackWord
import MRCN.IncidenceBits
import MRCN.StackNumber

/-! Writing the output. The program empties a register of numbers, last
field on top, and leaves their encoding as raw bits on another stack with
the first bit on top. Each output bit costs a bounded number of
transitions. -/
set_option autoImplicit false
namespace MRCN.Machines
open Prog Split.Encoded.Input Incidence.Wiring

variable {K : Type} [DecidableEq K]

/-- Move the reversed payload to the output and count it in ticks. -/
def carryOut (t u o : K) : Prog K Cell Unit :=
  loop (S := Unit) (fun _ => (pop t).bind fun
    | none => ret (.inr ())
    | some x => push o x ;; push u (some true) ;; ret (.inl ())) ()

theorem carryOut_runs {t u o : K} (tu : t ≠ u) (tO : t ≠ o) (uo : u ≠ o) (l : List Cell) (s : Stacks K Cell) (e : s t = l) :
    Runs (carryOut t u o) s () (Function.update (Function.update (Function.update s t []) o (l.reverse ++ s o)) u
      (List.replicate l.length (some true) ++ s u)) (4*l.length + 2) := by
  induction l generalizing s with
  | nil =>
    refine Runs.to (Runs.last (Runs.bind (Runs.none e) (Runs.ret _ _))) rfl ?_ (by simp)
    stk
  | cons x l ih =>
    refine Runs.to (Runs.next (Runs.bind (Runs.some e) (Runs.andThen (Runs.push o x _) (Runs.andThen (Runs.push u (some true) _) (Runs.ret _ _))))
      (ih _ (by simp [tu, tO]))) rfl ?_ (by simp only [List.length_cons]; omega)
    have r : ∀ z : List Cell, List.replicate l.length (some true) ++ some true :: z = List.replicate (l.length+1) (some true) ++ z := by
      intro z; rw [List.replicate_succ']; simp
    simp only [List.length_cons, ← r]
    stk

/-- Finish one field whose payload waits reversed on t. -/
def finish (t u o : K) : Prog K Cell Unit := carryOut t u o ;; push o (some false) ;; pour u o ;; push o (some true)

theorem finish_runs {t u o : K} (tu : t ≠ u) (tO : t ≠ o) (uo : u ≠ o) (f : List Bool) (s : Stacks K Cell)
    (e : s t = (f.map some).reverse) (eu : s u = []) :
    Runs (finish t u o) s () (Function.update (Function.update s t []) o
      ((true :: (List.replicate f.length true ++ false :: f)).map some ++ s o)) (7*f.length + 6) := by
  refine Runs.to ((carryOut_runs tu tO uo _ s e).andThen ((Runs.push o (some false) _).andThen
    ((pour_runs uo (List.replicate f.length (some true)) _ (by simp [uo, eu])).andThen (Runs.push o (some true) _)))) rfl ?_
    (by simp; omega)
  funext k
  by_cases h1 : k = o
  · subst h1; simp [uo.symm]
  · by_cases h2 : k = u
    · subst h2; simp [h1, tu.symm, eu]
    · by_cases h3 : k = t
      · subst h3; simp [h1, h2]
      · simp [h1, h2, h3]

/-- Encode the numbers of register a, which holds the last field on top. -/
def serial (a t u o : K) : Prog K Cell Unit :=
  push o (some false) ;; loop (S := Unit) (fun _ => (pop a).bind fun
    | none => ret (.inr ())
    | some none => finish t u o ;; ret (.inl ())
    | some (some b) => push t (some b) ;; scoop a t ;; finish t u o ;; ret (.inl ())) ()

theorem serial_runs {a t u o : K} (d : [a, t, u, o].Nodup) (l : List ℕ) (s : Stacks K Cell) (ea : s a = row l)
    (et : s t = []) (eu : s u = []) (eo : s o = []) :
    Runs (serial a t u o) s () (Function.update (Function.update s a []) o ((encodeFields l.reverse).map some))
      (7*(encodeFields l.reverse).length + 3) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at d
  obtain ⟨⟨at', au, ao⟩, ⟨tu, tO⟩, uo⟩ := d
  suffices H : ∀ (l xs : List ℕ) (s : Stacks K Cell) (T : ℕ), s a = row l → s t = [] → s u = [] →
      s o = (vertexFields xs).map some → 7*(vertexFields (l.reverse ++ xs)).length + 2 ≤ T + 7*(vertexFields xs).length →
      Runs (loop (S := Unit) (fun _ => (pop a).bind fun
        | none => ret (.inr ())
        | some none => finish t u o ;; ret (.inl ())
        | some (some b) => push t (some b) ;; scoop a t ;; finish t u o ;; ret (.inl ())) ()) s ()
        (Function.update (Function.update s a []) o ((vertexFields (l.reverse ++ xs)).map some)) T by
    have q := H l [] (Function.update s o (some false :: s o)) (7*(vertexFields l.reverse).length + 2) (by simp [ao, ea])
      (by simp [tO, et]) (by simp [uo, eu]) (by simp [eo, vertexFields]) (by simp)
    refine Runs.to (p := serial a t u o) ((Runs.push o (some false) s).andThen q) rfl ?_ (by rw [encodeFields_eq]; omega)
    rw [encodeFields_eq, List.append_nil]
    stk
  intro l
  induction l with
  | nil =>
    intro xs s T ea et eu eo hT
    refine Runs.to (Runs.last (Runs.bind (Runs.none ea) (Runs.ret _ _))) rfl ?_ (by simp at hT; omega)
    rw [List.reverse_nil, List.nil_append, ← eo, ← show s a = [] from ea]; simp
  | cons x l ih =>
    intro xs s T ea et eu eo hT
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at hT ⊢
    have mono : ∀ (zs ys : List ℕ), (vertexFields ys).length ≤ (vertexFields (zs ++ ys)).length := by
      intro zs ys
      induction zs with
      | nil => exact le_rfl
      | cons z zs ih => simp only [List.cons_append, vertexFields, List.length_cons, List.length_append]; omega
    have step : (vertexFields (x :: xs)).length = 2*x.bits.length + 2 + (vertexFields xs).length := by
      simp [vertexFields, natField]; omega
    have big := mono l.reverse (x :: xs)
    have fin : ∀ s1 : Stacks K Cell, s1 a = row l → s1 t = (x.bits.map some).reverse → s1 u = [] → s1 o = s o →
        (∀ k, k ≠ a → k ≠ t → k ≠ u → k ≠ o → s1 k = s k) → ∀ T', T' + (2*x.bits.length + 2) * 7 ≤ T →
        Runs (finish t u o) s1 () (Function.update (Function.update s a (row l)) o ((vertexFields (x :: xs)).map some)) (7*x.bits.length + 6) := by
      intro s1 h1 h2 h3 h4 h5 _ _
      refine Runs.to (finish_runs tu tO uo x.bits s1 h2 h3) rfl ?_ le_rfl
      funext k
      by_cases k1 : k = o
      · subst k1; simp [h4, eo, vertexFields, natField]
      · by_cases k2 : k = t
        · subst k2; simp [k1, Ne.symm at', et]
        · by_cases k3 : k = a
          · subst k3; simp [k1, k2, h1]
          · by_cases k4 : k = u
            · subst k4; simp [k1, k2, k3, h3, eu]
            · simp [k1, k2, k3, h5 k k3 k2 k4 k1]
    have rest := ih (x :: xs) (Function.update (Function.update s a (row l)) o ((vertexFields (x :: xs)).map some))
      (T - 7*(2*x.bits.length + 2)) (by simp [ao]) (by simp [tO, Ne.symm at', et]) (by simp [uo, Ne.symm au, eu]) (by simp) (by omega)
    by_cases x0 : x = 0
    · subst x0
      have f := fin (Function.update s a (row l)) (by simp) (by simp [Ne.symm at', et]) (by simp [Ne.symm au, eu]) (by simp [Ne.symm ao])
        (fun k k1 _ _ _ => by simp [k1]) 0 (by simp at step ⊢; omega)
      refine Runs.to (Runs.next (Runs.bind (Runs.some (a := none) (l := row l) (by simpa [row] using ea)) (f.andThen (Runs.ret _ _))) rest) rfl ?_
        (by simp at step ⊢; omega)
      stk
    · obtain ⟨b, f, hb⟩ : ∃ b f, x.bits = b :: f := ⟨_, _, bits_pos x0⟩
      have hl : x.bits.length = f.length + 1 := by rw [hb]; rfl
      have sc := scoop_runs (a := a) (t := t) at' f (row l) (Function.update (Function.update s a (f.map some ++ none :: row l)) t (some b :: s t))
        (by simp [at'])
      have pu : Runs (push t (some b)) (Function.update s a (f.map some ++ none :: row l)) ()
          (Function.update (Function.update s a (f.map some ++ none :: row l)) t (some b :: s t)) 1 :=
        (Runs.push t (some b) _).to rfl (by simp [Ne.symm at']) le_rfl
      have g := fin _ (by simp [at'] : (Function.update (Function.update (Function.update (Function.update s a (f.map some ++ none :: row l)) t
          (some b :: s t)) a (row l)) t ((f.map some).reverse ++ (Function.update (Function.update s a (f.map some ++ none :: row l)) t (some b :: s t)) t)) a = row l)
        (by simp [hb, et]) (by simp [Ne.symm tu, Ne.symm au, eu]) (by simp [Ne.symm tO, Ne.symm ao])
        (fun k k1 k2 _ _ => by simp [k1, k2]) 0 (by omega)
      refine Runs.to (Runs.next (Runs.bind (Runs.some (a := some b) (l := f.map some ++ none :: row l) (by simp [ea, row, hb]))
        (pu.andThen (sc.andThen (g.andThen (Runs.ret _ _))))) rest) rfl ?_ (by omega)
      stk

end MRCN.Machines
