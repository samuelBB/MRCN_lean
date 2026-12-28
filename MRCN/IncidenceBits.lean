import MRCN.IncidenceWiring
import MRCN.InputParser

/-! Explicit binary fields for the wiring source, signed list, and weighted output. -/
set_option autoImplicit false
namespace MRCN.Incidence.Wiring
open Arrangement Arrangement.Sweep Arrangement.Sweep.Raw
open Compute Split.Encoded

/-- Build the suffix first. The fold does not keep a stack frame per field. -/
def encodeFields (xs : List ℕ) : List Bool :=
  xs.reverse.foldl (fun tail x => true :: (Split.Encoded.Input.natField x ++ tail)) [false]

theorem encodeFields_eq (xs : List ℕ) :
    encodeFields xs = Split.Encoded.Input.vertexFields xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold encodeFields at *
    rw [List.reverse_cons,List.foldl_append,ih]
    rfl

/-- An initial rank for each wire followed by the adjacent-swap indices. -/
def diagramBits {n : ℕ} (D : Diagram n) : List Bool :=
  encodeFields (n :: (ranks D.initial ++ D.word.map Subtype.val))

def pack {X : Type} (f : X → ℕ × ℕ × ℕ) (xs : List X) : List ℕ :=
  xs.flatMap fun x => [(f x).1,(f x).2.1,(f x).2.2]

def signCode (s : ℕ × ℕ × Bool) := (s.1,s.2.1,s.2.2.toNat)

def sourceBits (d : Compute.Input) : List Bool :=
  encodeFields (d.lines :: d.witnesses :: pack signCode d.signs)

def outputBits (o : Output) : List Bool :=
  encodeFields (o.vertices :: o.twiceCutoff :: pack id o.edges)

theorem fields_injective : Function.Injective encodeFields := by
  rw [show encodeFields = Split.Encoded.Input.vertexFields from funext encodeFields_eq]
  let decode (bits : List Bool) :=
    (Split.InputParser.records Split.InputParser.readField bits bits).1
  have parse (xs : List ℕ) : decode (Split.Encoded.Input.vertexFields xs) =
      some (xs.map Nat.bits,[]) := by
    simpa [decode] using (Split.InputParser.vertices_value xs [] _
      (Split.Encoded.Input.vertexFields_length xs)).1
  intro xs ys h
  have e := congrArg decode h
  rw [parse,parse] at e
  exact List.map_injective_iff.mpr Split.ScorerRuntime.bits_injective
    (Prod.mk.inj (Option.some.inj e)).1

theorem pack_injective {X : Type} {f : X → ℕ × ℕ × ℕ} (hf : Function.Injective f) :
    Function.Injective (pack f) := by
  intro xs
  induction xs with
  | nil => rintro (_ | ⟨x,xs⟩) h <;> simp [pack] at *
  | cons x xs ih =>
    rintro (_ | ⟨y,ys⟩) h
    · simp [pack] at h
    simp only [pack,List.flatMap_cons,List.cons_append,List.nil_append,List.cons.injEq] at h
    exact congrArg₂ List.cons (hf (Prod.ext h.1 (Prod.ext h.2.1 h.2.2.1))) (ih h.2.2.2)

theorem outputBits_injective : Function.Injective outputBits := by
  rintro ⟨v,es,k⟩ ⟨v',es',k'⟩ h
  have e := fields_injective h
  simp only [List.cons.injEq] at e
  obtain ⟨rfl,rfl,he⟩ := e
  rw [pack_injective Function.injective_id he]

theorem sourceBits_injective : Function.Injective sourceBits := by
  have hf : Function.Injective signCode := by
    rintro ⟨i,v,b⟩ ⟨j,w,c⟩ h
    cases b <;> cases c <;> simp [signCode] at h ⊢ <;> exact h
  rintro ⟨n,p,s⟩ ⟨n',p',s'⟩ h
  have e := fields_injective h
  simp only [List.cons.injEq] at e
  obtain ⟨rfl,rfl,he⟩ := e
  rw [pack_injective hf he]

theorem pack_length {X : Type} (f : X → ℕ × ℕ × ℕ) (xs : List X) :
    (pack f xs).length = xs.length * 3 := by
  simp [pack,List.length_flatMap,List.map_const',smul_eq_mul]

theorem packed_size {X : Type} (f : X → ℕ × ℕ × ℕ) (xs : List X) (u v k : ℕ)
    (hu : u < 2^k) (hv : v < 2^k)
    (small : ∀ x ∈ xs, (f x).1 < 2^k ∧ (f x).2.1 < 2^k ∧ (f x).2.2 < 2^k) :
    (encodeFields (u :: v :: pack f xs)).length ≤
      (xs.length * 3 + 2) * (2*k+2) + 1 := by
  rw [encodeFields_eq,← pack_length f xs]
  apply Serial.vertexFields_le k
  intro y hy
  simp only [List.mem_cons,pack,List.mem_flatMap,List.not_mem_nil,or_false] at hy
  rcases hy with rfl | rfl | ⟨x,hx,rfl | rfl | rfl⟩
  · exact hu
  · exact hv
  · exact (small x hx).1
  · exact (small x hx).2.1
  · exact (small x hx).2.2

variable {n : ℕ} (D : Diagram n)

theorem diagramBits_injective : Function.Injective (@diagramBits n) := by
  rintro ⟨σ,xs,hx,rx⟩ ⟨τ,ys,hy,ry⟩ h
  have e := (List.cons.inj (fields_injective h)).2
  change ranks σ ++ xs.map Subtype.val = ranks τ ++ ys.map Subtype.val at e
  have hs := congrArg (List.take n) e
  have hw := congrArg (List.drop n) e
  have cut (ρ : Fin n ≃ Fin n) (zs : List ℕ) :
      (ranks ρ ++ zs).take n = ranks ρ ∧ (ranks ρ ++ zs).drop n = zs := by
    have splitAt (xs : List ℕ) : (xs ++ zs).take xs.length = xs ∧ (xs ++ zs).drop xs.length = zs := by simp
    simpa only [ranks_length] using splitAt (ranks ρ)
  rw [(cut σ _).1,(cut τ _).1] at hs
  rw [(cut σ _).2,(cut τ _).2] at hw
  have he : σ = τ := by
    apply Equiv.ext
    intro i
    exact Fin.ext (congrFun (List.ofFn_injective hs) i)
  have ew : xs = ys := List.map_injective_iff.mpr Subtype.val_injective hw
  subst τ
  subst ys
  rfl

theorem diagram_lower : n ≤ (diagramBits D).length := by
  rw [diagramBits,encodeFields_eq]
  refine le_trans ?_ (Split.Encoded.Input.vertexFields_length _)
  simp [ranks_length]; omega

theorem diagram_upper (k : ℕ) (small : n < 2^k) :
    (diagramBits D).length ≤ count n * (2*k+2) + 1 := by
  have len : (n :: (ranks D.initial ++ D.word.map Subtype.val)).length = count n := by
    simp [count,ranks_length,D.length]; omega
  rw [diagramBits,encodeFields_eq,← len]
  apply Serial.vertexFields_le k
  intro x h
  simp only [List.mem_cons,List.mem_append,ranks,List.mem_ofFn,List.mem_map] at h
  rcases h with rfl | ⟨i,rfl⟩ | ⟨p,_,rfl⟩
  · exact small
  · exact (D.initial i).isLt.trans small
  · have := p.property
    omega

end MRCN.Incidence.Wiring
