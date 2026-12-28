import MRCN.IncidenceCharge

/-! One forward pass over indexed uses per query. The state remembers
whether a match preceded the query and saves just the next matching ID.
No recursive lookup, fiber list or rank computation in the pass. -/
set_option autoImplicit false
namespace MRCN.Incidence.Compute

inductive Cursor where
  | seek (first : Bool)
  | found (first : Bool)
  | done (first : Bool) (next : ℕ)

namespace Cursor

def hit (i : ℕ) : Cursor → ℕ → Cursor
  | seek first,j => if j = i then found first else seek false
  | found first,j => done first j
  | done first k,_ => done first k

def answer : Cursor → Bool × Option ℕ
  | seek first | found first => (first,none)
  | done first j => (first,some j)

private theorem finished (i : ℕ) (b : Bool) (k : ℕ) (xs : List ℕ) :
    xs.foldl (hit i) (done b k) = done b k := by
  induction xs <;> simp_all [hit]

private theorem suffix (i : ℕ) (b : Bool) (xs : List ℕ) :
    (xs.foldl (hit i) (found b)).answer = (b,xs[0]?) := by
  cases xs <;> simp [hit,finished,answer]

theorem seek_spec (i : ℕ) (ids : List ℕ) (b : Bool) (h : i ∈ ids) :
    (ids.foldl (hit i) (seek b)).answer =
      (b && (ids.idxOf i == 0),ids[ids.idxOf i+1]?) := by
  induction ids generalizing b with
  | nil => simp at h
  | cons j ids ih =>
    by_cases e : j = i
    · subst j
      simp [hit,suffix]
    · have t := ih false ((List.mem_cons.mp h).resolve_left (Ne.symm e))
      simp [hit,e,t,List.idxOf_cons_ne ids e]

end Cursor

/-- Three units per record for reading, comparing and updating the
state, one for the terminal visit. The indexed list is shared. -/
def query (x i : ℕ) (t : List (ℕ × ℕ)) : (Bool × Option ℕ) × ℕ :=
  let p := t.foldl (fun (s,c) (y,j) =>
    (if y == x then Cursor.hit i s j else s,c+3)) (Cursor.seek true,0)
  (p.1.answer,p.2+1)

private theorem scan_fold (x i : ℕ) (t : List (ℕ × ℕ)) (s : Cursor) (c : ℕ) :
    t.foldl (fun (a,k) (y,j) => (if y == x then Cursor.hit i a j else a,k+3)) (s,c) =
    ((((t.filter (fun p => p.1 == x)).map Prod.snd).foldl (Cursor.hit i) s),c+3*t.length) := by
  induction t generalizing s c with
  | nil => simp
  | cons p t ih =>
    obtain ⟨y,j⟩ := p
    rw [List.foldl_cons,ih]
    by_cases h : y = x <;> simp [h] <;> omega

theorem query_cost (x i : ℕ) (t : List (ℕ × ℕ)) :
    (query x i t).2 = 3*t.length+1 := by
  simp only [query,scan_fold,zero_add]

theorem indexed_fiber (xs : List ℕ) (x : ℕ) :
    (xs.zipIdx.filter fun p => p.1 == x).map Prod.snd = fiber xs x := by
  rw [fiber,List.range_eq_range',← List.zipIdx_map_snd,List.filter_map]
  apply congrArg (List.map Prod.snd)
  apply List.filter_congr
  rintro ⟨y,j⟩ h
  have a := List.mk_mem_zipIdx_iff_getElem?.mp h
  simp [a]

theorem query_value (xs : List ℕ) {x i : ℕ} (h : xs[i]? = some x) :
    (query x i xs.zipIdx).1 = neighbors xs x i := by
  simp only [query,scan_fold,indexed_fiber,neighbors,
    Cursor.seek_spec i (fiber xs x) true ((mem_fiber xs x i).mpr h), Bool.true_and]

end MRCN.Incidence.Compute
