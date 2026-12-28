import MRCN.Transfer
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace MRCN.Template
open Slots Bypass Cells Record Source
open scoped Classical
variable {h : ℕ} (B : Bank (capacity h)) (p : Plan h)

def original := pull B.A (B.pick ∘ (@full h)) (forward B)
def spec := data (original B)
def reversal (i : Line h) := decide ((lineAt B full i).val B.P < 0)
def dense := rows (spec B) h (reversal B)
def light := Weighted.table (spec B)

theorem strict_copy {a b : ℝ} (ne : a ≠ 0) (eq : bits a = bits b) :
    Strict (decide (0 < a)) b := by
  have u := congrArg Prod.fst eq
  have v := congrArg Prod.snd eq
  rcases ne.lt_or_gt with e|e
  · simp [bits,e,e.not_gt] at v
    simpa [Strict,e.not_gt] using v
  · simp [bits,e] at u
    simpa [Strict,e] using u

theorem raw {g : ℕ → Bool} (s : Retains B p g) (i : Line h) (keep : omitRow g i = false)
    (v : Lab h) (hv : v ∈ (spec B).used i) :
    Strict ((spec B).pos i v) ((lineAt B p i).val (pointAt B p v)) := by
  obtain ⟨m,ne⟩ := Finset.mem_filter.mp hv
  change (form (original B) i).val (point (original B) v) ≠ 0 at ne
  change Strict (decide (0 < (form (original B) i).val (point (original B) v))) _
  unfold original at ne ⊢
  rw [pull_form,pull_point] at ne ⊢
  exact strict_copy ne (transfer B p s keep m)

def orient (P : Pt) (f : Form) := scale (if f.val P < 0 then -1 else 1) f
def normal (i : Line h) := orient B.P (lineAt B p i)
def withPoles (v : Lab h) :=
  if v = (spec B).p then B.P else if v = (spec B).m then B.M else pointAt B p v

theorem poles_fixed (i : Line h) :
    0 < (normal B p i).val B.P ∧ (normal B p i).val B.M < 0 := by
  have a : (lineAt B p i).val B.P * (lineAt B p i).val B.M < 0 := B.poles _
  rcases diffSide a with ⟨u,v⟩|⟨u,v⟩
  · simp [normal,orient,scaled,u.not_gt,u,v]
  · simp [normal,orient,scaled,u,v]

theorem normal_eq (i : Line h) :
    normal B p i = scale (if reversal B i then -1 else 1) (lineAt B p i) := by
  have e := congrArg Prod.snd (poleBits B p i)
  change reversal B i = decide ((lineAt B p i).val B.P < 0) at e
  simp [normal,orient,e]

theorem both_rows {g : ℕ → Bool} (s : Retains B p g) (i : Line h)
    (keep : omitRow g i = false) :
    Realized (light B i) (pointAt B p) (lineAt B p i) ∧
    Realized (dense B i) (withPoles B p) (normal B p i) := by
  refine ⟨raw B p s i keep,?_⟩
  intro v hv
  simp only [dense,rows,Finset.mem_insert] at hv
  rcases hv with rfl|rfl|hv
  · simpa [dense,rows,withPoles] using (poles_fixed B p i).1
  · simpa [dense,rows,withPoles,(spec B).ne.symm] using (poles_fixed B p i).2
  · obtain ⟨ep,em⟩ := away (spec B) hv
    simpa only [dense,rows,normal_eq,withPoles,if_neg ep,if_neg em,scaled,Strict] using
      undo (reversal B i) (raw B p s i keep v hv)
end MRCN.Template
