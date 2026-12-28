"""Two presentations of the same bipartite incidence data, checked in Lean."""
from pathlib import Path
from itertools import permutations
import json
p=['+'*8,'-'*8]+json.load(open('scripts/data.json'))['patterns']
o=[];w=o.append
w('''import MRCN.Residual
import MRCN.Obstruction

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
noncomputable section
open Finset
namespace MRCN.Example

abbrev I := Fin 8
abbrev V := Fin 12
abbrev Port := I × Bool × Bool
''')
def fn(name,rt,rng,vals):
 w(f'def {name} (i : {rng}) : {rt} := match i.val with')
 for i,v in enumerate(vals):w(f'  | {i if i!=len(vals)-1 else "_"} => '+'{'+', '.join(v)+'}')
 w('')
fn('used','Finset V','I',[[str(u) for u in range(12) if p[u][i]!='.']for i in range(8)])
fn('positive','Finset V','I',[[str(u) for u in range(12) if p[u][i]=='+']for i in range(8)])
fn('nbr','Finset Port','V',[[f'({i},{str(v=="+").lower()},{b})'for i,v in enumerate(t) if v!='.' for b in ['true','false']] for t in p])
w('''def pol (i : I) (v : V) : Bool := decide (v ∈ positive i)

theorem presentation : ∀ (v : V) (i : I) (s a : Bool),
    ((i,s,a) ∈ nbr v ↔ v ∈ used i ∧ pol i v = s) := by decide +kernel

theorem gross_count : gross nbr = 27904 := by decide +kernel
theorem excluded_count : excluded nbr = 2012 := by decide +kernel
theorem pm_count : pmCap nbr 0 1 = 92 := by decide +kernel
theorem num_readers : (∑ i, (used i).card) = 62 := by decide +kernel
theorem bounded : ∀ i, (used i).card ≤ 10 := by decide +kernel

structure Placement where
  a : I → Ix 70 → Pt
  b : I → Ix 70 → Pt
  z : V → Pt

variable (d : Placement)
def rows (i : I) : Row V := ⟨70,d.a i,d.b i,used i,pol i⟩
def ports (u : Port) : Pt :=
  if u.2.2 then d.a u.1 (.inl u.2.1) else d.b u.1 (.inl u.2.1)

/-- Complete pair count in the partition used by §§4–5. -/
def count := controlled (rows d) d.z 0 1 + residualGrouped (ports d) nbr d.z 0 1

theorem valid (i : I) : Valid (rows d i) 0 1 := by
  change (0 : V) ∈ used i ∧ (1 : V) ∈ used i ∧ pol i 0 = true ∧ pol i 1 = false
  exact (by decide +kernel : ∀ i, (0 : V) ∈ used i ∧ (1 : V) ∈ used i ∧
    pol i 0 = true ∧ pol i 1 = false) i

theorem noRealization : ¬Realizes (rows d) d.z := by
  rintro ⟨F, h⟩
  have hs (i : I) (v : V) (t : Bool) (hu : v ∈ used i) (he : pol i v = t) :
      if t then 0 < (F i).val (d.z v) else (F i).val (d.z v) < 0 := by
    subst t; exact h i v hu
  let W := fun i : Fin 10 => d.z ⟨i.val + 2,by omega⟩
  apply Obstruction.sparse_obstruction F W (d.z 0) (d.z 1)
  · exact fun i => hs i 0 true (valid d i).1 (valid d i).2.2.1
  · exact fun i => hs i 1 false (valid d i).2.1 (valid d i).2.2.2
  · constructor''')
for a,u in enumerate(p[2:]):
 for i,v in enumerate(u):
  if v!='.':w(f'    · exact hs {i} {a+2} {str(v=="+").lower()} (by decide) (by decide)')
w('''\ntheorem fits : Fits (rows d) := by
  intro i j _
  change 2*((used i).card:ℝ)/q 70 + 2*((used j).card:ℝ)/q 70 ≤ 1
  have hi : ((used i).card:ℝ) ≤ 10 := by exact_mod_cast bounded i
  have hj : ((used j).card:ℝ) ≤ 10 := by exact_mod_cast bounded j
  norm_num [q]; linarith

theorem maxReader : residualGrouped (ports d) nbr d.z 0 1 ≤ 6565 := by
  have h := grouped_cap (ports d) nbr d.z 0 1
  rw [gross_count,excluded_count,pm_count] at h
  norm_num at h; linarith

end MRCN.Example''')
Path('MRCN/Example.lean').write_text('\n'.join(o)+'\n')
