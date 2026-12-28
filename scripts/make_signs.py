"""Emit the finite sign table, with check definitions in separately written Lean."""
import json
from pathlib import Path
D=json.loads(Path('scripts/data.json').read_text())
neg=' ||\n    '.join('k == '+v for v in D['negative_triples'])
cells=['+'*8,'-'*8]+D['extensions']
S="""import MRCN.Example
set_option autoImplicit false
namespace MRCN.Table

/-- Negative increasing triples, indexed from 0 through 8. -/
def neg (k : ℕ) : Bool :=
    """+neg+"""

/-- A 1 bit represents +. The low bit is column 0 (infinity). -/
def bits (v : ℕ) : ℕ := match v with
"""
for i,s in enumerate(cells):
 S+=f'  | {i} => {sum((c=="+")*2**k for k,c in enumerate("+"+s))} -- +{s}\n'
S+='  | _ => 0\nend MRCN.Table\n'
Path('MRCN/SignData.lean').write_text(S)
