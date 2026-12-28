"""Generate explicit proof terms, not oracle results. Run from project root."""
import json,itertools as it
from pathlib import Path
from certificate import CERT
data=json.loads(Path("scripts/data.json").read_text())
p=data['patterns']; N=set(data['negative_triples'])
L=range(1,9)
lines=[]
w=lines.append
w('''import MRCN.Affine

/- Generated proof of the straight-line half of Lemma 5.6. The generator
   chooses witnesses and a chain of inequalities, but proves every comparison.
   Rows in the paper are 1..8; witness indices are 0..9. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
namespace MRCN.Obstruction
''')
for u in p:w('-- '+u)
entries=[(a,i,u[i-1]) for a,u in enumerate(p) for i in L if u[i-1]!='.']
def e(a,i):return f'h.s{a}{i}'
def pair(a,i,j):return f'(lt_trans {e(a,i)} {e(a,j)})'
w('\nstructure Table (F : Fin 8 → Form) (W : Fin 10 → Pt) : Prop where')
for a,i,v in entries:
 t=f'(F {i-1}).val (W {a})'
 w(f'  s{a}{i} : '+('0 < '+t if v=='+' else t+' < 0'))
w('\nstructure Signs (m b x y : Vec) : Prop where')
for a,i,v in entries:
 t=f'm {i} * x {a} + b {i}'
 w(f'  s{a}{i} : '+(t+f' < y {a}' if v=='+' else f'y {a} < '+t))
w('''\nprivate theorem reflected {m b x y : Vec} (h : Signs m b x y) :
    Signs (fun i => -m i) b (fun a => -x a) y := by
  constructor <;> simp only [neg_mul_neg] <;> first''')
for a,i,v in entries:w('    | exact h.s'+str(a)+str(i))
w('''\nprivate theorem contradictionOrdered (m b x y : Vec) (h : Signs m b x y)
    (s18 : m 1 < m 8) : False := by''')
def pats(i,j,k):
 return {u[i-1]+u[j-1]+u[k-1]:a for a,u in enumerate(p)}
S={(1,8)}
def slope(i,j,pr):
 if (i,j) in S:return
 assert i<j
 S.add((i,j));w(f'  have s{i}{j} : m {i} < m {j} := {pr}')
while len(S)<28:
 n=len(S)
 for i,j,k in it.permutations(L,3):
  u=pats(i,j,k)
  if '+-+' in u and '-+-' in u:
   a=u['+-+'];b=u['-+-']
   if (i,j) in S:
    slope(k,j,f'compareSlope (rise s{i}{j}.le {pair(a,i,j)} {pair(b,j,i)}).2 {pair(a,k,j)} {pair(b,j,k)}')
   if (j,i) in S:
    slope(j,k,f'compareSlope (rise s{j}{i}.le {pair(b,j,i)} {pair(a,i,j)}).2 {pair(b,j,k)} {pair(a,k,j)}')
  if (i,j) in S and (j,k) in S:slope(i,k,f'lt_trans s{i}{j} s{j}{k}')
 assert n<len(S)
A=list(it.combinations(L,2));T=list(it.combinations(L,3))
def name(v):return ''.join(map(str,v))
X={};D=set()
def edge(a,c,proof):
 if (a,c) in X:return
 assert (c,a) not in X
 n='x'+name(a)+name(c)
 X[(a,c)]=n
 w(f'  have {n} : Xij m b {a[0]} {a[1]} < Xij m b {c[0]} {c[1]} := {proof}')
def term(t):
 i,j,k=t
 if i=='0':return f'(m {k} - m {j})'
 return f'({"-" if t in N else ""}D m b {i} {j} {k})'
def pos(t):return f'(sub_pos.mpr s{t[1:]})' if t[0]=='0' else 'd'+t
for i,j,k in T:
 u=pats(i,j,k);a,b=(i,j),(j,k)
 if '+-+' in u:
  v=u['+-+']
  edge(a,b,f'lt_trans (crossed (b := b) s{i}{j} {pair(v,i,j)}) (before (b := b) s{j}{k} {pair(v,k,j)})')
 if '-+-' in u:
  v=u['-+-']
  edge(b,a,f'lt_trans (crossed (b := b) s{j}{k} {pair(v,j,k)}) (before (b := b) s{i}{j} {pair(v,j,i)})')
while len(D)<56:
 n=len(D),len(X)
 for i,j,k in T:
  t=name((i,j,k))
  if t in D:continue
  a,b,c=(i,j),(i,k),(j,k)
  edges=[(a,c),(a,b),(b,c)]
  if t in N:edges=[(v,u) for u,v in edges]
  def proj(r):
   r+=3*(t in N)
   return f'(three (b := b) s{i}{j} s{j}{k})'+'.2'*r+('.1' if r<5 else '')
  for r,ab in enumerate(edges):
   if ab not in X:continue
   w(f'  have d{t} : 0 < {term(t)} := {proj(r)}.mp {X[ab]}');D.add(t)
   for s,(u,v) in enumerate(edges):edge(u,v,f'{proj(s)}.mpr d{t}')
   break
 for a,b in list(X):
  for c in A:
   if (b,c) in X and len(set(a+c))<=3:edge(a,c,'lt_trans '+X[a,b]+' '+X[b,c])
 if n==(len(D),len(X)):
  for a,b in list(X):
   for c in A:
    if (b,c) in X:edge(a,c,'lt_trans '+X[a,b]+' '+X[b,c])
 assert n!=(len(D),len(X))
rows=[r.split() for r in CERT.splitlines()]
def prod(a,b):return term(a)+' * '+term(b)
for i,(a,b,c,d,e,f) in enumerate(rows):
 w(f'  have eq{i} : {prod(a,b)} = {prod(c,d)} + {prod(e,f)} := by unfold D; ring')
 w(f'  have less{i} : {prod(c,d)} < {prod(a,b)} := eq{i}.symm ▸ lt_add_of_pos_right _ (mul_pos {pos(e)} {pos(f)})')
 w(f'  have pos{i} : 0 < {prod(c,d)} := mul_pos {pos(c)} {pos(d)}')
def combine(lo,hi):
 if hi-lo==1:return f'less{lo}',f'pos{lo}'
 a,b=combine(lo,(lo+hi)//2);c,d=combine((lo+hi)//2,hi)
 return f'(gm {a} {b} {c} {d})',f'(mul_pos {b} {d})'
w('  have bad := '+combine(0,len(rows))[0])
w('  exact (ne_of_lt bad) (by ac_rfl)')
w('''
theorem noSigns (m b x y : Vec) (h : Signs m b x y) : False := by
  have hv := reverse_gap (lt_trans h.s41 h.s48) (lt_trans h.s08 h.s01)
  rcases lt_trichotomy (m 1) (m 8) with g|g|g
  · exact contradictionOrdered m b x y h g
  · rw [g,sub_self,zero_mul] at hv; exact (lt_irrefl _ hv)
  · exact contradictionOrdered _ _ _ _ (reflected h) (neg_lt_neg g)

/-- No general-position hypothesis. No prescribed slopes, crossing orders,
    determinant signs, or assumption of nonparallelity. -/
theorem sparse_obstruction (F : Fin 8 → Form) (W : Fin 10 → Pt) (P M : Pt)
    (hp : ∀ i, 0 < (F i).val P) (hn : ∀ i, (F i).val M < 0)
    (h : Table F W) : False := by
  have hne : P ≠ M := fun eq => by have t := hp 0; rw [eq] at t; exact (not_lt_of_ge t.le) (hn 0)
  obtain ⟨X,Y,align⟩ := verticalize hne
  choose m b hm using fun i => align (F i) (hn i) (hp i)
  have hd := fun i => sub_pos.mpr (lt_trans (hn i) (hp i))
  let r : ℕ → Fin 8 := fun i => ⟨(i-1)%8,Nat.mod_lt _ (by decide)⟩
  let v : ℕ → Fin 10 := fun i => ⟨i%10,Nat.mod_lt _ (by decide)⟩
  apply noSigns (fun i => m (r i)) (fun i => b (r i)) (fun a => X (W (v a))) (fun a => Y (W (v a)))
  constructor''')
for a,i,s in entries:w(f'  · exact from{"Pos" if s=="+" else "Neg"} (hd {i-1}) (hm {i-1} (W {a})) h.s{a}{i}')
w('end MRCN.Obstruction')
# For each certificate keep only the proof steps it uses, avoiding unused-variable warnings.
import re
use=set()
kept=[]
for line in reversed(lines):
 g=re.match('  have ([sxd][0-9]+) :',line)
 if g and g[1] not in use:continue
 kept.append(line)
 use.update(re.findall(r'\b[sxd]\d+\b',line))
Path('MRCN/Obstruction.lean').write_text('\n'.join(reversed(kept))+'\n')
